import Lean

/- Exhaustive, read-only kernel census and public-import client.
   This tooling deliberately uses legacy imports to match the audited project.
   It does not add mathematical assumptions or replace kernel checking. -/
open Lean Meta Elab Command

namespace PaperIVExportTools

private def kind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def nameParts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameParts p).push (Json.arr #[toJson "str", toJson s])
  | .num p n => (nameParts p).push (Json.arr #[toJson "num", toJson n])

private def fromNameParts (j : Json) : Except String Name := do
  let mut n := Name.anonymous
  for part in ← j.getArr? do
    let a ← part.getArr?
    unless a.size == 2 do throw "invalid name component"
    match ← a[0]!.getStr? with
    | "str" => n := .str n (← a[1]!.getStr?)
    | "num" => n := .num n (← a[1]!.getNat?)
    | _ => throw "invalid name component tag"
  return n

private def typeOptions (o : Options) : Options :=
  o.setBool `pp.all true |>.setBool `pp.privateNames true
    |>.setBool `pp.deepTerms true |>.setBool `pp.proofs true
    |>.setBool `pp.fullNames true |>.setBool `pp.universes true
    |>.setBool `pp.rawOnError true |>.set `pp.maxSteps (100000000 : Nat)
    |>.set `maxRecDepth (100000 : Nat) |>.set `maxHeartbeats (0 : Nat)

private def completeType (c : ConstantInfo) : MetaM String := do
  unless !c.type.hasMVar && !c.type.hasFVar do
    throwError "unresolved variable in kernel type of {c.name}"
  let s ← withOptions typeOptions do return (← ppExpr c.type).pretty 120
  if s.contains '⋯' || s.contains '…' then
    throwError "pretty-printer omitted part of the type of {c.name}"
  return s

private def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i]!
  | none => env.mainModule

private def allowedAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def getJson (p : System.FilePath) : CommandElabM Json := do
  let s ← IO.FS.readFile p
  match Json.parse s with
  | .ok j => return j
  | .error e => throwError "invalid JSON in {p}: {e}"

private def liftExcept (x : Except String α) : CommandElabM α :=
  match x with
  | .ok a => pure a
  | .error s => throwError "{s}"

private def emit (out : IO.FS.Handle) (j : Json) : CommandElabM Unit := do
  out.putStrLn j.compress

private def diagnostic (out : IO.FS.Handle) (s : String) : CommandElabM Unit := do
  out.putStrLn s
  out.flush

private def declarationRecord (env : Environment) (c : ConstantInfo) : CommandElabM Json := do
  let ty ← liftTermElabM <| completeType c
  let isProp ← liftTermElabM <| isProp c.type
  if isProp && (c.isUnsafe || c.isPartial) then
    throwError "unsafe or partial proof declaration: {c.name}"
  let axs ← collectAxioms c.name
  for a in axs do
    unless allowedAxiom a do throwError "unexpected axiom {a} in {c.name}"
  let valDeps := (c.value? true).map (·.getUsedConstants) |>.getD #[]
  return Json.mkObj [
    ("record", toJson "declaration"),
    ("name", toJson c.name.toString),
    ("name_components", Json.arr (nameParts c.name)),
    ("module", toJson (owner env c.name).toString),
    ("kind", toJson (kind c)),
    ("visibility", toJson (if isPrivateName c.name then "private" else "public")),
    ("universes", toJson (c.levelParams.map Name.toString)),
    ("is_prop", toJson isProp), ("unsafe", toJson c.isUnsafe),
    ("partial", toJson c.isPartial), ("type", toJson ty),
    ("axioms", toJson (axs.map Name.toString)),
    ("type_dependencies", toJson (c.type.getUsedConstants.map Name.toString)),
    ("value_dependencies", toJson (valDeps.map Name.toString))]

elab "export_paper_iv_kernel" "from" file:str : command => do
  let requested ← liftExcept <| (← getJson file.getString).getObjValAs? (Array String) "modules"
  let scope := requested.foldl (fun (s : NameSet) n => s.insert n.toName) {}
  unless scope.size == requested.size do throwError "duplicate scope module"
  let env ← getEnv
  -- Direct handles bypass elabCommandTopLevel's isolated, buffered IO streams.
  let out ← IO.FS.Handle.mk "/dev/stdout" .append
  let err ← IO.FS.Handle.mk "/dev/stderr" .append
  diagnostic err s!"import-ready modules={env.header.moduleNames.size}"
  let mut seenModules : NameSet := {}
  let mut selected : NameSet := {}
  let mut candidates := 0
  let mut shared := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if scope.contains m then
      seenModules := seenModules.insert m
      for n in env.header.moduleData[i]!.constNames do
        candidates := candidates + 1
        if owner env n == m then
          unless (env.checked.get.find? n).isSome do
            throwError "missing owned kernel declaration {n} from {m}"
          selected := selected.insert n
        else shared := shared + 1
  unless seenModules.size == scope.size do
    let missing := scope.toArray.filter fun n => !seenModules.contains n
    throwError "unimported scope modules: {missing}"
  let initialCount := selected.size
  selected := env.checked.get.constants.foldStage2 (fun acc n _ =>
    if scope.contains (owner env n) then acc.insert n else acc) selected
  let names := selected.toArray.qsort Name.lt
  diagnostic err s!"selection-ready candidates={candidates} selected={names.size} shared={shared}"
  emit out <| Json.mkObj [
    ("record", toJson "header"), ("schema", toJson "paper-iv-kernel-census-v1"),
    ("modules", toJson requested), ("declarations", toJson names.size),
    ("candidate_entries", toJson candidates), ("shared_entries", toJson shared),
    ("stage2_additions", toJson (selected.size - initialCount)),
    ("type_printing", toJson "pp.all=true; pp.privateNames=true; pp.maxSteps=100000000; no ellipses")]
  let mut count := 0
  let mut proofs := 0
  let mut publicProofs := 0
  let mut theorems := 0
  for n in names do
    let some ci := env.checked.get.find? n | throwError "kernel declaration disappeared: {n}"
    let row ← declarationRecord env ci
    emit out row
    count := count + 1
    if ci.isTheorem then theorems := theorems + 1
    if ← liftExcept <| row.getObjValAs? Bool "is_prop" then
      proofs := proofs + 1
      if !isPrivateName n then publicProofs := publicProofs + 1
    if count % 100 == 0 then
      out.flush
      diagnostic err s!"export-progress {count}/{names.size}"
  emit out <| Json.mkObj [
    ("record", toJson "trailer"), ("status", toJson "PASS"),
    ("declarations", toJson count), ("theorems", toJson theorems),
    ("proofs", toJson proofs), ("public_proofs", toJson publicProofs)]
  out.flush

elab "verify_paper_iv_public_exports" "from" file:str : command => do
  let env ← getEnv
  let input ← IO.FS.Handle.mk file.getString .read
  let out ← IO.FS.Handle.mk "/dev/stdout" .append
  let err ← IO.FS.Handle.mk "/dev/stderr" .append
  diagnostic err "public-client import-ready"
  let mut count := 0
  let mut theorems := 0
  let mut seen : NameSet := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let row ← liftExcept <| Json.parse line
    let n ← liftExcept <| fromNameParts (← liftExcept <| row.getObjVal? "name_components")
    if isPrivateName n then throwError "private name in public client input: {n}"
    if seen.contains n then throwError "duplicate public client name: {n}"
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "public import lacks {n}"
    unless (env.find? n).isSome do throwError "public import cannot resolve {n}"
    let actual ← declarationRecord env ci
    unless ← liftExcept <| actual.getObjValAs? Bool "is_prop" do
      throwError "public client entry is not a proof: {n}"
    for key in ["name", "name_components", "module", "kind", "visibility", "universes",
        "is_prop", "unsafe", "partial", "type", "axioms"] do
      unless (← liftExcept <| actual.getObjVal? key) == (← liftExcept <| row.getObjVal? key) do
        throwError "public client mismatch in {key} for {n}"
    count := count + 1
    if ci.isTheorem then theorems := theorems + 1
    if count % 100 == 0 then diagnostic err s!"public-client-progress {count}"
  emit out <| Json.mkObj [
    ("record", toJson "public-client"), ("status", toJson "PASS"),
    ("public_proofs", toJson count), ("public_theorems", toJson theorems)]
  out.flush

end PaperIVExportTools
