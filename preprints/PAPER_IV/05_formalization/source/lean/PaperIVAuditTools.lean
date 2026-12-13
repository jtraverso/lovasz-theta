import Lean

/-! Audit tooling only. This module contributes no mathematical theorem.
The command checks transitive axioms of every declaration actually owned
by an imported module and emits its kernel type for semantic review. -/

open Lean Elab Command

elab "audit_module " moduleName:ident : command => do
  let target := moduleName.getId
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.modules[idx]!.module == target then acc.push name else acc
  if names.isEmpty then
    throwError "No imported declarations found for module {target}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for name in names.qsort Name.lt do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun ax => !permitted.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected transitive axioms for {name}: {unexpected}"
    let info ← getConstInfo name
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    let rendered ← liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    let row := Json.mkObj [
      ("module", toJson target.toString),
      ("name", toJson name.toString),
      ("kind", toJson kind),
      ("type", toJson rendered),
      ("axioms", toJson (axioms.qsort Name.lt |>.map Name.toString))]
    logInfo m!"IV_AUDIT_JSON {row.compress}"
  logInfo m!"IV_AUDIT_MODULE_PASS {target} {names.size}"
