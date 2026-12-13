import Lean

/-! Audit tooling only. The command checks the official transitive axiom
set of one explicitly named public endpoint, then emits its kernel type.
Auxiliary proof constants are included through transitive dependencies.
This module contributes no mathematical theorem or axiom. -/

open Lean Elab Command

private def endpointAuditWrite (text : String) : CommandElabM Unit := do
  liftIO do
    let stream ← IO.getStdout
    stream.putStrLn text
    stream.flush

elab "audit_endpoint " target:ident : command => do
  let name := target.getId
  let info ← getConstInfo name
  let env ← getEnv
  let moduleName := match env.getModuleIdxFor? name with
    | some idx => env.header.modules[idx]!.module
    | none => env.header.mainModule
  endpointAuditWrite s!"IV_ENDPOINT_AUDIT_START {name}"
  let axioms ← collectAxioms name
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let unexpected := axioms.filter fun ax => !permitted.contains ax
  unless unexpected.isEmpty do
    throwError "Unexpected transitive axioms for {name}: {unexpected}"
  let kind := match info with
    | .thmInfo _ => "theorem"
    | .defnInfo _ => "definition"
    | .opaqueInfo _ => "opaque"
    | .axiomInfo _ => "axiom"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
    | .quotInfo _ => "quotient"
  let rendered ← liftTermElabM do
    return (← Meta.ppExpr info.type).pretty
  let row := Json.mkObj [
    ("module", toJson moduleName.toString),
    ("name", toJson name.toString),
    ("kind", toJson kind),
    ("type", toJson rendered),
    ("axioms", toJson (axioms.qsort Name.lt |>.map Name.toString))]
  endpointAuditWrite s!"IV_ENDPOINT_AUDIT_PASS {row.compress}"
