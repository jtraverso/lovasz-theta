import ConcreteGraphOptimizer

/-! Executable boundary and signed-objective checks for the full graph entry point. -/

namespace UnifiedPSD.ConcreteGraphOptimizerExamples

open scoped BigOperators
open ConcreteGraphOptimizer

def verify {n : ℕ} (label : String) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (expected : ℚ) : IO Unit := do
  match checked G w with
  | none => throw (IO.userError (label ++ ": unexpected rejection"))
  | some result =>
    let score := ∑ e : G.edgeSet,w e * result.squares e.val.inf e.val.sup
    if result.value = expected ∧ score = result.value then
      IO.println (label ++ ": PASS value=" ++ toString result.value)
    else throw (IO.userError (label ++ ": wrong value " ++ toString result.value))

#eval verify "empty" (⊥ : SimpleGraph (Fin 0)) (fun _ => 0) 0
#eval verify "isolated" (⊥ : SimpleGraph (Fin 1)) (fun _ => 0) 0
#eval verify "positive bridge" (⊤ : SimpleGraph (Fin 2)) (fun _ => 7/5) (7/5)
#eval verify "negative bridge" (⊤ : SimpleGraph (Fin 2)) (fun _ => -2) 0
#eval verify "signed triangle" (⊤ : SimpleGraph (Fin 3))
  (fun e => if e.val = s((0 : Fin 3),1) then -1 else 1) (5/4)

end UnifiedPSD.ConcreteGraphOptimizerExamples
