import RationalComputedPairLaws

/-! Exact execution checks of the concrete rational maximum-flow table. -/

namespace UnifiedPSD.RationalComputedLawExamples

open RationalComputedPairLaws

private def twoMasses : Fin 2 → ℚ := fun _ => 3 / 4

private def checks : IO Unit := do
  let w := weight (fun i j : Fin 2 => i ≠ j) twoMasses
  unless w none == 1 / 4 do
    throw (IO.userError "pair table: wrong empty mass")
  unless w (some (.inl 0)) == 0 && w (some (.inl 1)) == 0 do
    throw (IO.userError "pair table: wrong singleton masses")
  unless w (some (.inr (0,1))) == 3 / 8 && w (some (.inr (1,0))) == 3 / 8 do
    throw (IO.userError "pair table: ordered half masses were not preserved")
  unless w (some (.inr (0,0))) == 0 && w (some (.inr (1,1))) == 0 do
    throw (IO.userError "pair table: incompatible sample received mass")
  IO.println "PASS: computed rational flow and ordered pair table"

#eval checks

end UnifiedPSD.RationalComputedLawExamples
