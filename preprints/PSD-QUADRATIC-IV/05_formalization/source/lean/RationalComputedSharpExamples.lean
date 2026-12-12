import RationalComputedSharpLaw

/-! Exact execution through the graph-to-compact-table entry point. -/

namespace UnifiedPSD.RationalComputedSharpExamples

open RationalComputedSharpLaw RationalComputedCompactTables
  GraphBlockGraphs ComputableBlockEnumeration

private def twoGraph : SimpleGraph (Fin 2) := ⊤

private instance : DecidableRel twoGraph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

private def onlyBlock : BlockIndex twoGraph := ⟨{0,1}, by
  rw [← computedBlocks_eq]
  decide⟩

private def onlyEdge : (blockGraph twoGraph onlyBlock.val).edgeSet :=
  ⟨s(0,1), by simp [blockGraph, twoGraph, onlyBlock]⟩

private def twoQ : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => if i = j then 1 else 1 / 2

private def checks : IO Unit := do
  match RationalComputedSharpLaw.compute (⊥ : SimpleGraph (Fin 1)) (fun _ _ => (1 : ℚ)) with
  | none => throw (IO.userError "isolated-vertex compact run failed")
  | some tab =>
    unless tab.p 0 none == 1 do
      throw (IO.userError "isolated vertex lost its unused category mass")
  match RationalComputedSharpLaw.compute twoGraph twoQ with
  | none => throw (IO.userError "single-edge compact run failed")
  | some tab =>
    unless tab.p 0 (some onlyBlock) == 1 / 4 && tab.p 1 (some onlyBlock) == 1 do
      throw (IO.userError "single-edge rational diagonal allocation is wrong")
    unless tab.p 0 none == 3 / 4 && tab.p 1 none == 0 do
      throw (IO.userError "single-edge unused category masses are wrong")
    unless tab.w onlyBlock ⟨onlyBlock, some (.inl onlyEdge)⟩ == 1 do
      throw (IO.userError "computed local singleton law is wrong")
  IO.println "PASS: isolated graph and full single-edge compact description"

#eval checks

end UnifiedPSD.RationalComputedSharpExamples
