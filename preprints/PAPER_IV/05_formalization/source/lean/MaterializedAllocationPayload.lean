import MaterializedAllocationTable
import GraphSelectedPayload

/-! # Rational edge assembly directly from the recovered block table

Off-diagonal entries are sums of local squared entries. Feasible allocation
gives disjoint selected vertex sets, so the sum is realized by one matrix.
-/

namespace UnifiedPSD.MaterializedAllocationPayload
open scoped BigOperators
open MaterializedAllocationDriver MaterializedAllocationTable GraphAllocation
open FiniteBlockDecomposition BlockAllocationStates GraphRationality GraphBlockGraphs

def squares {n : ℕ} (table : List (Finset (Fin n) × Finset (Fin n)))
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ := fun u v => if u = v then 1 else
      (table.map (fun entry => localSquares entry.1 entry.2 u v)).sum

theorem squares_eq_assemble {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (table : List (Finset (Fin n) × Finset (Fin n)))
    (hn : (table.map Prod.fst).Nodup) (hkeys : (table.map Prod.fst).toFinset = blocks G Finset.univ)
    (hs : Feasible (blocks G Finset.univ) (lookup table))
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hzero : ∀ B ∈ blocks G Finset.univ,∀ u v,u ≠ v →
      (u ∉ lookup table B ∨ v ∉ lookup table B) → localSquares B (lookup table B) u v = 0) :
    squares table localSquares = GraphSelectedPayload.assemble G (lookup table) localSquares := by
  have hd (B C : GraphSelectedPayload.Index G) (hBC : B ≠ C) :
      Disjoint (lookup table (GraphSelectedPayload.block G B))
        (lookup table (GraphSelectedPayload.block G C)) :=
    hs.2.2 _ (GraphSelectedPayload.block_mem G B) _ (GraphSelectedPayload.block_mem G C)
      (fun he => hBC (GraphSelectedPayload.block_injective G he))
  funext u v
  by_cases huv : u = v
  · subst v
    simp only [squares,GraphSelectedPayload.assemble,GraphRationalPayload.assembleSquares,ite_true]
  · rw [squares,ite_eq_right huv,sum_lookup table hn (fun B S => localSquares B S u v),hkeys]
    symm
    rw [GraphSelectedPayload.assemble,GraphRationalPayload.assembleSquares_eq_sum _ _ hd
      (fun B x y hxy hout => hzero _ (GraphSelectedPayload.block_mem G B) x y hxy hout) u v huv]
    exact GraphSelectedPayload.sum_blocks G (fun B => localSquares B (lookup table B) u v)

theorem squares_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (table : List (Finset (Fin n) × Finset (Fin n)))
    (hn : (table.map Prod.fst).Nodup) (hkeys : (table.map Prod.fst).toFinset = blocks G Finset.univ)
    (hs : Feasible (blocks G Finset.univ) (lookup table))
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation (blockGraph G S) R ∧
        (∀ u v,R u v^2 = (localSquares B S u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R = (localValue B S : ℝ)) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation G R ∧
      (∀ u v,R u v^2 = (squares table localSquares u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R =
        ((∑ B ∈ blocks G Finset.univ,localValue B (lookup table B) : ℚ) : ℝ) := by
  have hz (B : Finset (Fin n)) (hB : B ∈ blocks G Finset.univ) (u v : Fin n)
      (huv : u ≠ v) (hout : u ∉ lookup table B ∨ v ∉ lookup table B) :
      localSquares B (lookup table B) u v = 0 := by
    obtain ⟨R,hR,hQ,_⟩ := hlocal B hB (lookup table B) (hs.1 B hB)
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_zero,← hQ]
    have hr : R u v = 0 := hR.2.2 u v huv (by
      intro ha
      rcases hout with hu | hv
      · exact hu ha.2.1
      · exact hv ha.2.2)
    simp only [hr,zero_pow (by omega : 2 ≠ 0)]
  rw [squares_eq_assemble G table hn hkeys hs localSquares hz]
  exact GraphSelectedPayload.assemble_correct G w (lookup table) hs localValue localSquares hlocal

end UnifiedPSD.MaterializedAllocationPayload
