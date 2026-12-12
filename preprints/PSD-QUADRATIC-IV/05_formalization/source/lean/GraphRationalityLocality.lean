import GraphRationalityAllocation

/-!
# Universal rationality is local on graph blocks

For each of finitely many vertex assignments, rational masked objectives
have rational local maxima. Their sum is realized by the allocated matrix.
The largest of these rational sums dominates every global matrix by the
proved first-moment construction and the recursively extracted PSD pieces.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphRationalityLocality

open GraphAllocation GraphRationality GraphRationalityRestriction
open GraphRationalityAllocation GraphBlockGraphs FiniteBlockDecomposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Local rational maxima yield an actual rational global maximum, without
requiring the extracted PSD pieces or their diagonal budgets to be rational. -/
theorem universallyRational_of_blocks
    (hblocks : ∀ B ∈ blocks G Finset.univ, UniversallyRational (blockGraph G B)) :
    UniversallyRational G := by
  classical
  apply (universallyRational_iff_attained G).mpr
  intro w
  have hlocal : ∀ choice : V → Option (BlockIndex G), ∀ B : BlockIndex G,
      ∃ q : ℚ, ∃ T : Matrix V V ℝ,
        SupportedCorrelation (blockGraph G B.val) T ∧
        objective (blockGraph G B.val)
          (fun e => (assignedRationalWeight G w choice B e : ℝ)) T = (q : ℝ) ∧
        ∀ R : Matrix V V ℝ, SupportedCorrelation (blockGraph G B.val) R →
          objective (blockGraph G B.val)
            (fun e => (assignedRationalWeight G w choice B e : ℝ)) R ≤ (q : ℝ) := by
    intro choice B
    exact (universallyRational_iff_attained (blockGraph G B.val)).mp
      (hblocks B.val B.property) (assignedRationalWeight G w choice B)
  choose q T hT hvalue hbound using hlocal
  let value : (V → Option (BlockIndex G)) → ℚ := fun choice => ∑ B, q choice B
  obtain ⟨best, _, hbest⟩ := Finset.exists_max_image Finset.univ value
    ⟨fun _ => none, Finset.mem_univ _⟩
  have hglobal : SupportedCorrelation G (allocatedMatrix (T best) best) :=
    allocatedMatrix_supported G (T best)
      (fun B => supported_global_of_block G B.val (T best B) (hT best B)) best
  refine ⟨value best, allocatedMatrix (T best) best, hglobal, ?_, ?_⟩
  · rw [allocated_objective_eq_sum G (fun e => (w e : ℝ)) (T best) (hT best)]
    change (∑ B, objective (blockGraph G B.val)
      (assignedWeight G (fun e => (w e : ℝ)) best B) (T best B)) = (∑ B, q best B : ℚ)
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro B _
    rw [← cast_assignedRationalWeight]
    exact hvalue best B
  · intro M hM
    obtain ⟨R, hR, choice, hc⟩ := exists_dominating_allocation G
      (fun e => (w e : ℝ)) M hM
    calc
      objective G (fun e => (w e : ℝ)) M ≤
          ∑ B, objective (blockGraph G B.val)
            (assignedWeight G (fun e => (w e : ℝ)) choice B) (R B) := hc
      _ ≤ ∑ B, (q choice B : ℝ) := by
        apply Finset.sum_le_sum
        intro B _
        rw [← cast_assignedRationalWeight]
        exact hbound choice B (R B) (hR B)
      _ = (value choice : ℝ) := by simp only [value, Rat.cast_sum]
      _ ≤ (value best : ℝ) := by exact_mod_cast hbest choice (Finset.mem_univ _)

/-- Exact locality of universal rationality on the canonical graph blocks. -/
theorem universallyRational_iff_blocks :
    UniversallyRational G ↔
      ∀ B ∈ blocks G Finset.univ, UniversallyRational (blockGraph G B) := by
  constructor
  · intro h B _
    exact universallyRational_blockGraph G h B
  · exact universallyRational_of_blocks G

end

end UnifiedPSD.GraphRationalityLocality
