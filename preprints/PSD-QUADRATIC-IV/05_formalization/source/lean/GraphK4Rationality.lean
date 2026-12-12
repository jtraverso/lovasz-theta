import K4Realization
import GraphRationality
import GraphTriangle

/-! # The actual four-clique has the irrational integer-weight optimum 1 + √2 -/

open scoped BigOperators

namespace UnifiedPSD.GraphK4Rationality

open GraphAllocation GraphRationality GraphTriangle GraphReciprocal GraphGramCut

noncomputable section

def complete : SimpleGraph (Fin 4) := ⊤

instance : DecidableRel complete.Adj := Classical.decRel _

def left : Fin 6 → Fin 4 := ![0, 1, 2, 0, 0, 1]
def right : Fin 6 → Fin 4 := ![1, 2, 3, 3, 2, 3]

theorem endpoints_adj (i : Fin 6) : complete.Adj (left i) (right i) := by
  fin_cases i <;> simp [complete, left, right]

def edgeLabel (i : Fin 6) : complete.edgeSet := edgeOfAdj complete (endpoints_adj i)

theorem edgeLabel_injective : Function.Injective edgeLabel := by
  intro i j h
  have he := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;>
    norm_num [edgeLabel, edgeOfAdj, left, right, Sym2.eq_iff] at *

theorem edgeLabel_surjective : Function.Surjective edgeLabel := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i i j
  have hne : i ≠ j := by simpa [complete] using complete.mem_edgeSet.mp he
  fin_cases i <;> fin_cases j <;> simp at hne
  all_goals first
    | exact ⟨0, Subtype.ext rfl⟩
    | exact ⟨1, Subtype.ext rfl⟩
    | exact ⟨2, Subtype.ext rfl⟩
    | exact ⟨3, Subtype.ext rfl⟩
    | exact ⟨4, Subtype.ext rfl⟩
    | exact ⟨5, Subtype.ext rfl⟩
    | exact ⟨0, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨1, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨2, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨3, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨4, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨5, Subtype.ext Sym2.eq_swap⟩

def edgeEquiv : Fin 6 ≃ complete.edgeSet :=
  Equiv.ofBijective edgeLabel ⟨edgeLabel_injective, edgeLabel_surjective⟩

def coefficient : Fin 6 → ℚ := ![1, 1, 1, -1, 0, 0]
def weight (e : complete.edgeSet) : ℚ := coefficient (edgeEquiv.symm e)

theorem weight_range (e : complete.edgeSet) : weight e ∈ ({-1, 0, 1} : Set ℚ) := by
  obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
  change coefficient (edgeEquiv.symm (edgeEquiv i)) ∈ _
  rw [edgeEquiv.symm_apply_apply]
  fin_cases i <;> simp [coefficient]

def matrixScore (R : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (R 0 1) ^ 2 + (R 1 2) ^ 2 + (R 2 3) ^ 2 - (R 0 3) ^ 2

theorem objective_eq_matrixScore (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : SupportedCorrelation complete R) :
    objective complete (fun e => (weight e : ℝ)) R = matrixScore R := by
  unfold objective
  change (∑ e, (weight e : ℝ) * (R (edgeLeft complete e) (edgeRight complete e)) ^ 2) = _
  rw [← edgeEquiv.sum_comp]
  change (∑ i : Fin 6, (coefficient (edgeEquiv.symm (edgeEquiv i)) : ℝ) *
    (R (edgeLeft complete (edgeLabel i)) (edgeRight complete (edgeLabel i))) ^ 2) = _
  simp only [edgeEquiv.symm_apply_apply]
  have he (i : Fin 6) :
      R (edgeLeft complete (edgeLabel i)) (edgeRight complete (edgeLabel i)) =
        R (left i) (right i) := edgeOfAdj_value complete R hR (endpoints_adj i)
  simp only [he]
  simp [Fin.sum_univ_succ, coefficient, left, right, matrixScore]
  ring

theorem matrixScore_le (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : SupportedCorrelation complete R) : matrixScore R ≤ 1 + Real.sqrt 2 := by
  obtain ⟨U, rfl⟩ := exists_gram_realization R hR.1
  apply K4GramBound.score_le U
  intro i
  have h := hR.2.1 i
  rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (U i)]

def attainingMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.gram ℝ K4Realization.vectors

theorem attainingMatrix_supported : SupportedCorrelation complete attainingMatrix := by
  refine ⟨Matrix.posSemidef_gram ℝ _, ?_, ?_⟩
  · intro i
    simp [attainingMatrix, Matrix.gram_apply, K4Realization.vectors_norm]
  · intro i j hij hnon
    exact False.elim (hnon (by simpa [complete] using hij))

theorem attainingMatrix_score : matrixScore attainingMatrix = 1 + Real.sqrt 2 :=
  K4Realization.attained_score

theorem phi_integer_witness : phi complete (fun e => (weight e : ℝ)) = 1 + Real.sqrt 2 := by
  calc
    phi complete (fun e => (weight e : ℝ)) =
        objective complete (fun e => (weight e : ℝ)) attainingMatrix := by
      apply phi_eq_of_maximizer complete _ attainingMatrix attainingMatrix_supported
      intro R hR
      rw [objective_eq_matrixScore R hR,
        objective_eq_matrixScore attainingMatrix attainingMatrix_supported, attainingMatrix_score]
      exact matrixScore_le R hR
    _ = 1 + Real.sqrt 2 := by
      rw [objective_eq_matrixScore attainingMatrix attainingMatrix_supported, attainingMatrix_score]

theorem not_universallyRational : ¬ UniversallyRational complete := by
  intro h
  obtain ⟨q, hq⟩ := h weight
  rw [phi_integer_witness] at hq
  have hi : Irrational (1 + Real.sqrt 2) := by
    simpa using irrational_sqrt_two.ratCast_add (1 : ℚ)
  exact hi ⟨q, hq.symm⟩

end

end UnifiedPSD.GraphK4Rationality
