import GemRealization
import GraphRationality
import GraphTriangle

/-! # The exact irrational optimum on the actual gem graph -/

open scoped BigOperators

namespace UnifiedPSD.GraphGemRationality

open GraphAllocation GraphRationality GraphTriangle GraphReciprocal GraphGramCut
  GemAlgebra GemPolynomial GemPositiveRoot

noncomputable section

def gem : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)
  symm := ⟨by intro i j h; exact ⟨Ne.symm h.1, by tauto⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

instance : DecidableRel gem.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)))

def left : Fin 7 → Fin 5 := ![0, 0, 0, 0, 1, 2, 3]
def right : Fin 7 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4]

theorem endpoints_adj (i : Fin 7) : gem.Adj (left i) (right i) := by
  fin_cases i <;> decide

def edgeLabel (i : Fin 7) : gem.edgeSet := edgeOfAdj gem (endpoints_adj i)

theorem edgeLabel_injective : Function.Injective edgeLabel := by
  intro i j h
  have he := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;>
    norm_num [edgeLabel, edgeOfAdj, left, right, Sym2.eq_iff] at *

theorem edgeLabel_surjective : Function.Surjective edgeLabel := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i i j
  have ha := gem.mem_edgeSet.mp he
  fin_cases i <;> fin_cases j <;> norm_num [gem] at ha
  all_goals first
    | exact ⟨0, Subtype.ext rfl⟩
    | exact ⟨1, Subtype.ext rfl⟩
    | exact ⟨2, Subtype.ext rfl⟩
    | exact ⟨3, Subtype.ext rfl⟩
    | exact ⟨4, Subtype.ext rfl⟩
    | exact ⟨5, Subtype.ext rfl⟩
    | exact ⟨6, Subtype.ext rfl⟩
    | exact ⟨0, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨1, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨2, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨3, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨4, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨5, Subtype.ext Sym2.eq_swap⟩
    | exact ⟨6, Subtype.ext Sym2.eq_swap⟩

def edgeEquiv : Fin 7 ≃ gem.edgeSet :=
  Equiv.ofBijective edgeLabel ⟨edgeLabel_injective, edgeLabel_surjective⟩

def coefficient : Fin 7 → ℚ := ![-1, 1, 1, -1, 1, -1, 1]
def weight (e : gem.edgeSet) : ℚ := coefficient (edgeEquiv.symm e)

theorem weight_range (e : gem.edgeSet) : weight e ∈ ({-1, 0, 1} : Set ℚ) := by
  obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
  change coefficient (edgeEquiv.symm (edgeEquiv i)) ∈ _
  rw [edgeEquiv.symm_apply_apply]
  fin_cases i <;> simp [coefficient]

def matrixScore (R : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  (R 1 2) ^ 2 + (R 3 4) ^ 2 - (R 2 3) ^ 2 +
    ((R 0 2) ^ 2 + (R 0 3) ^ 2 - (R 0 1) ^ 2 - (R 0 4) ^ 2)

theorem objective_eq_matrixScore (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation gem R) :
    objective gem (fun e => (weight e : ℝ)) R = matrixScore R := by
  unfold objective
  change (∑ e, (weight e : ℝ) * (R (edgeLeft gem e) (edgeRight gem e)) ^ 2) = _
  rw [← edgeEquiv.sum_comp]
  change (∑ i : Fin 7, (coefficient (edgeEquiv.symm (edgeEquiv i)) : ℝ) *
    (R (edgeLeft gem (edgeLabel i)) (edgeRight gem (edgeLabel i))) ^ 2) = _
  simp only [edgeEquiv.symm_apply_apply]
  have he (i : Fin 7) :
      R (edgeLeft gem (edgeLabel i)) (edgeRight gem (edgeLabel i)) =
        R (left i) (right i) := edgeOfAdj_value gem R hR (endpoints_adj i)
  simp only [he]
  simp [Fin.sum_univ_succ, coefficient, left, right, matrixScore]
  ring

theorem matrixScore_le_root (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation gem R) (r : ℝ) (hr : 0 ≤ r) (hp : gemP r = 0) :
    matrixScore R ≤ gemH r := by
  obtain ⟨U, rfl⟩ := exists_gram_realization R hR.1
  have hn (i : Fin 5) : ‖U i‖ = 1 := by
    have h := hR.2.1 i
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (U i)]
  apply GemGramUpper.score_le_root (U 1) (U 2) (U 3) (U 4) (U 0)
    (hn 1) (hn 2) (hn 3) (hn 4) (hn 0) _ _ _ r hr hp
  · exact hR.2.2 1 3 (by decide) (by decide)
  · exact hR.2.2 1 4 (by decide) (by decide)
  · exact hR.2.2 2 4 (by decide) (by decide)

def attainingVectors (r : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![GemRealization.apex r, GemRealization.X, GemRealization.Y r,
    GemRealization.Z r, GemRealization.W]

def attainingMatrix (r : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.gram ℝ (attainingVectors r)

theorem attainingVectors_norm (r : ℝ) (hr : 0 < r) (hr2 : r ≤ 2) (i : Fin 5) :
    ‖attainingVectors r i‖ = 1 := by
  fin_cases i <;> simp [attainingVectors, GemRealization.X_norm, GemRealization.W_norm,
    GemRealization.Y_norm r hr hr2, GemRealization.Z_norm r hr hr2,
    GemRealization.apex_norm r hr hr2]

theorem attainingMatrix_supported (r : ℝ) (hr : 0 < r) (hr2 : r ≤ 2) :
    SupportedCorrelation gem (attainingMatrix r) := by
  refine ⟨Matrix.posSemidef_gram ℝ _, ?_, ?_⟩
  · intro i
    simp [attainingMatrix, Matrix.gram_apply, attainingVectors_norm r hr hr2]
  · intro i j hij hnon
    have hn := GemRealization.nonedges r
    have h31 : inner ℝ (GemRealization.Z r) GemRealization.X = 0 := by
      rw [real_inner_comm GemRealization.X (GemRealization.Z r)]; exact hn.1
    have h41 : inner ℝ GemRealization.W GemRealization.X = 0 := by
      rw [real_inner_comm GemRealization.X GemRealization.W]; exact hn.2.1
    have h42 : inner ℝ GemRealization.W (GemRealization.Y r) = 0 := by
      rw [real_inner_comm (GemRealization.Y r) GemRealization.W]; exact hn.2.2
    fin_cases i <;> fin_cases j
    all_goals try exact False.elim (hij rfl)
    all_goals norm_num [gem] at hnon
    all_goals simp [attainingMatrix, Matrix.gram_apply, attainingVectors,
      hn.1, hn.2.1, hn.2.2, h31, h41, h42]

theorem attainingMatrix_score (r : ℝ) (hr : 0 < r) (hr2 : r ≤ 2) :
    matrixScore (attainingMatrix r) = gemH r := GemRealization.attained_value r hr hr2

/-- The graph optimum itself, not only its scalar candidate, equals H at
the unique nonnegative root of P. -/
theorem phi_integer_witness (r : ℝ) (hr : 0 ≤ r) (hp : gemP r = 0) :
    phi gem (fun e => (weight e : ℝ)) = gemH r := by
  have hb := gemP_nonneg_root_bracket r hr hp
  have hrp : 0 < r := by linarith [hb.1]
  have hr2 : r ≤ 2 := by linarith [hb.2]
  have hR := attainingMatrix_supported r hrp hr2
  calc
    phi gem (fun e => (weight e : ℝ)) =
        objective gem (fun e => (weight e : ℝ)) (attainingMatrix r) := by
      apply phi_eq_of_maximizer gem _ (attainingMatrix r) hR
      intro R hS
      rw [objective_eq_matrixScore R hS, objective_eq_matrixScore _ hR,
        attainingMatrix_score r hrp hr2]
      exact matrixScore_le_root R hS r hr hp
    _ = gemH r := by rw [objective_eq_matrixScore _ hR, attainingMatrix_score r hrp hr2]

theorem not_universallyRational : ¬ UniversallyRational gem := by
  intro h
  obtain ⟨r, hr, _⟩ := gemP_existsUnique_nonneg_root
  obtain ⟨q, hq⟩ := h weight
  rw [phi_integer_witness r hr.1 hr.2] at hq
  exact gemH_irrational_of_nonneg_root r hr.1 hr.2 ⟨q, hq.symm⟩

end

end UnifiedPSD.GraphGemRationality
