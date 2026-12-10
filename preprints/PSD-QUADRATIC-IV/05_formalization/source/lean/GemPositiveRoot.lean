import GemPolynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Continuity

/-!
# The unique positive gem-polynomial root has irrational objective value

This additive module removes the witness-dominance assumption from the
previous scalar endpoint. The graph/spectral identification remains separate.
-/

namespace UnifiedPSD.GemPositiveRoot

open UnifiedPSD.GemAlgebra UnifiedPSD.GemPolynomial

theorem gemP_strictMonoOn_nonneg : StrictMonoOn gemP (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hfactor : 0 <
      2 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
      9 * (b ^ 2 + b * a + a ^ 2) + 6 * (b + a) + 4 := by
    positivity
  have hid : gemP b - gemP a = (b - a) *
      (2 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) +
       9 * (b ^ 2 + b * a + a ^ 2) + 6 * (b + a) + 4) := by
    unfold gemP
    ring
  have hd : 0 < gemP b - gemP a := by
    rw [hid]
    exact mul_pos (sub_pos.mpr hab) hfactor
  linarith

theorem gemP_lower_bracket_value : gemP (13 / 20) = -2909 / 80000 := by
  norm_num [gemP]

theorem gemP_upper_bracket_value : gemP (2 / 3) = 32 / 81 := by
  norm_num [gemP]

/-- The interval follows from the root equation and nonnegativity alone. -/
theorem gemP_nonneg_root_bracket (l : ℝ) (hl : 0 ≤ l) (hp : gemP l = 0) :
    13 / 20 < l ∧ l < 2 / 3 := by
  constructor
  · by_contra h
    have hle : l ≤ 13 / 20 := le_of_not_gt h
    have hmono := gemP_strictMonoOn_nonneg.monotoneOn hl (by norm_num) hle
    rw [hp, gemP_lower_bracket_value] at hmono
    norm_num at hmono
  · by_contra h
    have hle : 2 / 3 ≤ l := le_of_not_gt h
    have hmono := gemP_strictMonoOn_nonneg.monotoneOn (by norm_num) hl hle
    rw [hp, gemP_upper_bracket_value] at hmono
    norm_num at hmono

theorem gemH_lower_gap_identity (l : ℝ) (hl : l ≠ -2) :
    (gemH l - 9 / 4) * (4 * (l + 2) ^ 2) =
      -4 * l ^ 4 - 4 * l ^ 3 - l ^ 2 + 12 * l - 4 := by
  have hd : l + 2 ≠ 0 := by
    intro h
    apply hl
    linarith
  unfold gemH
  field_simp
  ring

/-- A polynomial bound on the entire bracket, without maximality. -/
theorem gemH_gt_nine_quarters_of_bracket (l : ℝ)
    (hlo : 13 / 20 < l) (hhi : l < 2 / 3) : 9 / 4 < gemH l := by
  have hl : 0 ≤ l := by linarith
  have h2 := pow_le_pow_left₀ hl hhi.le 2
  have h3 := pow_le_pow_left₀ hl hhi.le 3
  have h4 := pow_le_pow_left₀ hl hhi.le 4
  have hnum : 0 < -4 * l ^ 4 - 4 * l ^ 3 - l ^ 2 + 12 * l - 4 := by
    nlinarith only [hlo, h2, h3, h4]
  have hd : 0 < 4 * (l + 2) ^ 2 := by positivity
  have hid := gemH_lower_gap_identity l (by linarith)
  have hprod : 0 < (gemH l - 9 / 4) * (4 * (l + 2) ^ 2) := by
    rw [hid]
    exact hnum
  have := (mul_pos_iff_of_pos_right hd).mp hprod
  linarith

theorem gemP_nonneg_root_value_bracket (l : ℝ) (hl : 0 ≤ l)
    (hp : gemP l = 0) : 9 / 4 < gemH l ∧ gemH l < 5 / 2 := by
  obtain ⟨hlo, hhi⟩ := gemP_nonneg_root_bracket l hl hp
  exact ⟨gemH_gt_nine_quarters_of_bracket l hlo hhi, gemH_lt_five_halves l hl⟩

/-- No maximality or witness-dominance premise is required. -/
theorem gemH_irrational_of_nonneg_root (l : ℝ) (hl : 0 ≤ l)
    (hp : gemP l = 0) : Irrational (gemH l) := by
  obtain ⟨hlo, _⟩ := gemP_nonneg_root_value_bracket l hl hp
  exact gemH_irrational_of_nonneg_stationary_lower l hl hp hlo

/-- Scalar endpoint with its only defining assumptions explicit. -/
theorem gem_scalar_endpoint_irrational_of_root (v l : ℝ) (hl : 0 ≤ l)
    (hp : gemP l = 0) (hv : v = gemH l) : Irrational v := by
  rw [hv]
  exact gemH_irrational_of_nonneg_root l hl hp

theorem gemP_existsUnique_nonneg_root : ∃! l : ℝ, 0 ≤ l ∧ gemP l = 0 := by
  have hc : Continuous gemP := by
    unfold gemP
    fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (gemP (13 / 20)) (gemP (2 / 3)) := by
    rw [gemP_lower_bracket_value, gemP_upper_bracket_value]
    constructor <;> norm_num
  obtain ⟨l, hl, hp⟩ := intermediate_value_Icc (show (13 / 20 : ℝ) ≤ 2 / 3 by norm_num)
    hc.continuousOn hz
  have hl0 : 0 ≤ l := by linarith [hl.1]
  refine ⟨l, ⟨hl0, hp⟩, ?_⟩
  intro y hy
  exact gemP_strictMonoOn_nonneg.injOn hy.1 hl0 (hy.2.trans hp.symm)

/-- Existence of the positive root and irrationality are both checked. -/
theorem gem_exists_positive_root_irrational_value :
    ∃ l : ℝ, 0 < l ∧ gemP l = 0 ∧ Irrational (gemH l) := by
  obtain ⟨l, ⟨hl, hp⟩, _⟩ := gemP_existsUnique_nonneg_root
  have hbr := gemP_nonneg_root_bracket l hl hp
  exact ⟨l, by linarith [hbr.1], hp, gemH_irrational_of_nonneg_root l hl hp⟩

end UnifiedPSD.GemPositiveRoot

#print axioms UnifiedPSD.GemPositiveRoot.gemP_strictMonoOn_nonneg
#print axioms UnifiedPSD.GemPositiveRoot.gemP_lower_bracket_value
#print axioms UnifiedPSD.GemPositiveRoot.gemP_upper_bracket_value
#print axioms UnifiedPSD.GemPositiveRoot.gemP_nonneg_root_bracket
#print axioms UnifiedPSD.GemPositiveRoot.gemH_lower_gap_identity
#print axioms UnifiedPSD.GemPositiveRoot.gemH_gt_nine_quarters_of_bracket
#print axioms UnifiedPSD.GemPositiveRoot.gemP_nonneg_root_value_bracket
#print axioms UnifiedPSD.GemPositiveRoot.gemH_irrational_of_nonneg_root
#print axioms UnifiedPSD.GemPositiveRoot.gem_scalar_endpoint_irrational_of_root
#print axioms UnifiedPSD.GemPositiveRoot.gemP_existsUnique_nonneg_root
#print axioms UnifiedPSD.GemPositiveRoot.gem_exists_positive_root_irrational_value
