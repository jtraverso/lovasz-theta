import GemGramScalars

/-! # The singular gem scalar identity derived from an actual eigenvector -/

namespace UnifiedPSD.GemEigenScalars

open GemGramScalars

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem singular_identity (X Y Z W v : H)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1) (hW : ‖W‖ = 1)
    (hv : ‖v‖ = 1)
    (hXZ : inner ℝ X Z = 0) (hXW : inner ℝ X W = 0) (hYW : inner ℝ Y W = 0)
    (μ : ℝ) (hμ : 0 < μ)
    (heig : μ • v = inner ℝ v Y • Y + inner ℝ v Z • Z -
      inner ℝ v X • X - inner ℝ v W • W) :
    (μ ^ 2 - defect X Y) * (μ ^ 2 - defect W Z) =
      |inner ℝ Y Z| ^ 2 * (μ + 1) ^ 2 := by
  let a := inner ℝ v X
  let b := inner ℝ v Y
  let c := inner ℝ v W
  let d := inner ℝ v Z
  let x := inner ℝ X Y
  let y := inner ℝ Y Z
  let z := inner ℝ W Z
  have hYX : inner ℝ Y X = x := real_inner_comm X Y
  have hZX : inner ℝ Z X = 0 := by rw [real_inner_comm X Z]; exact hXZ
  have hWX : inner ℝ W X = 0 := by rw [real_inner_comm X W]; exact hXW
  have hWY : inner ℝ W Y = 0 := by rw [real_inner_comm Y W]; exact hYW
  have hZY : inner ℝ Z Y = y := real_inner_comm Y Z
  have hZW : inner ℝ Z W = z := real_inner_comm W Z
  have h1 : μ * a = b * x - a := by
    have h := congrArg (fun q : H => inner ℝ q X) heig
    simpa [a, b, x, inner_smul_left, inner_add_left, inner_sub_left, hX,
      hYX, hZX, hWX] using h
  have h4 : μ * c = d * z - c := by
    have h := congrArg (fun q : H => inner ℝ q W) heig
    simpa [c, d, z, inner_smul_left, inner_add_left, inner_sub_left, hW,
      hXW, hYW, hZW] using h
  have h2 : μ * b = b + d * y - a * x := by
    have h := congrArg (fun q : H => inner ℝ q Y) heig
    simpa [a, b, d, x, y, inner_smul_left, inner_add_left, inner_sub_left, hY,
      hZY, hWY] using h
  have h3 : μ * d = b * y + d - c * z := by
    have h := congrArg (fun q : H => inner ℝ q Z) heig
    simpa [b, c, d, y, z, inner_smul_left, inner_add_left, inner_sub_left, hZ,
      hXZ] using h
  have hm : μ = b ^ 2 + d ^ 2 - a ^ 2 - c ^ 2 := by
    have h := congrArg (fun q : H => inner ℝ q v) heig
    have hVX : inner ℝ X v = a := real_inner_comm v X
    have hVY : inner ℝ Y v = b := real_inner_comm v Y
    have hVZ : inner ℝ Z v = d := real_inner_comm v Z
    have hVW : inner ℝ W v = c := real_inner_comm v W
    simpa [a, b, c, d, inner_smul_left, inner_add_left, inner_sub_left, hv,
      hVX, hVY, hVZ, hVW, pow_two] using h
  have hn : b ≠ 0 ∨ d ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hb, hd⟩
    rw [hb, hd] at hm
    nlinarith [sq_nonneg a, sq_nonneg c]
  have he2 : (μ ^ 2 - (1 - x ^ 2)) * b = (μ + 1) * y * d := by
    have hh1 := congrArg (fun q : ℝ => x * q) h1
    have hh2 := congrArg (fun q : ℝ => (μ + 1) * q) h2
    linear_combination hh2 - hh1
  have he3 : (μ ^ 2 - (1 - z ^ 2)) * d = (μ + 1) * y * b := by
    have hh4 := congrArg (fun q : ℝ => z * q) h4
    have hh3 := congrArg (fun q : ℝ => (μ + 1) * q) h3
    linear_combination hh3 - hh4
  change (μ ^ 2 - (1 - x ^ 2)) * (μ ^ 2 - (1 - z ^ 2)) = |y| ^ 2 * (μ + 1) ^ 2
  rw [sq_abs]
  rcases hn with hb | hd
  · apply mul_right_cancel₀ hb
    calc
      (μ ^ 2 - (1 - x ^ 2)) * (μ ^ 2 - (1 - z ^ 2)) * b =
          (μ ^ 2 - (1 - z ^ 2)) * ((μ ^ 2 - (1 - x ^ 2)) * b) := by ring
      _ = (μ ^ 2 - (1 - z ^ 2)) * ((μ + 1) * y * d) := by rw [he2]
      _ = (μ + 1) * y * ((μ ^ 2 - (1 - z ^ 2)) * d) := by ring
      _ = (μ + 1) * y * ((μ + 1) * y * b) := by rw [he3]
      _ = y ^ 2 * (μ + 1) ^ 2 * b := by ring
  · apply mul_right_cancel₀ hd
    calc
      (μ ^ 2 - (1 - x ^ 2)) * (μ ^ 2 - (1 - z ^ 2)) * d =
          (μ ^ 2 - (1 - x ^ 2)) * ((μ ^ 2 - (1 - z ^ 2)) * d) := by ring
      _ = (μ ^ 2 - (1 - x ^ 2)) * ((μ + 1) * y * b) := by rw [he3]
      _ = (μ + 1) * y * ((μ ^ 2 - (1 - x ^ 2)) * b) := by ring
      _ = (μ + 1) * y * ((μ + 1) * y * d) := by rw [he2]
      _ = y ^ 2 * (μ + 1) ^ 2 * d := by ring

/-- All scalar hypotheses used by the gem's nonlinear certificate are
derived from its unit path vectors and a positive Rayleigh maximizer. -/
theorem scalar_upper_bound (X Y Z W v : H)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1) (hW : ‖W‖ = 1)
    (hv : ‖v‖ = 1)
    (hXZ : inner ℝ X Z = 0) (hXW : inner ℝ X W = 0) (hYW : inner ℝ Y W = 0)
    (μ : ℝ) (hμ : 0 < μ)
    (heig : μ • v = inner ℝ v Y • Y + inner ℝ v Z • Z -
      inner ℝ v X • X - inner ℝ v W • W)
    (hbound : ∀ q : H, apexValue X Y Z W q ≤ μ * ‖q‖ ^ 2) :
    (inner ℝ X Y) ^ 2 + (inner ℝ Z W) ^ 2 - (inner ℝ Y Z) ^ 2 + μ ≤
      GemAlgebra.gemH μ := by
  have hp := defect_nonneg X Y hX hY
  have hq := defect_nonneg W Z hW hZ
  have hpq := path_defects X Y Z W hX hY hZ hW hXZ hXW hYW
  have hlp := defect_le_square_of_rayleigh X Y Z W hX hY hXW hYW μ hbound
  have hWX : inner ℝ W X = 0 := by rw [real_inner_comm X W]; exact hXW
  have hZX : inner ℝ Z X = 0 := by rw [real_inner_comm X Z]; exact hXZ
  have hreverse : ∀ q : H, apexValue W Z Y X q ≤ μ * ‖q‖ ^ 2 := by
    intro q
    have h := hbound q
    unfold apexValue at h ⊢
    linarith
  have hlq := defect_le_square_of_rayleigh W Z Y X hW hZ hWX hZX μ hreverse
  have hdet := singular_identity X Y Z W v hX hY hZ hW hv hXZ hXW hYW μ hμ heig
  have h := GemAlgebra.gem_objective_le μ (defect X Y) (defect W Z)
    |inner ℝ Y Z| hμ hp hq (abs_nonneg _) hpq hlp hlq hdet
  have hZW : inner ℝ W Z = inner ℝ Z W := real_inner_comm Z W
  simp only [defect, sq_abs, hZW] at h
  linarith only [h]

end

end UnifiedPSD.GemEigenScalars
