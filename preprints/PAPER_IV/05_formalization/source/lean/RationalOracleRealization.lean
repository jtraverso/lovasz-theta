import RationalOracleBounds

/-! # The explicit rational triangle evaluator returns the realized optimum -/

namespace UnifiedPSD.RationalOracleRealization

open PlaneUnit TriangleSupportScalar TriangleRationalOracle RationalOracleBounds

noncomputable section

theorem nonzero_oracle_data_realized (a b c : ℚ) (hab : a * b ≠ 0) :
    ∃ w : RationalWitness a b c,
      w.r = (triangleOracle a b c).r ∧ w.s = (triangleOracle a b c).s ∧
      w.t = (triangleOracle a b c).t ∧ w.value = (triangleOracle a b c).value := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  let ρ := bestRationalRadius a b c
  let τ := bestRationalParameter a b c
  let H := bestRationalValue a b c
  obtain ⟨hρ, hτ, hrad, hH, hm⟩ := rational_scalar_maximum a b c hab
  change (0 : ℝ) ≤ ρ at hρ
  change (τ : ℝ) ∈ Set.Icc (-1) 1 at hτ
  change (ρ : ℝ) ^ 2 = radicand a b τ at hrad
  change (H : ℝ) = (ρ : ℝ) + c * τ at hH
  change ∀ z ∈ Set.Icc (-1 : ℝ) 1,
    Real.sqrt (radicand a b z) + c * z ≤ (H : ℝ) at hm
  let w : ℝ := Real.sqrt (1 - (τ : ℝ) ^ 2)
  have hw0 : 0 ≤ 1 - (τ : ℝ) ^ 2 := by nlinarith [hτ.1, hτ.2]
  have hw : w ^ 2 = 1 - (τ : ℝ) ^ 2 := Real.sq_sqrt hw0
  let Y : Vec := (1, 0)
  let Z : Vec := ((τ : ℝ), w)
  have hY : PlaneUnit.Unit Y := by norm_num [PlaneUnit.Unit, Y]
  have hZ : PlaneUnit.Unit Z := by dsimp [PlaneUnit.Unit, Z]; nlinarith [hw]
  have hYZ : dot Y Z = (τ : ℝ) := by simp [dot, Y, Z]
  have hnorm : ((a : ℝ) + b * τ) ^ 2 + ((b : ℝ) * w) ^ 2 = (ρ : ℝ) ^ 2 := by
    have hbw := congrArg (fun q : ℝ => (b : ℝ) ^ 2 * q) hw
    dsimp [radicand] at hrad
    nlinarith [hbw, hrad]
  have hbound : ∀ X Y Z : Vec, PlaneUnit.Unit X → PlaneUnit.Unit Y → PlaneUnit.Unit Z →
      triangleObjective a b c X Y Z ≤ (H : ℝ) := by
    intro X' Y' Z' hX' hY' hZ'
    have hlin := linear_inner_le a b X' Y' Z' hX' hY' hZ'
    have hmax := hm (dot Y' Z') (dot_mem Y' Z' hY' hZ')
    dsimp [triangleObjective]
    linarith
  by_cases hρ0 : ρ = 0
  · have hρ0' : (ρ : ℝ) = 0 := by exact_mod_cast hρ0
    have hab0 : (a : ℝ) + b * τ = 0 := by
      rw [hρ0'] at hnorm
      nlinarith [sq_nonneg ((b : ℝ) * w)]
    let witness : RationalWitness a b c := {
      r := 1
      s := τ
      t := τ
      value := H
      x := Y
      y := Y
      z := Z
      x_unit := hY
      y_unit := hY
      z_unit := hZ
      xy := by simp [dot, Y]
      xz := hYZ
      yz := hYZ
      attained := by
        dsimp [triangleObjective]
        rw [hYZ]
        have hYY : dot Y Y = 1 := by simp [dot, Y]
        rw [hYY]
        rw [hρ0'] at hH
        linarith
      scalar_maximal := hm
      maximal := hbound }
    refine ⟨witness, ?_, ?_, ?_, ?_⟩ <;>
      simp [witness, triangleOracle, ha, hb, hρ0, ρ, τ, H]
  · have hρ0' : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ0
    let r : ℚ := (a + b * τ) / ρ
    let s : ℚ := (b + a * τ) / ρ
    let X : Vec := (((a : ℝ) + b * τ) / ρ, ((b : ℝ) * w) / ρ)
    have hX : PlaneUnit.Unit X := by
      dsimp [PlaneUnit.Unit, X]
      rw [div_pow, div_pow, ← add_div, hnorm]
      exact div_self (pow_ne_zero 2 hρ0')
    have hXY : dot X Y = (r : ℝ) := by simp [dot, X, Y, r]
    have hXZ : dot X Z = (s : ℝ) := by
      dsimp [dot, X, Z, s]
      push_cast
      field_simp
      nlinarith [congrArg (fun q : ℝ => (b : ℝ) * q) hw]
    let witness : RationalWitness a b c := {
      r := r
      s := s
      t := τ
      value := H
      x := X
      y := Y
      z := Z
      x_unit := hX
      y_unit := hY
      z_unit := hZ
      xy := hXY
      xz := hXZ
      yz := hYZ
      attained := by
        dsimp [triangleObjective]
        rw [hXY, hXZ, hYZ, hH]
        have hval := TriangleScalar.reconstructed_objective
          (a : ℝ) b c ρ τ hρ0' hrad
        simpa [r, s] using hval
      scalar_maximal := hm
      maximal := hbound }
    refine ⟨witness, ?_, ?_, ?_, ?_⟩ <;>
      simp [witness, triangleOracle, ha, hb, hρ0, r, s, ρ, τ, H]


/-- All four rational outputs of the fixed evaluator belong to a genuine
planar maximizing witness. This is stronger than a value-only oracle. -/
theorem triangleOracle_realized (a b c : ℚ) :
    ∃ w : RationalWitness a b c,
      w.r = (triangleOracle a b c).r ∧ w.s = (triangleOracle a b c).s ∧
      w.t = (triangleOracle a b c).t ∧ w.value = (triangleOracle a b c).value := by
  by_cases ha : a = 0
  · subst a
    refine ⟨zero_first_witness b c, ?_⟩
    simp [triangleOracle, zero_first_witness]
  · by_cases hb : b = 0
    · subst b
      refine ⟨swap_witness (zero_first_witness a c), ?_⟩
      simp [triangleOracle, ha, swap_witness, zero_first_witness]
    · exact nonzero_oracle_data_realized a b c (mul_ne_zero ha hb)

end

end UnifiedPSD.RationalOracleRealization
