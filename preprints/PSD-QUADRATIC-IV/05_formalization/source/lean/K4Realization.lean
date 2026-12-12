import K4GramBound

/-! # An explicit planar attaining realization of the four-clique witness -/

namespace UnifiedPSD.K4Realization

open PlaneUnit TriangleElliptope K4GramBound

noncomputable section

def a : ℝ := Real.sqrt (2 + Real.sqrt 2) / 2
def b : ℝ := Real.sqrt (2 - Real.sqrt 2) / 2

theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]

theorem a_sq : a ^ 2 = (2 + Real.sqrt 2) / 4 := by
  unfold a
  rw [div_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem b_sq : b ^ 2 = (2 - Real.sqrt 2) / 4 := by
  unfold b
  rw [div_pow, Real.sq_sqrt (by linarith [sqrt_two_le_two])]
  norm_num

theorem a_mul_b : a * b = Real.sqrt 2 / 4 := by
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hsq : (a * b) ^ 2 = (1 : ℝ) / 8 := by
    rw [mul_pow, a_sq, b_sq]
    nlinarith [sqrt_two_sq]
  nlinarith [hsq, sqrt_two_sq, mul_nonneg ha hb, Real.sqrt_nonneg (2 : ℝ)]

def planeVectors : Fin 4 → Vec :=
  ![(1, 0), (a, b), (Real.sqrt 2 / 2, Real.sqrt 2 / 2), (b, a)]

theorem planeVectors_unit (i : Fin 4) : PlaneUnit.Unit (planeVectors i) := by
  fin_cases i <;> simp [planeVectors, PlaneUnit.Unit]
  · nlinarith [a_sq, b_sq]
  · nlinarith [sqrt_two_sq]
  · nlinarith [a_sq, b_sq]

def vectors : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i => planeVector (planeVectors i)

theorem vectors_norm (i : Fin 4) : ‖vectors i‖ = 1 := by
  have h : inner ℝ (vectors i) (vectors i) = 1 := by
    rw [show vectors i = planeVector (planeVectors i) from rfl, planeVector_inner]
    simpa [PlaneUnit.Unit, PlaneUnit.dot, pow_two] using planeVectors_unit i
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (vectors i)]

theorem attained_score : score vectors = 1 + Real.sqrt 2 := by
  unfold score vectors
  simp only [planeVector_inner]
  simp [planeVectors, PlaneUnit.dot]
  have h : (a * (Real.sqrt 2 / 2) + b * (Real.sqrt 2 / 2)) ^ 2 +
      (Real.sqrt 2 / 2 * b + Real.sqrt 2 / 2 * a) ^ 2 = (a + b) ^ 2 := by
    have htwo := sqrt_two_sq
    nlinarith [congrArg (fun x : ℝ => (a + b) ^ 2 * x) htwo]
  nlinarith [h, a_sq, b_sq, a_mul_b]

end

end UnifiedPSD.K4Realization
