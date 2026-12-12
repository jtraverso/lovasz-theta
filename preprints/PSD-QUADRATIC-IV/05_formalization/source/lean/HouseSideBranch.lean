import HouseWeightedObjectives
import Mathlib.Topology.Order.Compact

/-! # Attainment and compact maximization of the general side-roof branch -/

open scoped BigOperators

namespace UnifiedPSD.HouseSideBranch

open HouseWeightedObjectives HouseWeightedCoordinates HouseCoordinateMaximum HouseGramCoordinates
open DiagonalCouplingSupport DiagonalCouplingMaximum GraphAllocation GraphHouse HouseScalar

noncomputable section

def signChoice (c : ℝ) : ℝ := if 0 ≤ c then -1 else 1

theorem signChoice_sq (c : ℝ) : signChoice c ^ 2 = 1 := by
  unfold signChoice
  split_ifs <;> norm_num

theorem signChoice_mul (c : ℝ) : c * signChoice c = -|c| := by
  unfold signChoice
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_nonpos (le_of_not_ge h)]

/-- Every parameter in the printed branch has an attaining supported Gram matrix. -/
theorem sideValue_realized (w : Weights) (t p q : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ R : Matrix (Fin 5) (Fin 5) ℝ, SupportedCorrelation house R ∧ score w R = sideValue w t p q := by
  let σ := signChoice w.c
  let u := pack (Real.sqrt p) (Real.sqrt (1 - p)) (0 : Space Unit)
  let v := pack (Real.sqrt q) (σ * Real.sqrt (1 - q)) (0 : Space Unit)
  have hp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp0
  have hq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq0
  have hpc : (Real.sqrt (1 - p)) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hqc : (Real.sqrt (1 - q)) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hσ : σ ^ 2 = 1 := signChoice_sq w.c
  have hu : normSq u = 1 := by
    rw [normSq_pack, hp, hpc]
    simp
  have hv : normSq v = 1 := by
    rw [normSq_pack, hq, mul_pow, hσ, hqc]
    simp
  let A := Real.sqrt p * Real.sqrt q * Real.sqrt (1 - p) * Real.sqrt (1 - q)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hAsq : A ^ 2 = p * q * (1 - p) * (1 - q) := by
    dsimp [A]
    simp only [mul_pow, hp, hq, hpc, hqc]
  have hB : houseB p q = A := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hA0).mp
    change houseB p q ^ 2 = A ^ 2
    rw [houseB_sq p q hp0 hp1 hq0 hq1, hAsq]
  have hcoup : (coupling (couplingDiagonal t) u v) ^ 2 =
      t ^ 2 * p * q + (1 - p) * (1 - q) - 2 * t * σ * A := by
    rw [coupling_pack]
    simp only [inner_zero_left, add_zero]
    calc
      (-t * Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * (σ * Real.sqrt (1 - q))) ^ 2 =
          t ^ 2 * (Real.sqrt p) ^ 2 * (Real.sqrt q) ^ 2 +
            σ ^ 2 * (Real.sqrt (1 - p)) ^ 2 * (Real.sqrt (1 - q)) ^ 2 - 2 * t * σ * A := by
        dsimp [A]
        ring
      _ = _ := by rw [hp, hq, hpc, hqc, hσ]; ring
  have hvalue : coordinateValue w t u v = sideValue w t p q := by
    rw [coordinateValue_formula]
    change w.d * t ^ 2 + (1 - t ^ 2) * (w.a * (Real.sqrt p) ^ 2 + w.b * (Real.sqrt q) ^ 2) +
      w.alpha * (Real.sqrt (1 - p)) ^ 2 + w.beta * (σ * Real.sqrt (1 - q)) ^ 2 +
      w.c * (coupling (couplingDiagonal t) u v) ^ 2 = _
    rw [hp, hq, hpc, mul_pow, hσ, hqc, hcoup]
    unfold sideValue
    rw [hB]
    have hm := congrArg (fun a : ℝ => a * t * A) (signChoice_mul w.c)
    change (w.c * σ) * t * A = -|w.c| * t * A at hm
    nlinarith
  let s := Real.sqrt (1 - t ^ 2)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hts : t ^ 2 + s ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - t ^ 2)]; ring
  refine ⟨coordinateMatrix t s u v, coordinateMatrix_supported t s hts u v hu hv, ?_⟩
  rw [score_coordinateMatrix w t s hts]
  exact hvalue

def parameterCube : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)
def sideFunction (w : Weights) (x : Fin 3 → ℝ) : ℝ := sideValue w (x 0) (x 1) (x 2)
def sideMaximum (w : Weights) : ℝ := sSup (sideFunction w '' parameterCube)

theorem parameterCube_compact : IsCompact parameterCube := by
  simpa [parameterCube, Set.pi] using
    (isCompact_pi_infinite (fun _ : Fin 3 => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))))

theorem parameterCube_nonempty : parameterCube.Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  intro i _
  exact ⟨le_rfl, zero_le_one⟩

theorem continuous_sideFunction (w : Weights) : Continuous (sideFunction w) := by
  unfold sideFunction sideValue houseB
  fun_prop

theorem sideValue_le_maximum (w : Weights) (t p q : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    sideValue w t p q ≤ sideMaximum w := by
  have hb := (parameterCube_compact.image (continuous_sideFunction w)).bddAbove
  apply le_csSup hb
  refine ⟨![t, p, q], ?_, rfl⟩
  intro i _
  fin_cases i <;> exact ⟨by assumption, by assumption⟩

/-- The compact scalar maximum in Proposition C.2 is attained. -/
theorem sideMaximum_attained (w : Weights) : ∃ t p q : ℝ,
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ sideValue w t p q = sideMaximum w := by
  obtain ⟨x, hx, hm⟩ := parameterCube_compact.exists_isMaxOn parameterCube_nonempty
    (continuous_sideFunction w).continuousOn
  have he : sideMaximum w = sideFunction w x := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact hm hz
  exact ⟨x 0, x 1, x 2, (hx 0 trivial).1, (hx 0 trivial).2,
    (hx 1 trivial).1, (hx 1 trivial).2, (hx 2 trivial).1, (hx 2 trivial).2, he.symm⟩

theorem sideMaximum_le_value (w : Weights) : sideMaximum w ≤ value w := by
  obtain ⟨t, p, q, ht0, ht1, hp0, hp1, hq0, hq1, he⟩ := sideMaximum_attained w
  obtain ⟨R, hR, hv⟩ := sideValue_realized w t p q ht0 ht1 hp0 hp1 hq0 hq1
  rw [← he, ← hv]
  exact score_le_value w R hR

end

end UnifiedPSD.HouseSideBranch
