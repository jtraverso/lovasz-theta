import FiniteHomogeneous
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Coefficientwise comparison for weighted matching polynomials

Formal power series are used only to package finite homogeneous coefficients.
The order below is defined coefficient by coefficient; it is independent of
pointwise inequalities between analytic generating functions.
-/

open scoped BigOperators

namespace UnifiedPSD.HomogeneousSeries

open RankTwoHomogeneous FiniteHomogeneous BlockComposition
open PowerSeries

noncomputable section

def CoeffLE (f g : PowerSeries ℝ) : Prop := ∀ k, coeff k f ≤ coeff k g

def CoeffNonneg (f : PowerSeries ℝ) : Prop := ∀ k, 0 ≤ coeff k f

theorem coeffNonneg_one : CoeffNonneg (1 : PowerSeries ℝ) := by
  intro k
  rw [coeff_one]
  split <;> norm_num

theorem coeffNonneg_mul {f g : PowerSeries ℝ} (hf : CoeffNonneg f) (hg : CoeffNonneg g) :
    CoeffNonneg (f * g) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hf i.1) (hg i.2))

theorem coeffLE_mul {f₁ f₂ g₁ g₂ : PowerSeries ℝ}
    (hf : CoeffLE f₁ f₂) (hg : CoeffLE g₁ g₂)
    (hf₁ : CoeffNonneg f₁) (hg₂ : CoeffNonneg g₂) :
    CoeffLE (f₁ * g₁) (f₂ * g₂) := by
  intro k
  simp only [coeff_mul]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (hg i.2) (hf₁ i.1)).trans
    (mul_le_mul_of_nonneg_right (hf i.1) (hg₂ i.2))

theorem coeffNonneg_prod {I : Type*} (s : Finset I) (f : I → PowerSeries ℝ)
    (hf : ∀ i ∈ s, CoeffNonneg (f i)) : CoeffNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNonneg_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact coeffNonneg_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem coeffLE_prod {I : Type*} (s : Finset I) (f g : I → PowerSeries ℝ)
    (h : ∀ i ∈ s, CoeffLE (f i) (g i))
    (hf : ∀ i ∈ s, CoeffNonneg (f i)) (hg : ∀ i ∈ s, CoeffNonneg (g i)) :
    CoeffLE (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    apply coeffLE_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hg j (Finset.mem_insert_of_mem hj)))
      (hf i (Finset.mem_insert_self _ _))
    exact coeffNonneg_prod s g (fun j hj => hg j (Finset.mem_insert_of_mem hj))

def poissonSeries (m : ℝ) : PowerSeries ℝ := rescale m (PowerSeries.exp ℝ)

theorem coeff_poissonSeries (m : ℝ) (k : ℕ) :
    coeff k (poissonSeries m) = m ^ k / (k.factorial : ℝ) := by
  simp [poissonSeries, coeff_rescale, coeff_exp, div_eq_mul_inv]

theorem poissonSeries_nonneg {m : ℝ} (hm : 0 ≤ m) : CoeffNonneg (poissonSeries m) := by
  intro k
  rw [coeff_poissonSeries]
  positivity

theorem poissonSeries_zero : poissonSeries 0 = 1 := by
  simp [poissonSeries]

theorem poissonSeries_add (a b : ℝ) :
    poissonSeries a * poissonSeries b = poissonSeries (a + b) :=
  exp_mul_exp_eq_exp_add a b

theorem prod_poissonSeries {I : Type*} (s : Finset I) (m : I → ℝ) :
    (∏ i ∈ s, poissonSeries (m i)) = poissonSeries (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poissonSeries_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, poissonSeries_add]

variable {E Ω : Type*}

def stateSeries (s : Finset E) (a : E → ℝ) : PowerSeries ℝ :=
  ∏ e ∈ s, (1 + C (a e) * X)

theorem coeff_stateSeries (s : Finset E) (a : E → ℝ) (k : ℕ) :
    coeff k (stateSeries s a) = elementary s a k := by
  unfold stateSeries
  rw [Finset.prod_one_add]
  simp_rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [elementary, Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  simp only [eq_comm]

theorem stateSeries_nonneg (s : Finset E) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    CoeffNonneg (stateSeries s a) := by
  intro k
  rw [coeff_stateSeries]
  exact Finset.sum_nonneg (fun T _ => Finset.prod_nonneg (fun e _ => ha e))

variable [Fintype Ω]

def expectedSeries (states : Ω → Finset E) (w : Ω → ℝ) (a : E → ℝ) : PowerSeries ℝ :=
  ∑ ω, C (w ω) * stateSeries (states ω) a

theorem coeff_expectedSeries (states : Ω → Finset E) (w : Ω → ℝ) (a : E → ℝ) (k : ℕ) :
    coeff k (expectedSeries states w a) = homogeneous states w a k := by
  simp only [expectedSeries, map_sum, coeff_C_mul, coeff_stateSeries, homogeneous, elementary]

theorem expectedSeries_nonneg (states : Ω → Finset E) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    CoeffNonneg (expectedSeries states w a) := by
  intro k
  rw [coeff_expectedSeries]
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hw ω)
    (Finset.sum_nonneg (fun T _ => Finset.prod_nonneg (fun e _ => ha e))))

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B]

theorem independent_series_expectation (q : B → S → ℝ) (F : B → S → PowerSeries ℝ) :
    (∑ x : B → S, C (independentWeight q x) * ∏ b, F b (x b)) =
      ∏ b, ∑ s, C (q b s) * F b s := by
  simp only [independentWeight, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun b s => C (q b s) * F b s)).symm

end

end UnifiedPSD.HomogeneousSeries
