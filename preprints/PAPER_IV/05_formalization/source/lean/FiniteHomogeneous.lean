import RankTwoHomogeneous
import UnifiedPSD.MatchingGenerating
import Mathlib.Algebra.Order.Ring.Pow

/-! # Homogeneous bounds from inclusion moments -/

open scoped BigOperators

namespace UnifiedPSD.FiniteHomogeneous

open MatchingGenerating RankTwoHomogeneous

noncomputable section

variable {E Ω : Type*} [DecidableEq E]

def elementary (s : Finset E) (a : E → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ s.powersetCard k, ∏ e ∈ T, a e

theorem elementary_insert {s : Finset E} {x : E} (hx : x ∉ s)
    (a : E → ℝ) (k : ℕ) :
    elementary (insert x s) a (k + 1) = elementary s a (k + 1) + a x * elementary s a k := by
  have hn : ∀ T ∈ s.powersetCard k, x ∉ T := by
    intro T hT hxT
    exact hx ((Finset.mem_powersetCard.mp hT).1 hxT)
  have hdis : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT'
    exact hx ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self _ _))
  unfold elementary
  rw [Finset.powersetCard_succ_insert hx, Finset.sum_union hdis,
    Finset.sum_image (fun T hT U hU h => show T = U from by
      simpa [Finset.erase_insert, hn T hT, hn U hU] using
        congrArg (fun A : Finset E => A.erase x) h)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun T hT => Finset.prod_insert (hn T hT))

theorem elementary_le_poisson (s : Finset E) (a : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (k : ℕ) :
    elementary s a k ≤ (∑ e ∈ s, a e) ^ k / (k.factorial : ℝ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [elementary]
    | succ k =>
      rw [elementary, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
      simp
  | @insert x s hx ih =>
    cases k with
    | zero => simp [elementary]
    | succ k =>
      rw [elementary_insert hx, Finset.sum_insert hx]
      have hs : 0 ≤ ∑ e ∈ s, a e := Finset.sum_nonneg (fun e _ => ha e)
      calc
        elementary s a (k + 1) + a x * elementary s a k ≤
            (∑ e ∈ s, a e) ^ (k + 1) / ((k + 1).factorial : ℝ) +
              a x * ((∑ e ∈ s, a e) ^ k / (k.factorial : ℝ)) :=
          add_le_add (ih (k + 1)) (mul_le_mul_of_nonneg_left (ih k) (ha x))
        _ = ((∑ e ∈ s, a e) ^ (k + 1) +
            (k + 1) * (∑ e ∈ s, a e) ^ k * a x) / ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        _ ≤ (a x + ∑ e ∈ s, a e) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          have h := pow_add_mul_le_add_pow (b := a x) hs (by linarith [ha x]) (k + 1)
          simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_comm (a x)] using h

variable [Fintype E] [Fintype Ω]

theorem homogeneous_eq_inclusion (states : Ω → Finset E) (w : Ω → ℝ)
    (a : E → ℝ) (k : ℕ) :
    homogeneous states w a k =
      ∑ T ∈ (Finset.univ : Finset E).powersetCard k,
        inclusionMass w states T * ∏ e ∈ T, a e := by
  have hfilter (s : Finset E) : s.powersetCard k =
      ((Finset.univ : Finset E).powersetCard k).filter (fun T => T ⊆ s) := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  unfold homogeneous
  have hstate (ω : Ω) : (∑ T ∈ (states ω).powersetCard k, ∏ e ∈ T, a e) =
      ∑ T ∈ (Finset.univ : Finset E).powersetCard k,
        if T ⊆ states ω then ∏ e ∈ T, a e else 0 := by
    rw [hfilter (states ω), Finset.sum_filter]
  simp_rw [hstate, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  unfold inclusionMass BlockComposition.finiteMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hT : T ⊆ states ω <;> simp [hT]

/-- Every degree is bounded for the same law, provided all inclusion moments
are dominated by the product of its marginals. -/
theorem homogeneous_of_inclusion (states : Ω → Finset E) (w : Ω → ℝ)
    (z a : E → ℝ) (hz : ∀ e, 0 ≤ z e) (ha : ∀ e, 0 ≤ a e)
    (hinc : ∀ T, inclusionMass w states T ≤ ∏ e ∈ T, z e) (k : ℕ) :
    homogeneous states w a k ≤ (∑ e, z e * a e) ^ k / (k.factorial : ℝ) := by
  rw [homogeneous_eq_inclusion]
  calc
    _ ≤ ∑ T ∈ (Finset.univ : Finset E).powersetCard k,
        (∏ e ∈ T, z e) * ∏ e ∈ T, a e :=
      Finset.sum_le_sum (fun T _ => mul_le_mul_of_nonneg_right (hinc T)
        (Finset.prod_nonneg (fun e _ => ha e)))
    _ = elementary Finset.univ (fun e => z e * a e) k := by
      simp only [elementary, Finset.prod_mul_distrib]
    _ ≤ _ := elementary_le_poisson Finset.univ _ (fun e => mul_nonneg (hz e) (ha e)) k

end

end UnifiedPSD.FiniteHomogeneous
