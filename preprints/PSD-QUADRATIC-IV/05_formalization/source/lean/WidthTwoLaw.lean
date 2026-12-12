import SquareBudgetFromKappa
import BinaryPairCuts

/-! # One finite law for every width-two budget vector

The scalar support reduction supplies every binary test. Bipartite cut
rounding and the general pair-capacity theorem then construct a single law
with all Poisson tests, rather than a different law for each activity.
-/

open scoped BigOperators

namespace UnifiedPSD.WidthTwoLaw

open CappedTwoSupport CappedPowerSupport WidthTwoScalar SquareBudgetFromKappa
open BinaryPairCuts PairCapacityCuts GeneralPairCapacity PoissonRankTwo

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def Compatible (e f : Bool × I) : Prop := e.1 ≠ f.1 ∧ e.2 ≠ f.2

instance : DecidableRel (Compatible (I := I)) := fun e f => inferInstanceAs (Decidable (e.1 ≠ f.1 ∧ e.2 ≠ f.2))

omit [Fintype I] [DecidableEq I] in
theorem compatible_symm (e f : Bool × I) (h : Compatible e f) : Compatible f e :=
  ⟨Ne.symm h.1, Ne.symm h.2⟩

omit [Fintype I] [DecidableEq I] in
theorem compatible_triangle_free (e f g : Bool × I)
    (hef : Compatible e f) (hfg : Compatible f g) (heg : Compatible g e) : False := by
  rcases e with ⟨a, i⟩
  rcases f with ⟨b, j⟩
  rcases g with ⟨c, k⟩
  cases a <;> cases b <;> cases c <;> simp [Compatible] at hef hfg heg

def rowVector (a b : I → ℝ) (e : Bool × I) : ℝ := if e.1 then b e.2 else a e.2

omit [DecidableEq I] in
theorem sum_rowVector (a b : I → ℝ) : (∑ e, rowVector a b e) = (∑ i, a i) + ∑ i, b i := by
  simp [rowVector, Fintype.sum_prod_type, add_comm]

theorem off_diagonal_sum (a b : I → ℝ) :
    (∑ i, ∑ j, if i ≠ j then a i * b j else 0) =
      (∑ i, a i) * (∑ j, b j) - ∑ i, a i * b i := by
  have hterm (i j : I) : (if i ≠ j then a i * b j else 0) =
      a i * b j - if j = i then a i * b i else 0 := by
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul_sum]

theorem quadratic_rowVector (a b : I → ℝ) :
    (∑ e, ∑ f, kernel Compatible (rowVector a b) e f) =
      2 * ((∑ i, a i) * (∑ i, b i) - ∑ i, a i * b i) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, kernel, Compatible, rowVector,
    Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, ne_eq, not_true_eq_false,
    false_and, true_and, ite_false, ite_true, Finset.sum_const_zero, zero_add, add_zero]
  rw [off_diagonal_sum, off_diagonal_sum]
  have he : (∑ i, b i * a i) = ∑ i, a i * b i :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [he]
  ring

theorem binarySlack_mask (z : Bool × I → ℝ) (S : Finset (Bool × I)) :
    binarySlack Compatible z S =
      1 - (∑ e, z e * indicator S e) +
        ∑ e, ∑ f, kernel Compatible (fun e => z e * indicator S e) e f := by
  unfold binarySlack
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  unfold kernel
  split_ifs <;> ring

/-- Every binary subset inequality for the powered width-two data. -/
theorem all_binary_tests [Nontrivial I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) ≤ 1) (hy : y ∈ cappedSimplex x)
    (t p : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1 ≤ p)
    (hsquare : SquareBudgetBound t p) (S : Finset (Bool × I)) :
    0 ≤ binarySlack Compatible (rowVector (fun i => t * x i ^ p) (fun i => t * y i ^ p)) S := by
  let xs : I → ℝ := fun i => if (false, i) ∈ S then x i else 0
  let ys : I → ℝ := fun i => if (true, i) ∈ S then y i else 0
  have hx0 : ∀ i, 0 ≤ xs i := by intro i; dsimp [xs]; split_ifs <;> [exact hx i; exact le_rfl]
  have hxl : ∀ i, xs i ≤ x i := by intro i; dsimp [xs]; split_ifs <;> [exact le_rfl; exact hx i]
  have hy0 : ∀ i, 0 ≤ ys i := by intro i; dsimp [ys]; split_ifs <;> [exact (hy.1 i).1; exact le_rfl]
  have hyl : ∀ i, ys i ≤ y i := by intro i; dsimp [ys]; split_ifs <;> [exact le_rfl; exact (hy.1 i).1]
  have hxsum : (∑ i, xs i) ≤ 1 := (Finset.sum_le_sum (fun i _ => hxl i)).trans hxs
  have hycap : ys ∈ cappedSimplex xs := ⟨fun i => ⟨hy0 i, by linarith [(hy.1 i).2, hxl i, hyl i]⟩,
    (Finset.sum_le_sum (fun i _ => hyl i)).trans hy.2⟩
  have hscalar := arbitrary_width_bound xs ys hx0 hxsum hycap t p ht0 ht1 hp hsquare
  have hmask : (fun e => rowVector (fun i => t * x i ^ p) (fun i => t * y i ^ p) e * indicator S e) =
      rowVector (fun i => t * xs i ^ p) (fun i => t * ys i ^ p) := by
    funext e
    rcases e with ⟨b, i⟩
    cases b
    · by_cases h : (false, i) ∈ S <;> simp [rowVector, indicator, xs, h, Real.zero_rpow (by linarith : p ≠ 0)]
    · by_cases h : (true, i) ∈ S <;> simp [rowVector, indicator, ys, h, Real.zero_rpow (by linarith : p ≠ 0)]
  rw [binarySlack_mask, hmask, sum_rowVector, quadratic_rowVector]
  unfold twoRowValue CappedPowerSupport.rowMass at hscalar
  linarith

/-- Full Poisson law, derived from budgets and the actual square's κ. -/
theorem exists_poisson_law [Nontrivial I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxs : (∑ i, x i) ≤ 1) (hy : y ∈ cappedSimplex x)
    (t p : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 1 ≤ p)
    (ht : t ≤ GraphPoweredRetention.kappa GraphC4.square (2 * p)) :
    Nonempty (FinitePoissonLaw (pairState Compatible)
      (rowVector (fun i => t * x i ^ p) (fun i => t * y i ^ p))) := by
  let z := rowVector (fun i => t * x i ^ p) (fun i => t * y i ^ p)
  have hz : ∀ e, 0 ≤ z e := by
    rintro ⟨b, i⟩
    cases b
    · exact mul_nonneg ht0 (Real.rpow_nonneg (hx i) p)
    · exact mul_nonneg ht0 (Real.rpow_nonneg (hy.1 i).1 p)
  have hcut := cutTests_of_bipartite Compatible compatible_symm Prod.fst
    (fun _ _ h => h.1) z hz
    (all_binary_tests x y hx hxs hy t p ht0 ht1 hp
      (squareBudgetBound_of_le_kappa t p ht0 ht1 (by linarith) ht))
  apply (poisson_iff_pair_capacities Compatible compatible_symm compatible_triangle_free z hz).mpr
  exact pairMassesOfCutTests Compatible compatible_symm z hz hcut

end

end UnifiedPSD.WidthTwoLaw
