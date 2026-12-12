import UnifiedPSD.PoissonRankTwo
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# The general rank-two compatibility estimate and pair-mass construction

This file uses a finite compatibility relation on edges. Its triangle-free
condition says exactly that no three edges are pairwise compatible. The
weighted compatibility inequality is proved here, without importing it as
a hypothesis. Ordered pair indices are used with half masses, so each
unordered compatible pair receives its prescribed mass exactly once.
-/

open scoped BigOperators

namespace UnifiedPSD.GeneralPairCapacity

open PoissonRankTwo

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

def neighborWeight (C : E → E → Prop) [DecidableRel C] (b : E → ℝ) (e : E) : ℝ :=
  ∑ f, if C e f then b f else 0

def orderedQuadratic (C : E → E → Prop) [DecidableRel C] (b : E → ℝ) : ℝ :=
  ∑ e, b e * neighborWeight C b e

omit [DecidableEq E] in
theorem neighborWeight_nonneg (C : E → E → Prop) [DecidableRel C]
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) (e : E) :
    0 ≤ neighborWeight C b e := by
  apply Finset.sum_nonneg
  intro f _
  split
  · exact hb f
  · exact le_refl 0

omit [DecidableEq E] in
theorem neighborWeight_add_le (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e)
    (htri : ∀ e f g, C e f → C f g → C g e → False)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) {e f : E} (hef : C e f) :
    neighborWeight C b e + neighborWeight C b f ≤ ∑ g, b g := by
  rw [neighborWeight, neighborWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  by_cases heg : C e g
  · have hfg : ¬ C f g := fun hfg => htri e f g hef hfg (hsym e g heg)
    simp [heg, hfg]
  · by_cases hfg : C f g
    · simp [heg, hfg]
    · simp [heg, hfg, hb g]

omit [DecidableEq E] in
theorem weighted_cauchy (b d : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (∑ e, b e * d e) ^ 2 ≤ (∑ e, b e) * ∑ e, b e * d e ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
    (fun e => Real.sqrt (b e)) (fun e => Real.sqrt (b e) * d e)
  have hprod : ∀ e, Real.sqrt (b e) * (Real.sqrt (b e) * d e) = b e * d e := by
    intro e
    rw [← mul_assoc, Real.mul_self_sqrt (hb e)]
  have hsquare : ∀ e, (Real.sqrt (b e) * d e) ^ 2 = b e * d e ^ 2 := by
    intro e
    rw [mul_pow, Real.sq_sqrt (hb e)]
  simpa only [hprod, hsquare, Real.sq_sqrt (hb _)] using h

omit [DecidableEq E] in
theorem neighbor_square_expansion (C : E → E → Prop) [DecidableRel C]
    (b : E → ℝ) :
    (∑ e, b e * neighborWeight C b e ^ 2) =
      ∑ e, ∑ f, if C e f then b e * b f * neighborWeight C b e else 0 := by
  apply Finset.sum_congr rfl
  intro e _
  calc
    b e * neighborWeight C b e ^ 2 =
        (b e * neighborWeight C b e) * ∑ f, if C e f then b f else 0 := by
      change b e * neighborWeight C b e ^ 2 =
        (b e * neighborWeight C b e) * neighborWeight C b e
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hef : C e f
      · simp only [ite_eq_left hef]
        ring
      · simp only [ite_eq_right hef, mul_zero]

omit [DecidableEq E] in
theorem neighbor_square_expansion_right (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e) (b : E → ℝ) :
    (∑ e, b e * neighborWeight C b e ^ 2) =
      ∑ e, ∑ f, if C e f then b e * b f * neighborWeight C b f else 0 := by
  rw [neighbor_square_expansion C b, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : C e f
  · simp only [h, hsym e f h, ite_true]
    ring
  · have h' : ¬ C f e := fun h' => h (hsym f e h')
    simp [h, h']

omit [DecidableEq E] in
theorem neighbor_square_bound (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e)
    (htri : ∀ e f g, C e f → C f g → C g e → False)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    2 * (∑ e, b e * neighborWeight C b e ^ 2) ≤
      (∑ e, b e) * orderedQuadratic C b := by
  have hexpand : 2 * (∑ e, b e * neighborWeight C b e ^ 2) =
      ∑ e, ∑ f, if C e f then
        b e * b f * (neighborWeight C b e + neighborWeight C b f) else 0 := by
    calc
      2 * (∑ e, b e * neighborWeight C b e ^ 2) =
          (∑ e, b e * neighborWeight C b e ^ 2) +
          (∑ e, b e * neighborWeight C b e ^ 2) := by ring
      _ = _ := by
        conv_lhs =>
          lhs
          rw [neighbor_square_expansion C b]
        conv_lhs =>
          rhs
          rw [neighbor_square_expansion_right C hsym b]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hef : C e f <;> simp only [hef, ite_true, ite_false] <;> ring
  have hsum : (∑ e, ∑ f, if C e f then b e * b f * (∑ g, b g) else 0) =
      (∑ g, b g) * orderedQuadratic C b := by
    simp only [orderedQuadratic, neighborWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    by_cases hef : C e f
    · simp only [ite_eq_left hef]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      ring
    · simp only [ite_eq_right hef, mul_zero]
  rw [hexpand, ← hsum]
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro f _
  by_cases hef : C e f
  · simp only [ite_eq_left hef]
    exact mul_le_mul_of_nonneg_left (neighborWeight_add_le C hsym htri b hb hef)
      (mul_nonneg (hb e) (hb f))
  · simp [hef]

omit [DecidableEq E] in
/-- Weighted Mantel inequality in ordered-pair form. Dividing by two gives
the unordered compatibility bound in Lemma 4.2 of Paper IV. -/
theorem weighted_compatibility_bound (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e)
    (htri : ∀ e f g, C e f → C f g → C g e → False)
    (b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    orderedQuadratic C b ≤ (∑ e, b e) ^ 2 / 2 := by
  have hS : 0 ≤ ∑ e, b e := Finset.sum_nonneg (fun e _ => hb e)
  have hT : 0 ≤ orderedQuadratic C b :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hb e) (neighborWeight_nonneg C b hb e))
  have hC := weighted_cauchy b (neighborWeight C b) hb
  have hB := neighbor_square_bound C hsym htri b hb
  have hBS := mul_le_mul_of_nonneg_left hB hS
  change orderedQuadratic C b ^ 2 ≤
    (∑ e, b e) * ∑ e, b e * neighborWeight C b e ^ 2 at hC
  by_cases hzero : orderedQuadratic C b = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < orderedQuadratic C b := lt_of_le_of_ne hT (Ne.symm hzero)
    nlinarith

/-- A common finite space containing empty, singleton and ordered-pair states.
Incompatible ordered pairs are sent to the empty state. -/
def pairState (C : E → E → Prop) [DecidableRel C] :
    Option (E ⊕ (E × E)) → Finset E
  | none => ∅
  | some (.inl e) => {e}
  | some (.inr (e, f)) => if C e f then {e, f} else ∅

def rowMass (q : E → E → ℝ) (e : E) : ℝ := ∑ f, q e f

def totalOrderedMass (q : E → E → ℝ) : ℝ := ∑ e, ∑ f, q e f

/-- The inequalities in (4.2), written with a symmetric ordered array.
The total is divided by two, because each unordered pair has two indices. -/
structure FeasiblePairMasses (C : E → E → Prop) (z : E → ℝ) where
  q : E → E → ℝ
  symmetric : ∀ e f, q e f = q f e
  supported : ∀ e f, ¬ C e f → q e f = 0
  nonneg : ∀ e f, 0 ≤ q e f
  cap : ∀ e f, q e f ≤ 2 * z e * z f
  incidence : ∀ e, rowMass q e ≤ z e
  total : (∑ e, z e) - 1 ≤ totalOrderedMass q / 2

def pairWeight (z : E → ℝ) (q : E → E → ℝ) :
    Option (E ⊕ (E × E)) → ℝ
  | none => 1 - (∑ e, z e) + totalOrderedMass q / 2
  | some (.inl e) => z e - rowMass q e
  | some (.inr (e, f)) => q e f / 2

omit [DecidableEq E] in
theorem pairWeight_normalized (z : E → ℝ) (q : E → E → ℝ) :
    ∑ ω, pairWeight z q ω = 1 := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    pairWeight, rowMass, totalOrderedMass, Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

omit [DecidableEq E] in
theorem pairWeight_nonneg (C : E → E → Prop) (z : E → ℝ)
    (m : FeasiblePairMasses C z) (ω : Option (E ⊕ (E × E))) :
    0 ≤ pairWeight z m.q ω := by
  cases ω with
  | none =>
    change 0 ≤ 1 - (∑ e, z e) + totalOrderedMass m.q / 2
    linarith [m.total]
  | some a =>
    cases a with
    | inl e => exact sub_nonneg.mpr (m.incidence e)
    | inr p => exact div_nonneg (m.nonneg p.1 p.2) (by norm_num)

omit [Fintype E] in
theorem pair_marginal_term (C : E → E → Prop) [DecidableRel C]
    (hirr : ∀ e, ¬ C e e) (q : E → E → ℝ)
    (hsupp : ∀ e f, ¬ C e f → q e f = 0) (e f i : E) :
    (if i ∈ pairState C (some (.inr (e, f))) then q e f / 2 else 0) =
      (if e = i then q e f / 2 else 0) +
      (if f = i then q e f / 2 else 0) := by
  by_cases hef : C e f
  · have hne : e ≠ f := by
      intro h
      subst f
      exact hirr e hef
    by_cases hei : e = i
    · subst e
      simp [pairState, hef, Ne.symm hne]
    · by_cases hfi : f = i
      · subst f
        simp [pairState, hef, hei]
      · simp [pairState, hef, hei, hfi, Ne.symm hei, Ne.symm hfi]
  · simp [pairState, hef, hsupp e f hef]

theorem pairWeight_marginal (C : E → E → Prop) [DecidableRel C]
    (hirr : ∀ e, ¬ C e e) (z : E → ℝ) (q : E → E → ℝ)
    (hsym : ∀ e f, q e f = q f e)
    (hsupp : ∀ e f, ¬ C e f → q e f = 0) (i : E) :
    (∑ ω, if i ∈ pairState C ω then pairWeight z q ω else 0) = z i := by
  have hpair : (∑ e, ∑ f,
      if i ∈ pairState C (some (.inr (e, f))) then q e f / 2 else 0) = rowMass q i := by
    simp_rw [pair_marginal_term C hirr q hsupp, Finset.sum_add_distrib]
    have hleft : (∑ e, ∑ f, if e = i then q e f / 2 else 0) = rowMass q i / 2 := by
      rw [Finset.sum_comm]
      simp [rowMass, ← Finset.sum_div]
    have hright : (∑ e, ∑ f, if f = i then q e f / 2 else 0) = rowMass q i / 2 := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hsym _ i]
      simp [rowMass, ← Finset.sum_div]
    rw [hleft, hright]
    ring
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (if i ∈ (∅ : Finset E) then _ else 0) +
      ((∑ e, if i ∈ ({e} : Finset E) then z e - rowMass q e else 0) +
      ∑ e, ∑ f, if i ∈ pairState C (some (.inr (e, f))) then q e f / 2 else 0) = z i
  rw [hpair]
  simp

omit [Fintype E] in
theorem pair_transform_term (C : E → E → Prop) [DecidableRel C]
    (hirr : ∀ e, ¬ C e e) (q : E → E → ℝ)
    (hsupp : ∀ e f, ¬ C e f → q e f = 0) (a : E → ℝ) (e f : E) :
    q e f / 2 * ∏ i ∈ pairState C (some (.inr (e, f))), (1 + a i) =
      (q e f + q e f * a e + q e f * a f + q e f * a e * a f) / 2 := by
  by_cases hef : C e f
  · have hne : e ≠ f := by
      intro h
      subst f
      exact hirr e hef
    simp [pairState, hef, hne]
    ring
  · simp [pairState, hef, hsupp e f hef]

omit [DecidableEq E] in
theorem ordered_sum_left (q : E → E → ℝ) (a : E → ℝ) :
    (∑ e, ∑ f, q e f * a e) = ∑ e, rowMass q e * a e := by
  simp only [rowMass, Finset.sum_mul]

omit [DecidableEq E] in
theorem ordered_sum_right (q : E → E → ℝ)
    (hsym : ∀ e f, q e f = q f e) (a : E → ℝ) :
    (∑ e, ∑ f, q e f * a f) = ∑ e, rowMass q e * a e := by
  rw [Finset.sum_comm]
  simp_rw [hsym]
  exact ordered_sum_left q a

def pairQuadratic (q : E → E → ℝ) (a : E → ℝ) : ℝ :=
  (∑ e, ∑ f, q e f * a e * a f) / 2

theorem pairWeight_transform (C : E → E → Prop) [DecidableRel C]
    (hirr : ∀ e, ¬ C e e) (z a : E → ℝ) (q : E → E → ℝ)
    (hsym : ∀ e f, q e f = q f e)
    (hsupp : ∀ e f, ¬ C e f → q e f = 0) :
    (∑ ω, pairWeight z q ω * ∏ e ∈ pairState C ω, (1 + a e)) =
      1 + (∑ e, z e * a e) + pairQuadratic q a := by
  have hsingle : (∑ e, (z e - rowMass q e) * (1 + a e)) =
      (∑ e, z e) - totalOrderedMass q + (∑ e, z e * a e) -
        (∑ e, rowMass q e * a e) := by
    simp only [sub_mul, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [totalOrderedMass, rowMass]
    ring
  have hpair : (∑ e, ∑ f, q e f / 2 *
      ∏ i ∈ pairState C (some (.inr (e, f))), (1 + a i)) =
      totalOrderedMass q / 2 + (∑ e, rowMass q e * a e) + pairQuadratic q a := by
    simp_rw [pair_transform_term C hirr q hsupp a]
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [ordered_sum_left q a, ordered_sum_right q hsym a]
    unfold totalOrderedMass pairQuadratic
    ring
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (1 - (∑ e, z e) + totalOrderedMass q / 2) *
      (∏ e ∈ (∅ : Finset E), (1 + a e)) +
      ((∑ e, (z e - rowMass q e) * ∏ i ∈ ({e} : Finset E), (1 + a i)) +
       ∑ e, ∑ f, q e f / 2 * ∏ i ∈ pairState C (some (.inr (e, f))), (1 + a i)) = _
  simp only [Finset.prod_empty, Finset.prod_singleton, mul_one]
  rw [hsingle, hpair]
  ring

omit [DecidableEq E] in
theorem pairQuadratic_le (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e)
    (htri : ∀ e f g, C e f → C f g → C g e → False)
    (z a : E → ℝ) (hz : ∀ e, 0 ≤ z e) (ha : ∀ e, 0 ≤ a e)
    (m : FeasiblePairMasses C z) :
    pairQuadratic m.q a ≤ (∑ e, z e * a e) ^ 2 / 2 := by
  have hterm : ∀ e f, m.q e f * a e * a f ≤
      2 * (if C e f then (z e * a e) * (z f * a f) else 0) := by
    intro e f
    by_cases hef : C e f
    · simp only [ite_eq_left hef]
      have h := mul_le_mul_of_nonneg_right (m.cap e f) (mul_nonneg (ha e) (ha f))
      nlinarith
    · simp [ite_eq_right hef, m.supported e f hef]
  have hs := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
    Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset E)) => hterm e f))
  have heq : (∑ e, ∑ f, if C e f then (z e * a e) * (z f * a f) else 0) =
      orderedQuadratic C (fun e => z e * a e) := by
    simp only [orderedQuadratic, neighborWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    split <;> simp
  simp only [← Finset.mul_sum] at hs
  rw [heq] at hs
  have hw := weighted_compatibility_bound C hsym htri (fun e => z e * a e)
    (fun e => mul_nonneg (hz e) (ha e))
  unfold pairQuadratic
  linarith

/-- Feasible pair capacities construct an actual normalized finite Poisson law.
This is the sufficiency direction of Theorem 4.3 for any finite triangle-free
compatibility graph, not a specialization to the four-cycle. -/
def lawOfPairMasses (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e)
    (htri : ∀ e f g, C e f → C f g → C g e → False)
    (z : E → ℝ) (hz : ∀ e, 0 ≤ z e) (m : FeasiblePairMasses C z) :
    FinitePoissonLaw (pairState C) z where
  weight := pairWeight z m.q
  nonneg := pairWeight_nonneg C z m
  normalized := pairWeight_normalized z m.q
  marginal := pairWeight_marginal C (fun e h => htri e e e h h h)
    z m.q m.symmetric m.supported
  poisson := by
    intro a ha
    rw [pairWeight_transform C (fun e h => htri e e e h h h)
      z a m.q m.symmetric m.supported]
    exact quadratic_envelope_le_exp _ _
      (Finset.sum_nonneg (fun e _ => mul_nonneg (hz e) (ha e)))
      (pairQuadratic_le C hsym htri z a hz ha m)

def twoTest (i j : E) (a b : ℝ) (e : E) : ℝ :=
  (if e = i then a else 0) + (if e = j then b else 0)

omit [Fintype E] in
theorem twoTest_nonneg (i j : E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ e, 0 ≤ twoTest i j a b e := by
  intro e
  unfold twoTest
  positivity

theorem twoTest_linear (z : E → ℝ) (i j : E) (a b : ℝ) :
    (∑ e, z e * twoTest i j a b e) = z i * a + z j * b := by
  simp [twoTest, mul_add, Finset.sum_add_distrib, mul_ite]

omit [Fintype E] in
theorem twoTest_product (s : Finset E) {i j : E} (hne : i ≠ j) (a b : ℝ) :
    (∏ e ∈ s, (1 + twoTest i j a b e)) =
      (if i ∈ s then 1 + a else 1) * (if j ∈ s then 1 + b else 1) := by
  have hterm : ∀ e, 1 + twoTest i j a b e =
      (if e = i then 1 + a else 1) * (if e = j then 1 + b else 1) := by
    intro e
    by_cases hei : e = i
    · subst e
      simp [twoTest, hne]
    · by_cases hej : e = j
      · subst e
        simp [twoTest, hei]
      · simp [twoTest, hei, hej]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  simp

def jointMass {Ω : Type*} [Fintype Ω] (states : Ω → Finset E)
    (weight : Ω → ℝ) (i j : E) : ℝ :=
  ∑ ω, if i ∈ states ω ∧ j ∈ states ω then weight ω else 0

theorem indicator_sum_mul {Ω : Type*} [Fintype Ω]
    (p : Ω → Prop) [DecidablePred p] (w : Ω → ℝ) (a : ℝ) :
    (∑ ω, if p ω then w ω * a else 0) =
      (∑ ω, if p ω then w ω else 0) * a := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  split <;> simp

theorem finiteLaw_twoTest {Ω : Type*} [Fintype Ω] (states : Ω → Finset E)
    (z : E → ℝ) (law : FinitePoissonLaw states z) {i j : E} (hne : i ≠ j)
    (a b : ℝ) :
    (∑ ω, law.weight ω * ∏ e ∈ states ω, (1 + twoTest i j a b e)) =
      1 + z i * a + z j * b + jointMass states law.weight i j * (a * b) := by
  have hterm : ∀ ω, law.weight ω * ∏ e ∈ states ω, (1 + twoTest i j a b e) =
      law.weight ω +
      (if i ∈ states ω then law.weight ω * a else 0) +
      (if j ∈ states ω then law.weight ω * b else 0) +
      (if i ∈ states ω ∧ j ∈ states ω then law.weight ω * (a * b) else 0) := by
    intro ω
    rw [twoTest_product (states ω) hne]
    by_cases hi : i ∈ states ω <;> by_cases hj : j ∈ states ω <;>
      simp [hi, hj] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [indicator_sum_mul, indicator_sum_mul, indicator_sum_mul,
    law.normalized, law.marginal, law.marginal]
  rfl

theorem finiteLaw_marginal_nonneg {Ω : Type*} [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) (law : FinitePoissonLaw states z) (i : E) :
    0 ≤ z i := by
  rw [← law.marginal i]
  apply Finset.sum_nonneg
  intro ω _
  split
  · exact law.nonneg ω
  · exact le_refl 0

theorem jointMass_le_marginal_left {Ω : Type*} [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) (law : FinitePoissonLaw states z) (i j : E) :
    jointMass states law.weight i j ≤ z i := by
  rw [← law.marginal i]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hi : i ∈ states ω <;> by_cases hj : j ∈ states ω <;>
    simp [hi, hj, law.nonneg ω]

omit [Fintype E] in
theorem jointMass_comm {Ω : Type*} [Fintype Ω]
    (states : Ω → Finset E) (w : Ω → ℝ) (i j : E) :
    jointMass states w i j = jointMass states w j i := by
  simp only [jointMass, and_comm]

/-- Every finite Poisson law obeys the pair cap. This does not require a
rank-two hypothesis and includes zero marginal coordinates. -/
theorem finiteLaw_jointMass_le {Ω : Type*} [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) (law : FinitePoissonLaw states z)
    {i j : E} (hne : i ≠ j) :
    jointMass states law.weight i j ≤ 2 * z i * z j := by
  apply pair_mass_le_of_product_bound
    (z i) (z j) (jointMass states law.weight i j)
    (finiteLaw_marginal_nonneg states z law i)
    (finiteLaw_marginal_nonneg states z law j)
    (jointMass_le_marginal_left states z law i j)
    (by rw [jointMass_comm]; exact jointMass_le_marginal_left states z law j i)
  intro a b ha hb
  have h := law.poisson (twoTest i j a b) (twoTest_nonneg i j a b ha hb)
  rw [finiteLaw_twoTest states z law hne, twoTest_linear] at h
  convert h using 1; ring

def extractedPairs (C : E → E → Prop) [DecidableRel C]
    (w : Option (E ⊕ (E × E)) → ℝ) (e f : E) : ℝ :=
  if C e f then w (some (.inr (e, f))) + w (some (.inr (f, e))) else 0

omit [Fintype E] [DecidableEq E] in
theorem extractedPairs_symmetric (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e) (w : Option (E ⊕ (E × E)) → ℝ)
    (e f : E) : extractedPairs C w e f = extractedPairs C w f e := by
  by_cases hef : C e f
  · simp [extractedPairs, hef, hsym e f hef, add_comm]
  · have hfe : ¬ C f e := fun h => hef (hsym f e h)
    simp [extractedPairs, hef, hfe]

omit [Fintype E] in
theorem extracted_marginal_term (C : E → E → Prop) [DecidableRel C]
    (hirr : ∀ e, ¬ C e e) (w : Option (E ⊕ (E × E)) → ℝ)
    (e f i : E) :
    (if i ∈ pairState C (some (.inr (e, f))) then w (some (.inr (e, f))) else 0) =
      (if e = i then (if C e f then w (some (.inr (e, f))) else 0) else 0) +
      (if f = i then (if C e f then w (some (.inr (e, f))) else 0) else 0) := by
  by_cases hef : C e f
  · have hne : e ≠ f := by
      intro h
      subst f
      exact hirr e hef
    by_cases hei : e = i
    · subst e
      simp [pairState, hef, Ne.symm hne]
    · by_cases hfi : f = i
      · subst f
        simp [pairState, hef, hei]
      · simp [pairState, hef, hei, hfi, Ne.symm hei, Ne.symm hfi]
  · simp [pairState, hef]

theorem extractedPairs_marginal (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e) (hirr : ∀ e, ¬ C e e)
    (w : Option (E ⊕ (E × E)) → ℝ) (i : E) :
    (∑ ω, if i ∈ pairState C ω then w ω else 0) =
      w (some (.inl i)) + rowMass (extractedPairs C w) i := by
  have hpair : (∑ e, ∑ f, if i ∈ pairState C (some (.inr (e, f)))
      then w (some (.inr (e, f))) else 0) = rowMass (extractedPairs C w) i := by
    simp_rw [extracted_marginal_term C hirr w, Finset.sum_add_distrib]
    have hleft : (∑ e, ∑ f, if e = i then
        (if C e f then w (some (.inr (e, f))) else 0) else 0) =
        ∑ f, if C i f then w (some (.inr (i, f))) else 0 := by
      rw [Finset.sum_comm]
      simp
    rw [hleft]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hif : C i f
    · simp [extractedPairs, hif, hsym i f hif]
    · have hfi : ¬ C f i := fun h => hif (hsym f i h)
      simp [extractedPairs, hif, hfi]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (if i ∈ (∅ : Finset E) then _ else 0) +
      ((∑ e, if i ∈ ({e} : Finset E) then w (some (.inl e)) else 0) +
      ∑ e, ∑ f, if i ∈ pairState C (some (.inr (e, f)))
      then w (some (.inr (e, f))) else 0) = _
  rw [hpair]
  simp

def validPairMass (C : E → E → Prop) [DecidableRel C]
    (w : Option (E ⊕ (E × E)) → ℝ) : ℝ :=
  ∑ e, ∑ f, if C e f then w (some (.inr (e, f))) else 0

omit [DecidableEq E] in
theorem extractedPairs_total (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e) (w : Option (E ⊕ (E × E)) → ℝ) :
    totalOrderedMass (extractedPairs C w) = 2 * validPairMass C w := by
  have hswap : (∑ e, ∑ f, if C e f then w (some (.inr (f, e))) else 0) =
      validPairMass C w := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    by_cases hef : C e f
    · simp [hef, hsym e f hef]
    · have hfe : ¬ C f e := fun h => hef (hsym f e h)
      simp [hef, hfe]
  have hterm : ∀ e f, extractedPairs C w e f =
      (if C e f then w (some (.inr (e, f))) else 0) +
      (if C e f then w (some (.inr (f, e))) else 0) := by
    intro e f
    unfold extractedPairs
    split <;> simp
  simp only [totalOrderedMass, hterm, Finset.sum_add_distrib]
  rw [hswap]
  unfold validPairMass
  ring

theorem extractedPairs_le_joint (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e) (hirr : ∀ e, ¬ C e e)
    (z : E → ℝ) (law : FinitePoissonLaw (pairState C) z) {e f : E} (hef : C e f) :
    extractedPairs C law.weight e f ≤ jointMass (pairState C) law.weight e f := by
  classical
  have hne : e ≠ f := by
    intro h
    subst f
    exact hirr e hef
  let p : Option (E ⊕ (E × E)) := some (.inr (e, f))
  let p' : Option (E ⊕ (E × E)) := some (.inr (f, e))
  have hpp : p ≠ p' := by
    intro h
    have heq : e = f := by
      simpa [p, p'] using (congrArg
        (fun ω : Option (E ⊕ (E × E)) =>
          match ω with | some (.inr (x, _)) => x | _ => e) h)
    exact hne heq
  have hnonneg : ∀ ω, 0 ≤ (if e ∈ pairState C ω ∧ f ∈ pairState C ω
      then law.weight ω else 0) := by
    intro ω
    split
    · exact law.nonneg ω
    · exact le_refl 0
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({p, p'} : Finset (Option (E ⊕ (E × E)))) ⊆ Finset.univ from
      fun _ _ => Finset.mem_univ _)
    (fun ω _ _ => hnonneg ω)
  simpa [jointMass, p, p', hpp, pairState, hef, hsym e f hef,
    extractedPairs, hne, Ne.symm hne] using hsum

/-- Actual masses of a finite Poisson law satisfy every row and total
constraint of the pair-capacity linear feasibility problem. -/
def pairMassesOfLaw (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e)
    (htri : ∀ e f g, C e f → C f g → C g e → False)
    (z : E → ℝ) (law : FinitePoissonLaw (pairState C) z) :
    FeasiblePairMasses C z where
  q := extractedPairs C law.weight
  symmetric := extractedPairs_symmetric C hsym law.weight
  supported := by intro e f h; simp [extractedPairs, h]
  nonneg := by
    intro e f
    unfold extractedPairs
    split
    · exact add_nonneg (law.nonneg _) (law.nonneg _)
    · exact le_refl 0
  cap := by
    intro e f
    by_cases hef : C e f
    · have hirr : ∀ e, ¬ C e e := fun e h => htri e e e h h h
      have hne : e ≠ f := by
        intro h
        subst f
        exact hirr e hef
      exact (extractedPairs_le_joint C hsym hirr z law hef).trans
        (finiteLaw_jointMass_le (pairState C) z law hne)
    · simp only [extractedPairs, ite_eq_right hef]
      exact mul_nonneg (mul_nonneg (by norm_num)
        (finiteLaw_marginal_nonneg (pairState C) z law e))
        (finiteLaw_marginal_nonneg (pairState C) z law f)
  incidence := by
    intro e
    have h := law.marginal e
    rw [extractedPairs_marginal C hsym (fun e h => htri e e e h h h)] at h
    linarith [law.nonneg (some (.inl e))]
  total := by
    have htotal : (∑ e, z e) =
        (∑ e, law.weight (some (.inl e))) +
        totalOrderedMass (extractedPairs C law.weight) := by
      have hm : ∀ e, z e = law.weight (some (.inl e)) +
          rowMass (extractedPairs C law.weight) e := by
        intro e
        rw [← law.marginal e, extractedPairs_marginal C hsym
          (fun e h => htri e e e h h h)]
      simp_rw [hm, Finset.sum_add_distrib]
      rfl
    have hvalid : validPairMass C law.weight ≤
        ∑ e, ∑ f, law.weight (some (.inr (e, f))) := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro f _
      split
      · exact le_refl _
      · exact law.nonneg _
    have hn := law.normalized
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type] at hn
    rw [htotal, extractedPairs_total C hsym law.weight]
    linarith [law.nonneg none]

/-- The exact pair-capacity criterion for an arbitrary finite triangle-free
compatibility relation. All degenerate cases, including an empty edge type,
are covered by the same construction. -/
theorem poisson_iff_pair_capacities (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e)
    (htri : ∀ e f g, C e f → C f g → C g e → False)
    (z : E → ℝ) (hz : ∀ e, 0 ≤ z e) :
    Nonempty (FinitePoissonLaw (pairState C) z) ↔ Nonempty (FeasiblePairMasses C z) := by
  constructor
  · rintro ⟨law⟩
    exact ⟨pairMassesOfLaw C hsym htri z law⟩
  · rintro ⟨m⟩
    exact ⟨lawOfPairMasses C hsym htri z hz m⟩

end

end UnifiedPSD.GeneralPairCapacity
