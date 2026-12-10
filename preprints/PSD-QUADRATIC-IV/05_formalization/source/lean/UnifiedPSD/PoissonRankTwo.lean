import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite Poisson laws on the four-cycle

This file constructs an actual normalized finite probability law, with exact
marginals and the product-Poisson inequality for every nonnegative test vector.
The seven outcomes are precisely the matchings of the four-cycle. No graph
rounding theorem or weighted Mantel inequality is assumed.
-/

open scoped BigOperators

namespace UnifiedPSD.PoissonRankTwo

noncomputable section

/-- A finite probability law, stated directly in terms of its masses. -/
structure FinitePoissonLaw {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  normalized : ∑ ω, weight ω = 1
  marginal : ∀ e, (∑ ω, if e ∈ states ω then weight ω else 0) = z e
  poisson : ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
    (∑ ω, weight ω * ∏ e ∈ states ω, (1 + a e)) ≤
      Real.exp (∑ e, z e * a e)

/-- The empty matching, four singletons, and the two opposite pairs. -/
def c4State (ω : Fin 7) : Finset (Fin 4) :=
  match ω.val with
  | 0 => ∅
  | 1 => {0}
  | 2 => {1}
  | 3 => {2}
  | 4 => {3}
  | 5 => {0, 2}
  | _ => {1, 3}

/-- Compatibility of two distinct edges of a four-cycle. -/
def C4Compatible (e f : Fin 4) : Prop :=
  (e = 0 ∧ f = 2) ∨ (e = 2 ∧ f = 0) ∨
  (e = 1 ∧ f = 3) ∨ (e = 3 ∧ f = 1)

instance (e f : Fin 4) : Decidable (C4Compatible e f) :=
  by unfold C4Compatible; infer_instance

def C4IsMatching (s : Finset (Fin 4)) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → C4Compatible e f

instance (s : Finset (Fin 4)) : Decidable (C4IsMatching s) := by
  unfold C4IsMatching
  infer_instance

theorem c4State_is_matching : ∀ ω : Fin 7, C4IsMatching (c4State ω) := by
  decide

theorem c4State_complete : ∀ s : Finset (Fin 4), C4IsMatching s →
    ∃ ω : Fin 7, c4State ω = s := by
  decide

theorem c4State_card_le_two : ∀ ω : Fin 7, (c4State ω).card ≤ 2 := by
  decide

/-- Pair masses determine all remaining masses from the marginals. -/
def c4Weight (z : Fin 4 → ℝ) (q02 q13 : ℝ) (ω : Fin 7) : ℝ :=
  match ω.val with
  | 0 => 1 - (z 0 + z 1 + z 2 + z 3) + q02 + q13
  | 1 => z 0 - q02
  | 2 => z 1 - q13
  | 3 => z 2 - q02
  | 4 => z 3 - q13
  | 5 => q02
  | _ => q13

theorem c4Weight_normalized (z : Fin 4 → ℝ) (q02 q13 : ℝ) :
    ∑ ω, c4Weight z q02 q13 ω = 1 := by
  simp [Fin.sum_univ_succ, c4Weight]
  ring

theorem c4Weight_marginal (z : Fin 4 → ℝ) (q02 q13 : ℝ) (e : Fin 4) :
    (∑ ω, if e ∈ c4State ω then c4Weight z q02 q13 ω else 0) = z e := by
  fin_cases e <;> norm_num [Fin.sum_univ_succ, c4State, c4Weight]

theorem c4Weight_transform (z a : Fin 4 → ℝ) (q02 q13 : ℝ) :
    (∑ ω, c4Weight z q02 q13 ω * ∏ e ∈ c4State ω, (1 + a e)) =
      1 + (∑ e, z e * a e) + q02 * a 0 * a 2 + q13 * a 1 * a 3 := by
  norm_num [Fin.sum_univ_succ, c4State, c4Weight]
  ring

theorem quadratic_envelope_le_exp (s q : ℝ) (hs : 0 ≤ s) (hq : q ≤ s ^ 2 / 2) :
    1 + s + q ≤ Real.exp s := by
  linarith [Real.quadratic_le_exp_of_nonneg hs]

/-- A quadratic envelope for the two compatible pairs; all hypotheses are
discharged by the explicit probability-law construction below. -/
theorem c4_quadratic_bound (z a : Fin 4 → ℝ) (q02 q13 : ℝ)
    (hz : ∀ e, 0 ≤ z e) (ha : ∀ e, 0 ≤ a e)
    (hc02 : q02 ≤ 2 * z 0 * z 2) (hc13 : q13 ≤ 2 * z 1 * z 3) :
    q02 * a 0 * a 2 + q13 * a 1 * a 3 ≤ (∑ e, z e * a e) ^ 2 / 2 := by
  have h02 := mul_le_mul_of_nonneg_right hc02 (mul_nonneg (ha 0) (ha 2))
  have h13 := mul_le_mul_of_nonneg_right hc13 (mul_nonneg (ha 1) (ha 3))
  have hcross : 0 ≤ (z 0 * a 0 + z 2 * a 2) * (z 1 * a 1 + z 3 * a 3) :=
    mul_nonneg (add_nonneg (mul_nonneg (hz 0) (ha 0)) (mul_nonneg (hz 2) (ha 2)))
      (add_nonneg (mul_nonneg (hz 1) (ha 1)) (mul_nonneg (hz 3) (ha 3)))
  have hs02 := sq_nonneg (z 0 * a 0 - z 2 * a 2)
  have hs13 := sq_nonneg (z 1 * a 1 - z 3 * a 3)
  simp only [Fin.sum_univ_succ] at ⊢
  norm_num at ⊢
  nlinarith

/-- Explicit seven-outcome law from feasible pair masses. In particular the
statement includes normalization, exact marginals, and all positive tests. -/
def c4LawOfPairMasses (z : Fin 4 → ℝ) (q02 q13 : ℝ)
    (h02 : 0 ≤ q02) (h13 : 0 ≤ q13)
    (h020 : q02 ≤ z 0) (h022 : q02 ≤ z 2)
    (h131 : q13 ≤ z 1) (h133 : q13 ≤ z 3)
    (htotal : z 0 + z 1 + z 2 + z 3 - 1 ≤ q02 + q13)
    (hc02 : q02 ≤ 2 * z 0 * z 2) (hc13 : q13 ≤ 2 * z 1 * z 3) :
    FinitePoissonLaw c4State z where
  weight := c4Weight z q02 q13
  nonneg := by
    intro ω
    fin_cases ω <;> simp only [c4Weight] <;> linarith
  normalized := c4Weight_normalized z q02 q13
  marginal := c4Weight_marginal z q02 q13
  poisson := by
    intro a ha
    have hz : ∀ e, 0 ≤ z e := by
      intro e
      fin_cases e
      · exact h02.trans h020
      · exact h13.trans h131
      · exact h02.trans h022
      · exact h13.trans h133
    have hs : 0 ≤ ∑ e, z e * a e :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (hz e) (ha e))
    rw [c4Weight_transform]
    have hq := c4_quadratic_bound z a q02 q13 hz ha hc02 hc13
    have he := quadratic_envelope_le_exp (∑ e, z e * a e)
      (q02 * a 0 * a 2 + q13 * a 1 * a 3) hs hq
    linarith

/-- The maximal permitted mass of one two-edge outcome. -/
def pairCapacity (x y : ℝ) : ℝ := min (min x y) (2 * x * y)

theorem pairCapacity_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ pairCapacity x y := by
  exact le_min (le_min hx hy) (mul_nonneg (mul_nonneg (by norm_num) hx) hy)

theorem pairCapacity_le_left (x y : ℝ) : pairCapacity x y ≤ x :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem pairCapacity_le_right (x y : ℝ) : pairCapacity x y ≤ y :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem pairCapacity_le_quadratic (x y : ℝ) : pairCapacity x y ≤ 2 * x * y :=
  min_le_right _ _

/-- The closed-form C4 capacity condition constructs a complete finite
Poisson law. There are no unproved analytic or graph-theoretic premises. -/
theorem c4_poisson_of_capacity (z : Fin 4 → ℝ) (hz : ∀ e, 0 ≤ z e)
    (hcapacity : z 0 + z 1 + z 2 + z 3 - 1 ≤
      pairCapacity (z 0) (z 2) + pairCapacity (z 1) (z 3)) :
    Nonempty (FinitePoissonLaw c4State z) := by
  exact ⟨c4LawOfPairMasses z (pairCapacity (z 0) (z 2)) (pairCapacity (z 1) (z 3))
    (pairCapacity_nonneg (hz 0) (hz 2)) (pairCapacity_nonneg (hz 1) (hz 3))
    (pairCapacity_le_left _ _) (pairCapacity_le_right _ _)
    (pairCapacity_le_left _ _) (pairCapacity_le_right _ _)
    hcapacity (pairCapacity_le_quadratic _ _) (pairCapacity_le_quadratic _ _)⟩

/-- An elementary substitute for comparing second derivatives at zero.
The cubic remainder bound for `exp` supplies an explicit small positive test. -/
theorem quadratic_coefficient_le_two (c : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → 1 + 2 * t + c * t ^ 2 ≤ Real.exp (2 * t)) :
    c ≤ 2 := by
  by_contra hn
  have hc : 2 < c := lt_of_not_ge hn
  let t : ℝ := min (1 / 2) ((c - 2) / 4)
  have ht : 0 < t := by
    exact lt_min (by norm_num) (div_pos (sub_pos.mpr hc) (by norm_num))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_gap : t ≤ (c - 2) / 4 := min_le_right _ _
  have he := Real.exp_bound' (x := 2 * t) (by positivity)
    (by linarith : 2 * t ≤ 1) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hh := h t ht.le
  have hm : 0 ≤ (c - 2 - 4 * t) * t ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg t)
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  nlinarith

/-- The joint mass cap forced by all positive two-coordinate tests. -/
theorem pair_mass_le_of_product_bound (x y q : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hqx : q ≤ x) (hqy : q ≤ y)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      1 + x * a + y * b + q * a * b ≤ Real.exp (x * a + y * b)) :
    q ≤ 2 * x * y := by
  by_cases hx0 : x = 0
  · subst x
    simpa using hqx
  by_cases hy0 : y = 0
  · subst y
    simpa using hqy
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hc : q / (x * y) ≤ 2 := quadratic_coefficient_le_two _ (by
    intro t ht
    have hh := h (t / x) (t / y) (div_nonneg ht hx) (div_nonneg ht hy)
    have hxmul : x * (t / x) = t := by field_simp
    have hymul : y * (t / y) = t := by field_simp
    have hquad : q * (t / x) * (t / y) = (q / (x * y)) * t ^ 2 := by
      field_simp
    rw [hxmul, hymul, hquad, show t + t = 2 * t by ring] at hh
    convert hh using 1; ring)
  have hmul := (div_le_iff₀ (mul_pos hxpos hypos)).mp hc
  nlinarith

/-- On these seven outcomes, normalized masses and marginals determine the
empty and singleton masses once the two pair masses have been specified. -/
theorem c4_weight_eq (z : Fin 4 → ℝ) (law : FinitePoissonLaw c4State z) :
    law.weight = c4Weight z (law.weight 5) (law.weight 6) := by
  have hn := law.normalized
  have h0 := law.marginal 0
  have h1 := law.marginal 1
  have h2 := law.marginal 2
  have h3 := law.marginal 3
  norm_num [Fin.sum_univ_succ, c4State] at hn h0 h1 h2 h3
  funext ω
  fin_cases ω
  · change law.weight 0 = 1 - (z 0 + z 1 + z 2 + z 3) + law.weight 5 + law.weight 6
    linarith
  · change law.weight 1 = z 0 - law.weight 5
    linarith
  · change law.weight 2 = z 1 - law.weight 6
    linarith
  · change law.weight 3 = z 2 - law.weight 5
    linarith
  · change law.weight 4 = z 3 - law.weight 6
    linarith
  · rfl
  · rfl

/-- Necessity of the closed C4 capacity condition. This uses only the law's
stated probability and all-test properties, with no derivative assumption. -/
theorem c4_capacity_of_poisson (z : Fin 4 → ℝ)
    (law : FinitePoissonLaw c4State z) :
    z 0 + z 1 + z 2 + z 3 - 1 ≤
      pairCapacity (z 0) (z 2) + pairCapacity (z 1) (z 3) := by
  have hw := c4_weight_eq z law
  have he := law.nonneg 0
  have hs0 := law.nonneg 1
  have hs1 := law.nonneg 2
  have hs2 := law.nonneg 3
  have hs3 := law.nonneg 4
  rw [hw] at he hs0 hs1 hs2 hs3
  norm_num [c4Weight] at he hs0 hs1 hs2 hs3
  have hq02 : 0 ≤ law.weight 5 := law.nonneg 5
  have hq13 : 0 ≤ law.weight 6 := law.nonneg 6
  have hz0 : 0 ≤ z 0 := by linarith
  have hz1 : 0 ≤ z 1 := by linarith
  have hz2 : 0 ≤ z 2 := by linarith
  have hz3 : 0 ≤ z 3 := by linarith
  have hc02 : law.weight 5 ≤ 2 * z 0 * z 2 := by
    apply pair_mass_le_of_product_bound _ _ _ hz0 hz2 (by linarith) (by linarith)
    intro a b ha hb
    let test : Fin 4 → ℝ := fun e => if e = 0 then a else if e = 2 then b else 0
    have ht : ∀ e, 0 ≤ test e := by
      intro e
      fin_cases e <;> simp [test, ha, hb]
    have hp := law.poisson test ht
    rw [hw, c4Weight_transform] at hp
    norm_num [Fin.sum_univ_succ, test] at hp
    convert hp using 1; ring
  have hc13 : law.weight 6 ≤ 2 * z 1 * z 3 := by
    apply pair_mass_le_of_product_bound _ _ _ hz1 hz3 (by linarith) (by linarith)
    intro a b ha hb
    let test : Fin 4 → ℝ := fun e => if e = 1 then a else if e = 3 then b else 0
    have ht : ∀ e, 0 ≤ test e := by
      intro e
      fin_cases e <;> simp [test, ha, hb]
    have hp := law.poisson test ht
    rw [hw, c4Weight_transform] at hp
    norm_num [Fin.sum_univ_succ, test] at hp
    convert hp using 1; ring
  have h02cap : law.weight 5 ≤ pairCapacity (z 0) (z 2) :=
    le_min (le_min (by linarith) (by linarith)) hc02
  have h13cap : law.weight 6 ≤ pairCapacity (z 1) (z 3) :=
    le_min (le_min (by linarith) (by linarith)) hc13
  linarith

/-- Exact C4 characterization: the finite capacity inequality is equivalent
to existence of a normalized law satisfying every positive product test. -/
theorem c4_poisson_iff_capacity (z : Fin 4 → ℝ) (hz : ∀ e, 0 ≤ z e) :
    Nonempty (FinitePoissonLaw c4State z) ↔
      z 0 + z 1 + z 2 + z 3 - 1 ≤
        pairCapacity (z 0) (z 2) + pairCapacity (z 1) (z 3) := by
  constructor
  · rintro ⟨law⟩
    exact c4_capacity_of_poisson z law
  · exact c4_poisson_of_capacity z hz

/-- Opposite-equal marginals with total opposite-pair mass at most `7/8`
always satisfy the exact C4 capacity criterion. -/
theorem opposite_capacity_of_sum_le_seven_eighths (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 7 / 8) :
    2 * (x + y) - 1 ≤ min x (2 * x * x) + min y (2 * y * y) := by
  by_cases hxsmall : x ≤ 1 / 2
  · have hxmin : 2 * x * x ≤ x := by nlinarith
    rw [min_eq_right hxmin]
    by_cases hysmall : y ≤ 1 / 2
    · have hymin : 2 * y * y ≤ y := by nlinarith
      rw [min_eq_right hymin]
      nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]
    · have hybig : 1 / 2 < y := lt_of_not_ge hysmall
      have hymin : y ≤ 2 * y * y := by nlinarith
      rw [min_eq_left hymin]
      nlinarith [sq_nonneg (x - 1 / 4)]
  · have hxbig : 1 / 2 < x := lt_of_not_ge hxsmall
    have hxmin : x ≤ 2 * x * x := by nlinarith
    have hysmall : y ≤ 1 / 2 := by linarith
    have hymin : 2 * y * y ≤ y := by nlinarith
    rw [min_eq_left hxmin, min_eq_right hymin]
    nlinarith [sq_nonneg (y - 1 / 4)]

def c4Alternating (u v : ℝ) : Fin 4 → ℝ :=
  fun e => if e = 0 ∨ e = 2 then u else v

/-- Uniform retention `7/8` constructs a complete Poisson law for every
opposite-equal fractional vector with `u+v≤1`. -/
theorem c4_retained_law (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1) :
    Nonempty (FinitePoissonLaw c4State (c4Alternating ((7 / 8) * u) ((7 / 8) * v))) := by
  let x : ℝ := (7 / 8) * u
  let y : ℝ := (7 / 8) * v
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hsum : x + y ≤ 7 / 8 := by dsimp [x, y]; nlinarith
  have hc := opposite_capacity_of_sum_le_seven_eighths x y hx hy hsum
  apply c4_poisson_of_capacity
  · intro e
    fin_cases e <;> simp [c4Alternating] <;> positivity
  · change x + y + x + y - 1 ≤ pairCapacity x x + pairCapacity y y
    simp only [pairCapacity, min_self]
    nlinarith [hc]

theorem sharp_retention_gap (t : ℝ) :
    1 - (5 / 7) * t - 2 * ((2 / 7) * t) + 2 * ((2 / 7) * t) ^ 2 =
      ((8 * t - 7) * (t - 7)) / 49 := by
  ring

/-- The same marginal vector `(5/7,2/7,5/7,2/7)` obstructs every uniform
retention strictly between `7/8` and `1`. -/
theorem c4_no_law_above_retention (t : ℝ) (ht : 7 / 8 < t) (ht1 : t ≤ 1) :
    ¬ Nonempty (FinitePoissonLaw c4State
      (c4Alternating ((5 / 7) * t) ((2 / 7) * t))) := by
  rintro ⟨law⟩
  have hc := c4_capacity_of_poisson _ law
  let x : ℝ := (5 / 7) * t
  let y : ℝ := (2 / 7) * t
  have hx : 1 / 2 < x := by dsimp [x]; linarith
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 / 2 := by dsimp [y]; linarith
  have hxmin : x ≤ 2 * x * x := by nlinarith
  have hymin : 2 * y * y ≤ y := by nlinarith
  change x + y + x + y - 1 ≤ pairCapacity x x + pairCapacity y y at hc
  simp only [pairCapacity, min_self, min_eq_left hxmin, min_eq_right hymin] at hc
  have hneg : (8 * t - 7) * (t - 7) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  dsimp [x, y] at hc
  nlinarith [sharp_retention_gap t]

end

end UnifiedPSD.PoissonRankTwo
