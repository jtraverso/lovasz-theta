import UnifiedPSD.PoissonRankTwo
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Actual Poisson laws for squared Gram coordinates on books

The leaves of a supported Gram representation of a book are orthonormal.
Bessel's inequality bounds the two hub-to-leaf sums by one each; the central
edge contributes at most one. Retaining one third of every squared coordinate
therefore admits an explicit law supported on the empty matching and single
edges. No external rounding or PSD splitting theorem is assumed here.
-/

open scoped BigOperators

namespace UnifiedPSD.BookPoisson

open PoissonRankTwo

noncomputable section

section OneEdgeLaw

variable {E : Type*} [Fintype E] [DecidableEq E]

def singleState : Option E → Finset E
  | none => ∅
  | some e => {e}

def singleWeight (z : E → ℝ) : Option E → ℝ
  | none => 1 - ∑ e, z e
  | some e => z e

omit [Fintype E] [DecidableEq E] in
theorem singleState_card_le_one (ω : Option E) : (singleState ω).card ≤ 1 := by
  cases ω <;> simp [singleState]

omit [DecidableEq E] in
theorem singleWeight_normalized (z : E → ℝ) : ∑ ω, singleWeight z ω = 1 := by
  simp [Fintype.sum_option, singleWeight]

theorem singleWeight_marginal (z : E → ℝ) (e : E) :
    (∑ ω, if e ∈ singleState ω then singleWeight z ω else 0) = z e := by
  classical
  simp [Fintype.sum_option, singleState, singleWeight]

omit [DecidableEq E] in
theorem singleWeight_transform (z a : E → ℝ) :
    (∑ ω, singleWeight z ω * ∏ e ∈ singleState ω, (1 + a e)) =
      1 + ∑ e, z e * a e := by
  simp [Fintype.sum_option, singleState, singleWeight, mul_add, Finset.sum_add_distrib]
  ring

/-- Every subprobability vector has a Poisson law supported on matchings of
size at most one. All masses, marginal identities, and tests are proved. -/
def lawOfTotalMass (z : E → ℝ) (hz : ∀ e, 0 ≤ z e) (hs : ∑ e, z e ≤ 1) :
    FinitePoissonLaw singleState z where
  weight := singleWeight z
  nonneg := by
    intro ω
    cases ω with
    | none => simp only [singleWeight]; linarith
    | some e => exact hz e
  normalized := singleWeight_normalized z
  marginal := singleWeight_marginal z
  poisson := by
    intro a _
    rw [singleWeight_transform]
    simpa [add_comm] using Real.add_one_le_exp (∑ e, z e * a e)

end OneEdgeLaw

section BookGram

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `none` is the central edge; `some (inl i)` and `some (inr i)`
are the two edges incident to leaf `i`. -/
abbrev BookEdge (ι : Type*) := Option (Sum ι ι)

def bookSquares (u v : H) (leaves : ι → H) : BookEdge ι → ℝ
  | none => (inner ℝ u v) ^ 2
  | some (.inl i) => (inner ℝ (leaves i) u) ^ 2
  | some (.inr i) => (inner ℝ (leaves i) v) ^ 2

omit [Fintype ι] [DecidableEq ι] in
theorem bookSquares_nonneg (u v : H) (leaves : ι → H) (e : BookEdge ι) :
    0 ≤ bookSquares u v leaves e := by
  cases e with
  | none => exact sq_nonneg _
  | some e => cases e <;> exact sq_nonneg _

omit [DecidableEq ι] in
theorem hub_square_sum_le_one (u : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hleaves : Orthonormal ℝ leaves) :
    ∑ i, (inner ℝ (leaves i) u) ^ 2 ≤ 1 := by
  have hb := hleaves.sum_inner_products_le (s := Finset.univ) u
  simpa [Real.norm_eq_abs, sq_abs, hu] using hb

theorem unit_inner_sq_le_one (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (inner ℝ u v) ^ 2 ≤ 1 := by
  have habs : |inner ℝ u v| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm u v
  have hh := abs_le.mp habs
  nlinarith [sq_nonneg (inner ℝ u v)]

omit [DecidableEq ι] in
theorem bookSquares_sum (u v : H) (leaves : ι → H) :
    (∑ e, bookSquares u v leaves e) =
      (inner ℝ u v) ^ 2 + (∑ i, (inner ℝ (leaves i) u) ^ 2) +
        ∑ i, (inner ℝ (leaves i) v) ^ 2 := by
  simp [Fintype.sum_option, Fintype.sum_sum_type, bookSquares, add_assoc]

omit [DecidableEq ι] in
/-- A Gram-level bound for every supported correlation matrix on a book,
not a bound assumed from an optimization oracle. -/
theorem bookSquares_total_le_three (u v : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hleaves : Orthonormal ℝ leaves) :
    ∑ e, bookSquares u v leaves e ≤ 3 := by
  rw [bookSquares_sum]
  linarith [unit_inner_sq_le_one u v hu hv,
    hub_square_sum_le_one u leaves hu hleaves,
    hub_square_sum_le_one v leaves hv hleaves]

/-- The complete finite Poisson law for one-third of a book's squared Gram
coordinates. Its outcomes have cardinality at most one and hence are matchings. -/
theorem book_one_third_poisson (u v : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hleaves : Orthonormal ℝ leaves) :
    Nonempty (FinitePoissonLaw singleState
      (fun e : BookEdge ι => bookSquares u v leaves e / 3)) := by
  refine ⟨lawOfTotalMass _ (fun e => div_nonneg (bookSquares_nonneg u v leaves e)
    (by norm_num)) ?_⟩
  rw [← Finset.sum_div]
  have h := bookSquares_total_le_three u v leaves hu hv hleaves
  linarith

def bookPowers (r : ℝ) (u v : H) (leaves : ι → H) : BookEdge ι → ℝ
  | none => |inner ℝ u v| ^ r
  | some (.inl i) => |inner ℝ (leaves i) u| ^ r
  | some (.inr i) => |inner ℝ (leaves i) v| ^ r

theorem unit_inner_rpow_le_sq (r : ℝ) (hr : 2 ≤ r)
    (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |inner ℝ u v| ^ r ≤ (inner ℝ u v) ^ 2 := by
  have habs : |inner ℝ u v| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm u v
  have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (inner ℝ u v))
    habs (show (0 : ℝ) ≤ 2 by norm_num) hr
  simpa [Real.rpow_two, sq_abs] using hh

omit [Fintype ι] [DecidableEq ι] in
theorem bookPowers_nonneg (r : ℝ) (u v : H) (leaves : ι → H) (e : BookEdge ι) :
    0 ≤ bookPowers r u v leaves e := by
  cases e with
  | none => exact Real.rpow_nonneg (abs_nonneg _) _
  | some e => cases e <;> exact Real.rpow_nonneg (abs_nonneg _) _

omit [Fintype ι] [DecidableEq ι] in
theorem bookPowers_le_squares (r : ℝ) (hr : 2 ≤ r)
    (u v : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hleaves : Orthonormal ℝ leaves)
    (e : BookEdge ι) : bookPowers r u v leaves e ≤ bookSquares u v leaves e := by
  cases e with
  | none => exact unit_inner_rpow_le_sq r hr u v hu hv
  | some e =>
    cases e with
    | inl i => exact unit_inner_rpow_le_sq r hr (leaves i) u (hleaves.norm_eq_one i) hu
    | inr i => exact unit_inner_rpow_le_sq r hr (leaves i) v (hleaves.norm_eq_one i) hv

/-- The same complete law construction works for every real exponent at least
two, including zero correlations; no real-power monotonicity is assumed. -/
theorem book_power_one_third_poisson (r : ℝ) (hr : 2 ≤ r)
    (u v : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hleaves : Orthonormal ℝ leaves) :
    Nonempty (FinitePoissonLaw singleState
      (fun e : BookEdge ι => bookPowers r u v leaves e / 3)) := by
  refine ⟨lawOfTotalMass _ (fun e => div_nonneg (bookPowers_nonneg r u v leaves e)
    (by norm_num)) ?_⟩
  rw [← Finset.sum_div]
  have hcompare : (∑ e, bookPowers r u v leaves e) ≤ ∑ e, bookSquares u v leaves e :=
    Finset.sum_le_sum (fun e _ => bookPowers_le_squares r hr u v leaves hu hv hleaves e)
  have h := bookSquares_total_le_three u v leaves hu hv hleaves
  linarith

end BookGram

end

end UnifiedPSD.BookPoisson
