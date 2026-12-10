import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite nonnegative composition and vertex budgets

This file proves the finite algebraic ingredients of vertex-budget block gluing.
It does not assume a global composition inequality.  The first result obtains
that inequality by dropping a compatibility restriction from a nonnegative
tensor sum and then factoring the unrestricted sum.

The application to graph matchings still needs its combinatorial identification
of the compatible tensor sum with the output generating polynomial.  Likewise,
PSD block splitting and normalization are not axioms or hypotheses hidden in a
global graph theorem here: the last results only certify their scalar budget
step.  All probability calculations use finite real-valued weights.
-/

open scoped BigOperators

namespace UnifiedPSD.BlockComposition

section FiniteTensor

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B]

/-- Nonnegative local terms, with an arbitrary global compatibility guard. -/
def restrictedTensor (w : B → S → ℝ) (compatible : (B → S) → Prop)
    [DecidablePred compatible] : ℝ :=
  ∑ x : B → S, if compatible x then ∏ b, w b (x b) else 0

/-- Removing a compatibility constraint from nonnegative terms enlarges the
sum.  The unrestricted tensor sum factors into local sums. -/
theorem restrictedTensor_le_product (w : B → S → ℝ)
    (compatible : (B → S) → Prop) [DecidablePred compatible]
    (hw : ∀ b s, 0 ≤ w b s) :
    restrictedTensor w compatible ≤ ∏ b, ∑ s, w b s := by
  classical
  calc
    restrictedTensor w compatible ≤ ∑ x : B → S, ∏ b, w b (x b) := by
      unfold restrictedTensor
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : compatible x
      · simp only [hx, ite_true, le_refl]
      · simp only [hx, ite_false]
        exact Finset.prod_nonneg (fun b _ => hw b (x b))
    _ = ∏ b, ∑ s, w b s := (Fintype.prod_sum w).symm

/-- Monotonicity in the set of allowed configurations. -/
theorem restrictedTensor_mono (w : B → S → ℝ)
    (p q : (B → S) → Prop) [DecidablePred p] [DecidablePred q]
    (hw : ∀ b s, 0 ≤ w b s) (hpq : ∀ x, p x → q x) :
    restrictedTensor w p ≤ restrictedTensor w q := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : p x
  · simp only [hp, hpq x hp, ite_true, le_refl]
  · simp only [hp, ite_false]
    by_cases hq : q x
    · simp only [hq, ite_true]
      exact Finset.prod_nonneg (fun b _ => hw b (x b))
    · simp only [hq, ite_false, le_refl]

/-- Local exponential estimates compose after a nonnegative compatibility
restriction.  This is the analytic step used by product-Poisson bounds. -/
theorem restrictedTensor_le_exp_sum (w : B → S → ℝ)
    (compatible : (B → S) → Prop) [DecidablePred compatible]
    (L : B → ℝ) (hw : ∀ b s, 0 ≤ w b s)
    (hlocal : ∀ b, (∑ s, w b s) ≤ Real.exp (L b)) :
    restrictedTensor w compatible ≤ Real.exp (∑ b, L b) := by
  calc
    restrictedTensor w compatible ≤ ∏ b, ∑ s, w b s :=
      restrictedTensor_le_product w compatible hw
    _ ≤ ∏ b, Real.exp (L b) :=
      Finset.prod_le_prod₀
        (fun b _ => Finset.sum_nonneg (fun s _ => hw b s))
        (fun b _ => hlocal b)
    _ = Real.exp (∑ b, L b) := (Real.exp_sum Finset.univ L).symm

/-- The product weight of independent finite local choices. -/
def independentWeight (p : B → S → ℝ) (x : B → S) : ℝ :=
  ∏ b, p b (x b)

omit [Fintype S] [DecidableEq B] in
theorem independentWeight_nonneg (p : B → S → ℝ)
    (hp : ∀ b s, 0 ≤ p b s) (x : B → S) :
    0 ≤ independentWeight p x :=
  Finset.prod_nonneg (fun b _ => hp b (x b))

/-- Normalization is proved by distributivity, not postulated. -/
theorem independentWeight_sum (p : B → S → ℝ)
    (hp : ∀ b, ∑ s, p b s = 1) :
    ∑ x : B → S, independentWeight p x = 1 := by
  unfold independentWeight
  rw [← Fintype.prod_sum]
  simp only [hp, Finset.prod_const_one]

/-- Exact factorization of finite expectations of product observables. -/
theorem independentWeight_product_expectation (p f : B → S → ℝ) :
    (∑ x : B → S, independentWeight p x * ∏ b, f b (x b)) =
      ∏ b, ∑ s, p b s * f b s := by
  unfold independentWeight
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun b s => p b s * f b s)).symm

/-- Exact one-coordinate expectation under a normalized product weight. -/
theorem independentWeight_coordinate_expectation (p : B → S → ℝ)
    (hp : ∀ b, ∑ s, p b s = 1) (b₀ : B) (f : S → ℝ) :
    (∑ x : B → S, independentWeight p x * f (x b₀)) =
      ∑ s, p b₀ s * f s := by
  have h := independentWeight_product_expectation p
    (fun b s => if b = b₀ then f s else 1)
  have hlocal (b : B) :
      (∑ s, p b s * (if b = b₀ then f s else 1)) =
        if b = b₀ then ∑ s, p b₀ s * f s else 1 := by
    by_cases hb : b = b₀
    · subst b
      simp
    · simp only [hb, ite_false, mul_one, hp]
  simpa only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, hlocal] using h

/-- Exact marginal at a given local state. -/
theorem independentWeight_coordinate_marginal [DecidableEq S]
    (p : B → S → ℝ) (hp : ∀ b, ∑ s, p b s = 1)
    (b₀ : B) (s₀ : S) :
    (∑ x : B → S, if x b₀ = s₀ then independentWeight p x else 0) =
      p b₀ s₀ := by
  have h := independentWeight_coordinate_expectation p hp b₀
    (fun s => if s = s₀ then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

/-- Distinct coordinates have the exact product expectation. -/
theorem independentWeight_two_coordinate_expectation (p : B → S → ℝ)
    (hp : ∀ b, ∑ s, p b s = 1) (b₀ b₁ : B) (hne : b₀ ≠ b₁)
    (f g : S → ℝ) :
    (∑ x : B → S, independentWeight p x * f (x b₀) * g (x b₁)) =
      (∑ s, p b₀ s * f s) * (∑ s, p b₁ s * g s) := by
  have h := independentWeight_product_expectation p
    (fun b s => (if b = b₀ then f s else 1) *
      (if b = b₁ then g s else 1))
  have hlocal (b : B) :
      (∑ s, p b s * ((if b = b₀ then f s else 1) *
        (if b = b₁ then g s else 1))) =
      (if b = b₀ then ∑ s, p b₀ s * f s else 1) *
        (if b = b₁ then ∑ s, p b₁ s * g s else 1) := by
    by_cases hb₀ : b = b₀
    · subst b
      simp [hne]
    · by_cases hb₁ : b = b₁
      · subst b
        simp [hb₀]
      · simp [hb₀, hb₁, hp]
  simpa only [hlocal, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true, mul_assoc] using h

end FiniteTensor

section DisjointOrigins

variable {B Ω : Type*} [Fintype B] [Fintype Ω]

/-- The mass of an event under finite real weights. -/
noncomputable def finiteMass (p : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if event x then p x else 0

/-- For disjoint origins, the union mass is exactly the sum of origin masses.
No positivity or probabilistic normalization is needed for this identity. -/
theorem finiteMass_disjoint_origins (p : Ω → ℝ) (event : B → Ω → Prop)
    (hunique : ∀ x b c, event b x → event c x → b = c) :
    finiteMass p (fun x => ∃ b, event b x) =
      ∑ b, finiteMass p (event b) := by
  classical
  unfold finiteMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hex : ∃ b, event b x
  · obtain ⟨b, hb⟩ := hex
    simp only [show (∃ b, event b x) from ⟨b, hb⟩, ite_true]
    symm
    calc
      (∑ c, if event c x then p x else 0) =
          (if event b x then p x else 0) := by
        apply Finset.sum_eq_single b
        · intro c _ hcb
          have hc : ¬ event c x := fun hc => hcb (hunique x c b hc hb)
          simp only [hc, ite_false]
        · intro hbnot
          exact (hbnot (Finset.mem_univ b)).elim
      _ = p x := by simp only [hb, ite_true]
  · simp only [hex, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hb : ¬ event b x := fun hb => hex ⟨b, hb⟩
    simp only [hb, ite_false]

end DisjointOrigins

section MatchingSupport

variable {V E B : Type*}

/-- An incidence-based matching predicate, independent of a graph encoding. -/
def matchingSupport (incident : V → E → Prop) (active : E → Prop) : Prop :=
  ∀ e f, active e → active f → ∀ v, incident v e → incident v f → e = f

/-- Retain a local edge only when every incident vertex chooses its block. -/
def retainedSupport (incident : V → E → Prop) (choice : V → Option B)
    (localActive : B → E → Prop) (e : E) : Prop :=
  ∃ b, localActive b e ∧ ∀ v, incident v e → choice v = some b

/-- Categorical vertex choices preserve matching support across all blocks.
Blocks may overlap in vertices and edges. -/
theorem retainedSupport_matching (incident : V → E → Prop)
    (choice : V → Option B) (localActive : B → E → Prop)
    (hlocal : ∀ b, matchingSupport incident (localActive b)) :
    matchingSupport incident (retainedSupport incident choice localActive) := by
  intro e f he hf v hve hvf
  obtain ⟨b, hbe, hb⟩ := he
  obtain ⟨c, hcf, hc⟩ := hf
  have hbc : b = c := Option.some.inj ((hb v hve).symm.trans (hc v hvf))
  subst c
  exact hlocal b e f hbe hcf v hve hvf

end MatchingSupport

section EdgeMarginals

variable {V B S : Type*} [Fintype V] [Fintype B] [Fintype S]
  [DecidableEq V] [DecidableEq B]

/-- One edge is retained from block `b` precisely when both endpoints choose
that block and the local state contains the edge. -/
def edgeOrigin (event : B → S → Prop) (u v : V) (b : B)
    (x : (V → Option B) × (B → S)) : Prop :=
  x.1 u = some b ∧ x.1 v = some b ∧ event b (x.2 b)

omit [Fintype V] [Fintype B] [Fintype S] [DecidableEq V] [DecidableEq B] in
theorem edgeOrigin_unique (event : B → S → Prop) (u v : V)
    (x : (V → Option B) × (B → S)) (b c : B)
    (hb : edgeOrigin event u v b x) (hc : edgeOrigin event u v c x) : b = c :=
  Option.some.inj (hb.1.symm.trans hc.1)

/-- Exact retained mass from a specified block. The two endpoints must be
distinct; this is the loop-free edge hypothesis. -/
theorem edgeOrigin_mass (p : V → Option B → ℝ) (q : B → S → ℝ)
    (hp : ∀ v, ∑ s, p v s = 1) (hq : ∀ b, ∑ s, q b s = 1)
    (event : B → S → Prop) (u v : V) (huv : u ≠ v) (b : B) :
    finiteMass
        (fun x : (V → Option B) × (B → S) =>
          independentWeight p x.1 * independentWeight q x.2)
        (edgeOrigin event u v b) =
      p u (some b) * p v (some b) * finiteMass (q b) (event b) := by
  classical
  let f : Option B → ℝ := fun s => if s = some b then 1 else 0
  let g : S → ℝ := fun s => if event b s then 1 else 0
  have hvertex := independentWeight_two_coordinate_expectation p hp u v huv f f
  have hstate := independentWeight_coordinate_expectation q hq b g
  calc
    finiteMass
        (fun x : (V → Option B) × (B → S) =>
          independentWeight p x.1 * independentWeight q x.2)
        (edgeOrigin event u v b) =
        (∑ c : V → Option B, independentWeight p c * f (c u) * f (c v)) *
          (∑ s : B → S, independentWeight q s * g (s b)) := by
      unfold finiteMass
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro s _
      by_cases hcu : c u = some b <;>
        by_cases hcv : c v = some b <;>
        by_cases hs : event b (s b) <;>
        simp [edgeOrigin, f, g, hcu, hcv, hs]
    _ = p u (some b) * p v (some b) * finiteMass (q b) (event b) := by
      rw [hvertex, hstate]
      simp [f, g, finiteMass, mul_ite]

/-- Exact output edge marginal, including edges shared by multiple blocks.
The unique choice of a block at an endpoint makes the origins disjoint. -/
theorem retainedEdge_marginal (p : V → Option B → ℝ) (q : B → S → ℝ)
    (hp : ∀ v, ∑ s, p v s = 1) (hq : ∀ b, ∑ s, q b s = 1)
    (event : B → S → Prop) (u v : V) (huv : u ≠ v) :
    finiteMass
        (fun x : (V → Option B) × (B → S) =>
          independentWeight p x.1 * independentWeight q x.2)
        (fun x => ∃ b, edgeOrigin event u v b x) =
      ∑ b, p u (some b) * p v (some b) * finiteMass (q b) (event b) := by
  rw [finiteMass_disjoint_origins _ _ (edgeOrigin_unique event u v)]
  apply Finset.sum_congr rfl
  intro b _
  exact edgeOrigin_mass p q hp hq event u v huv b

end EdgeMarginals

section VertexBudget

variable {B : Type*} [Fintype B]

/-- Add a `none` choice to complete a subprobability vertex budget. -/
def categoricalWeight (α : B → ℝ) : Option B → ℝ
  | none => 1 - ∑ b, α b
  | some b => α b

theorem categoricalWeight_nonneg (α : B → ℝ)
    (hα : ∀ b, 0 ≤ α b) (hbudget : ∑ b, α b ≤ 1) :
    ∀ s, 0 ≤ categoricalWeight α s := by
  intro s
  cases s with
  | none => exact sub_nonneg.mpr hbudget
  | some b => exact hα b

/-- The completed categorical weights have total mass exactly one. -/
theorem categoricalWeight_sum (α : B → ℝ) :
    ∑ s, categoricalWeight α s = 1 := by
  rw [Fintype.sum_option]
  simp only [categoricalWeight]
  exact sub_add_cancel 1 (∑ b, α b)

/-- Each nonnegative diagonal mass is at most the total vertex budget. -/
theorem budget_coordinate_le_one (d : B → ℝ)
    (hd : ∀ b, 0 ≤ d b) (hbudget : ∑ b, d b ≤ 1) (b : B) :
    d b ≤ 1 := by
  exact (Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ b)).trans hbudget

/-- Real powers with exponent at least one preserve a categorical budget.
In PSD block normalization the exponent is `r / 2` and `r ≥ 2`. -/
theorem rpow_budget (d : B → ℝ) (p : ℝ)
    (hd : ∀ b, 0 ≤ d b) (hbudget : ∑ b, d b ≤ 1) (hp : 1 ≤ p) :
    (∀ b, 0 ≤ (d b) ^ p) ∧ (∑ b, (d b) ^ p) ≤ 1 := by
  constructor
  · intro b
    exact Real.rpow_nonneg (hd b) p
  · calc
      (∑ b, (d b) ^ p) ≤ ∑ b, d b := by
        apply Finset.sum_le_sum
        intro b _
        exact Real.rpow_le_self_of_le_one (hd b)
          (budget_coordinate_le_one d hd hbudget b) hp
      _ ≤ 1 := hbudget

/-- The edge scaling factors split into the two vertex choices, including
zero diagonal masses. -/
theorem rpow_edge_factorization (du dv q p : ℝ)
    (hu : 0 ≤ du) (hv : 0 ≤ dv) :
    (du * dv) ^ p * q = (du ^ p) * (dv ^ p) * q := by
  rw [Real.mul_rpow hu hv]

end VertexBudget

end UnifiedPSD.BlockComposition
