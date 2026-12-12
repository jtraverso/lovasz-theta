import AllocationPrinciple
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reciprocal proposals with exact marginals

Each vertex independently selects one edge label, or no label. An edge is kept
exactly when both endpoints select its label. This file constructs the finite
law directly; it does not require local matching laws as input.
-/

open scoped BigOperators

namespace UnifiedPSD.ReciprocalProposals

open BlockComposition MatchingGenerating PoissonRankTwo

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

def proposalState (left right : E → V) (choice : V → Option E) : Finset E :=
  categoricalState (fun e => {left e, right e}) id choice

theorem proposalState_matching (left right : E → V) (choice : V → Option E) :
    matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ proposalState left right choice) := by
  exact categoricalState_matching _ id (fun _ _ _ h _ _ => h) choice

theorem proposal_marginal (α : V → E → ℝ) (left right : E → V)
    (hdistinct : ∀ e, left e ≠ right e) (e : E) :
    inclusionMass (independentWeight (fun v => categoricalWeight (α v)))
      (proposalState left right) {e} = α (left e) e * α (right e) e := by
  unfold proposalState
  simpa [categoricalWeight, hdistinct e] using
    categorical_marginal (fun v => categoricalWeight (α v))
      (fun v => categoricalWeight_sum (α v)) (fun e => {left e, right e}) id e

theorem proposal_inclusion_le (α : V → E → ℝ)
    (hα : ∀ v e, 0 ≤ α v e) (hbudget : ∀ v, ∑ e, α v e ≤ 1)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) (F : Finset E) :
    inclusionMass (independentWeight (fun v => categoricalWeight (α v)))
      (proposalState left right) F ≤
      ∏ e ∈ F, α (left e) e * α (right e) e := by
  unfold proposalState
  simpa [categoricalWeight, hdistinct] using
    categorical_inclusion_le (fun v => categoricalWeight (α v))
      (fun v => categoricalWeight_nonneg (α v) (hα v) (hbudget v))
      (fun v => categoricalWeight_sum (α v))
      (fun e => {left e, right e}) id (fun _ _ _ h _ _ => h) F

def proposalLaw (α : V → E → ℝ)
    (hα : ∀ v e, 0 ≤ α v e) (hbudget : ∀ v, ∑ e, α v e ≤ 1)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) :
    FinitePoissonLaw (proposalState left right)
      (fun e => α (left e) e * α (right e) e) where
  weight := independentWeight (fun v => categoricalWeight (α v))
  nonneg := independentWeight_nonneg _
    (fun v => categoricalWeight_nonneg (α v) (hα v) (hbudget v))
  normalized := independentWeight_sum _ (fun v => categoricalWeight_sum (α v))
  marginal := by
    intro e
    have h := proposal_marginal α left right hdistinct e
    simpa only [inclusionMass, finiteMass, Finset.singleton_subset_iff] using h
  poisson := by
    intro a ha
    calc
      _ ≤ ∏ e, (1 + (α (left e) e * α (right e) e) * a e) := by
        exact generating_le_product_of_inclusion _ _ _ a ha
          (proposal_inclusion_le α hα hbudget left right hdistinct)
      _ ≤ Real.exp (∑ e, (α (left e) e * α (right e) e) * a e) :=
        finite_product_le_exp _ a (fun e => mul_nonneg (hα _ _) (hα _ _)) ha

def edgeProposal (left right : E → V) (p : E → ℝ) (v : V) (e : E) : ℝ :=
  if v = left e ∨ v = right e then p e else 0

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem edgeProposal_nonneg (left right : E → V) (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e) (v : V) (e : E) :
    0 ≤ edgeProposal left right p v e := by
  unfold edgeProposal
  split
  · exact hp e
  · exact le_rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem edgeProposal_endpoints (left right : E → V) (p : E → ℝ) (e : E) :
    edgeProposal left right p (left e) e * edgeProposal left right p (right e) e =
      (p e) ^ 2 := by
  simp [edgeProposal, pow_two]

/-- Full retention of p² under the actual per-vertex proposal budgets. -/
def reciprocalLaw (left right : E → V) (hdistinct : ∀ e, left e ≠ right e)
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hbudget : ∀ v, ∑ e, edgeProposal left right p v e ≤ 1) :
    FinitePoissonLaw (proposalState left right) (fun e => (p e) ^ 2) := by
  have h := proposalLaw (edgeProposal left right p)
    (edgeProposal_nonneg left right p hp) hbudget left right hdistinct
  simpa only [edgeProposal_endpoints] using h

omit [Fintype V] [DecidableEq E] in
/-- Raising bounded coordinates decreases every proposal budget. -/
theorem powered_proposal_budget (left right : E → V) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hx1 : ∀ e, x e ≤ 1)
    (hbudget : ∀ v, ∑ e, edgeProposal left right x v e ≤ 1)
    (p : ℝ) (hp : 1 ≤ p) (v : V) :
    (∑ e, edgeProposal left right (fun e => (x e) ^ p) v e) ≤ 1 := by
  apply le_trans (Finset.sum_le_sum ?_) (hbudget v)
  intro e _
  unfold edgeProposal
  split
  · exact Real.rpow_le_self_of_le_one (hx e) (hx1 e) hp
  · exact le_rfl

end

end UnifiedPSD.ReciprocalProposals
