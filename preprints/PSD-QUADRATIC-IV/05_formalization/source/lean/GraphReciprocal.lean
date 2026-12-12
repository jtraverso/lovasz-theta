import GraphGramCut
import ReciprocalProposals
import GraphPairCapacity
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open scoped BigOperators

namespace UnifiedPSD.GraphReciprocal

open GraphAllocation GraphGramCut ReciprocalProposals GraphPairCapacity
open PoissonRankTwo GeneralPairCapacity BlockComposition

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem supported_entry_abs_le_one (G : SimpleGraph V) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (u v : V) : |R u v| ≤ 1 := by
  obtain ⟨U, rfl⟩ := exists_gram_realization R hR.1
  have hnorm (w : V) : ‖U w‖ = 1 := by
    have hdiag := hR.2.1 w
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hdiag
    nlinarith [norm_nonneg (U w)]
  simpa [Matrix.gram_apply, hnorm] using norm_inner_le_norm (𝕜 := ℝ) (U u) (U v)

/-- Triangle-free support gives the actual squared row budget by Bessel. -/
theorem supported_neighbor_sq_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (u : V) :
    (∑ v : G.neighborSet u, |R v u| ^ 2) ≤ 1 := by
  obtain ⟨U, rfl⟩ := exists_gram_realization R hR.1
  have hnorm (w : V) : ‖U w‖ = 1 := by
    have hdiag := hR.2.1 w
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hdiag
    nlinarith [norm_nonneg (U w)]
  have hind := G.isIndepSet_neighborSet_of_triangleFree hG u
  have hon : Orthonormal ℝ (fun v : G.neighborSet u => U v) := by
    refine ⟨fun v => hnorm v, ?_⟩
    intro v w hne
    have hne' : (v : V) ≠ (w : V) := fun h => hne (Subtype.ext h)
    exact hR.2.2 v w hne' (hind v.property w.property hne')
  simpa only [Matrix.gram_apply, Real.norm_eq_abs, hnorm, one_pow] using
    hon.sum_inner_products_le (s := Finset.univ) (U u)

/-- The vertex proposal budget is derived from the supported matrix for all
real exponents r at least four, rather than supplied as an assumption. -/
theorem supported_neighbor_proposal_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (r : ℝ) (hr : 4 ≤ r) (u : V) :
    (∑ v : G.neighborSet u, |R v u| ^ (r / 2)) ≤ 1 := by
  apply le_trans (Finset.sum_le_sum ?_) (supported_neighbor_sq_budget G hG R hR u)
  intro v _
  have hx := supported_entry_abs_le_one G R hR v u
  have he : (2 : ℝ) ≤ r / 2 := by linarith
  by_cases hz : R v u = 0
  · simp only [hz, abs_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [Real.zero_rpow (by linarith : r / 2 ≠ 0)]
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) hx he

def edgeLeft (G : SimpleGraph V) (e : G.edgeSet) : V := e.val.out.1

def edgeRight (G : SimpleGraph V) (e : G.edgeSet) : V := e.val.out.2

omit [Fintype V] [DecidableEq V] in
theorem edge_rep (G : SimpleGraph V) (e : G.edgeSet) :
    s(edgeLeft G e, edgeRight G e) = e.val := e.val.out_eq

omit [Fintype V] [DecidableEq V] in
theorem edge_endpoints_distinct (G : SimpleGraph V) (e : G.edgeSet) :
    edgeLeft G e ≠ edgeRight G e := by
  have he : G.Adj (edgeLeft G e) (edgeRight G e) := by
    apply G.mem_edgeSet.mp
    rw [edge_rep]
    exact e.property
  exact he.ne

omit [Fintype V] in
theorem edge_toFinset (G : SimpleGraph V) (e : G.edgeSet) :
    e.val.toFinset = {edgeLeft G e, edgeRight G e} := by
  have h := congrArg Sym2.toFinset (edge_rep G e)
  simpa only [Sym2.toFinset_mk_eq] using h.symm

omit [Fintype V] [DecidableEq V] in
theorem supported_symmetric (G : SimpleGraph V) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (u v : V) : R u v = R v u := by
  have h := congrArg (fun A : Matrix V V ℝ => A v u) hR.1.isHermitian.eq
  simpa using h

omit [Fintype V] in
theorem edge_value_at_incident (G : SimpleGraph V) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (u : V) (e : G.edgeSet) (hu : u ∈ e.val) :
    |R (edgeLeft G e) (edgeRight G e)| = |R (Sym2.Mem.other' hu) u| := by
  have he : s(edgeLeft G e, edgeRight G e) = s(u, Sym2.Mem.other' hu) :=
    (edge_rep G e).trans (Sym2.other_spec' hu).symm
  rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr, supported_symmetric G R hR]
  · rw [hl, hr]

def incidentEdgeEquiv (G : SimpleGraph V) (u : V) :
    {e : G.edgeSet // u ∈ e.val} ≃ G.incidenceSet u where
  toFun e := ⟨e.val.val, e.val.property, e.property⟩
  invFun e := ⟨⟨e.val, e.property.1⟩, e.property.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem sum_incident_edge_value (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Matrix V V ℝ) (hR : SupportedCorrelation G R) (p : ℝ) (u : V) :
    (∑ e : G.edgeSet, edgeProposal (edgeLeft G) (edgeRight G)
      (fun e => |R (edgeLeft G e) (edgeRight G e)| ^ p) u e) =
      ∑ v : G.neighborSet u, |R v u| ^ p := by
  classical
  have hinc (e : G.edgeSet) :
      (u = edgeLeft G e ∨ u = edgeRight G e) ↔ u ∈ e.val := by
    rw [← edge_rep G e]
    exact Sym2.mem_iff.symm
  simp only [edgeProposal, hinc]
  let inc := {e : G.edgeSet // u ∈ e.val}
  have hsum : (∑ e : G.edgeSet, if u ∈ e.val then
      |R (edgeLeft G e) (edgeRight G e)| ^ p else 0) =
      ∑ e : inc, |R (edgeLeft G e.val) (edgeRight G e.val)| ^ p := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun e => by simp) _
  rw [hsum]
  let eqv : inc ≃ G.neighborSet u :=
    (incidentEdgeEquiv G u).trans (G.incidenceSetEquivNeighborSet u)
  apply Fintype.sum_equiv eqv
  intro e
  change |R (edgeLeft G e.val) (edgeRight G e.val)| ^ p =
    |R (Sym2.Mem.other' e.property) u| ^ p
  rw [edge_value_at_incident G R hR]

def graphProposalState (G : SimpleGraph V) [DecidableRel G.Adj]
    (choice : V → Option G.edgeSet) : MatchingState G := by
  refine ⟨proposalState (edgeLeft G) (edgeRight G) choice, ?_⟩
  intro e he f hf hne
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  rw [edge_toFinset G e] at hv
  rw [edge_toFinset G f] at hv'
  exact hne (proposalState_matching (edgeLeft G) (edgeRight G) choice e f he hf v hv hv')

/-- The r ≥ 4 conclusion of Proposition 5.1 on every finite triangle-free
graph and every supported correlation matrix, with no supplied budgets or
local probability laws. The output lives on all graph matchings. -/
theorem triangleFree_full_retention (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) (r : ℝ) (hr : 4 ≤ r) :
    PoissonAdmissible G (fun e => |R (edgeLeft G e) (edgeRight G e)| ^ r) := by
  let p : G.edgeSet → ℝ := fun e => |R (edgeLeft G e) (edgeRight G e)| ^ (r / 2)
  have hp : ∀ e, 0 ≤ p e := fun e => Real.rpow_nonneg (abs_nonneg _) _
  have hb : ∀ v, ∑ e, edgeProposal (edgeLeft G) (edgeRight G) p v e ≤ 1 := by
    intro v
    rw [sum_incident_edge_value G R hR]
    exact supported_neighbor_proposal_budget G hG R hR r hr v
  have law := reciprocalLaw (edgeLeft G) (edgeRight G) (edge_endpoints_distinct G) p hp hb
  have hp2 : (fun e => (p e) ^ 2) =
      (fun e => |R (edgeLeft G e) (edgeRight G e)| ^ r) := by
    funext e
    dsimp [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  rw [hp2] at law
  exact ⟨pushforwardLaw _ (fun s : MatchingState G => s.val)
    (graphProposalState G) (fun _ => rfl) _ law⟩

end

end UnifiedPSD.GraphReciprocal
