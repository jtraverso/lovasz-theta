import AllocationPrinciple
import GraphPairCapacity

/-!
# Categorical composition on the canonical matching space of a graph

The incidence predicate used by categorical allocation is identified with
pairwise disjoint endpoint sets of the actual unordered graph edges. The
output law is then transported to all matchings of the graph.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphPoissonAllocation

open GraphPairCapacity PoissonRankTwo GeneralPairCapacity
open BlockComposition MatchingGenerating AllocationPrinciple

noncomputable section

variable {V B : Type*} [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def edgeLeft (e : G.edgeSet) : V := e.val.out.1

def edgeRight (e : G.edgeSet) : V := e.val.out.2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edge_rep (e : G.edgeSet) : s(edgeLeft G e, edgeRight G e) = e.val :=
  e.val.out_eq

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edge_adj (e : G.edgeSet) : G.Adj (edgeLeft G e) (edgeRight G e) := by
  apply G.mem_edgeSet.mp
  rw [edge_rep]
  exact e.property

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edge_ne (e : G.edgeSet) : edgeLeft G e ≠ edgeRight G e :=
  (edge_adj G e).ne

omit [Fintype V] [DecidableRel G.Adj] in
theorem edge_toFinset (e : G.edgeSet) :
    e.val.toFinset = {edgeLeft G e, edgeRight G e} := by
  have h := congrArg Sym2.toFinset (edge_rep G e)
  simpa only [Sym2.toFinset_mk_eq] using h.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem matching_iff_incidence (s : Finset G.edgeSet) :
    IsMatching G s ↔ matchingSupport
      (fun v e => v ∈ ({edgeLeft G e, edgeRight G e} : Finset V))
      (fun e => e ∈ s) := by
  constructor
  · intro hs e f he hf v hve hvf
    by_contra hef
    have hd := hs he hf hef
    exact (Finset.disjoint_left.mp hd)
      (by simpa only [edge_toFinset] using hve)
      (by simpa only [edge_toFinset] using hvf)
  · intro hs e he f hf hef
    apply Finset.disjoint_left.mpr
    intro v hve hvf
    exact hef (hs e f he hf v
      (by simpa only [edge_toFinset] using hve)
      (by simpa only [edge_toFinset] using hvf))

/-- The graph-level categorical composition theorem: local Poisson laws on
actual matchings and vertex budgets give one law on all graph matchings. -/
theorem poissonAdmissible_allocate (α : V → B → ℝ)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (z : B → G.edgeSet → ℝ) (hz : ∀ b, PoissonAdmissible G (z b)) :
    PoissonAdmissible G (fun e =>
      ∑ b, α (edgeLeft G e) b * α (edgeRight G e) b * z b e) := by
  let states : B → MatchingState G → Finset G.edgeSet := fun _ s => s.val
  let laws : ∀ b, FinitePoissonLaw (states b) (z b) := fun b => Classical.choice (hz b)
  have hm : ∀ b s, matchingSupport
      (fun v e => v ∈ ({edgeLeft G e, edgeRight G e} : Finset V))
      (fun e => e ∈ states b s) := by
    intro b s
    exact (matching_iff_incidence G s.val).mp s.property
  let out : ((V → Option B) × (B → MatchingState G)) → Finset G.edgeSet :=
    fun ω => gluedState states (fun e => {edgeLeft G e, edgeRight G e}) ω.1 ω.2
  have hout : ∀ ω, IsMatching G (out ω) := by
    intro ω
    apply (matching_iff_incidence G (out ω)).mpr
    exact gluedState_matching states (fun e => {edgeLeft G e, edgeRight G e}) hm ω.1 ω.2
  let target : ((V → Option B) × (B → MatchingState G)) → MatchingState G :=
    fun ω => ⟨out ω, hout ω⟩
  let law := allocatedPoissonLaw α hα hbudget states
    (edgeLeft G) (edgeRight G) (edge_ne G) hm z laws
  exact ⟨pushforwardLaw out (fun s : MatchingState G => s.val)
    target (fun _ => rfl) _ law⟩

end

end UnifiedPSD.GraphPoissonAllocation
