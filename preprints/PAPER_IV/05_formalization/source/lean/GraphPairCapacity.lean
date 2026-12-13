import PairCapacityTransport
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The pair-capacity criterion on the actual edge set of a finite simple graph

Edges are the canonical unordered pairs in `G.edgeSet`. Matchings are finite
sets of these edges whose endpoint sets are pairwise disjoint. The matching
number is the maximum of their cardinalities. The finite law is indexed by
all such matchings, so no graph-to-state adapter remains as a premise.

The LP uses a symmetric ordered array, zero off disjoint pairs. Its total
is divided by two; this is the ordered-index form of equation (4.2).
-/

open scoped BigOperators

namespace UnifiedPSD.GraphPairCapacity

open PoissonRankTwo GeneralPairCapacity

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def EdgeCompatible (e f : G.edgeSet) : Prop :=
  Disjoint e.val.toFinset f.val.toFinset

instance : DecidableRel (EdgeCompatible G) := fun e f => inferInstanceAs
  (Decidable (Disjoint e.val.toFinset f.val.toFinset))

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgeCompatible_symm {e f : G.edgeSet} (h : EdgeCompatible G e f) :
    EdgeCompatible G f e := h.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgeCompatible_irrefl (e : G.edgeSet) : ¬ EdgeCompatible G e e := by
  intro h
  have hx := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e.val)
  exact (Finset.disjoint_left.mp h) hx hx

def IsMatching (s : Finset G.edgeSet) : Prop :=
  (s : Set G.edgeSet).Pairwise (EdgeCompatible G)

instance : DecidablePred (IsMatching G) := fun _ => Classical.propDecidable _

def MatchingState := {s : Finset G.edgeSet // IsMatching G s}

instance : Fintype (MatchingState G) := inferInstanceAs
  (Fintype {s : Finset G.edgeSet // IsMatching G s})

instance : DecidableEq (MatchingState G) := inferInstanceAs
  (DecidableEq {s : Finset G.edgeSet // IsMatching G s})

/-- The maximum cardinality of an actual matching of the graph. -/
def matchingNumber : ℕ :=
  ((Finset.univ : Finset (Finset G.edgeSet)).filter (IsMatching G)).sup Finset.card

theorem matchingNumber_le_iff (n : ℕ) : matchingNumber G ≤ n ↔
    ∀ s : Finset G.edgeSet, IsMatching G s → s.card ≤ n := by
  constructor
  · intro h s hs
    exact (Finset.le_sup (by simp [hs] : s ∈
      (Finset.univ : Finset (Finset G.edgeSet)).filter (IsMatching G))).trans h
  · intro h
    apply Finset.sup_le
    intro s hs
    exact h s (Finset.mem_filter.mp hs).2

theorem no_compatible_triangle (hnu : matchingNumber G ≤ 2) :
    ∀ e f g : G.edgeSet, EdgeCompatible G e f → EdgeCompatible G f g →
      EdgeCompatible G g e → False := by
  intro e f g hef hfg hge
  have hfe := edgeCompatible_symm G hef
  have hgf := edgeCompatible_symm G hfg
  have heg := edgeCompatible_symm G hge
  have hefne : e ≠ f := by
    intro h
    subst f
    exact edgeCompatible_irrefl G e hef
  have hegne : e ≠ g := by
    intro h
    subst g
    exact edgeCompatible_irrefl G e heg
  have hfgne : f ≠ g := by
    intro h
    subst g
    exact edgeCompatible_irrefl G f hfg
  have hm : IsMatching G {e, f, g} := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> aesop
  have hc := (matchingNumber_le_iff G 2).mp hnu {e, f, g} hm
  have hthree : ({e, f, g} : Finset G.edgeSet).card = 3 := by
    simp [hefne, hegne, hfgne]
  omega

/-- Poisson admissibility is defined on all actual matchings of `G`. -/
def PoissonAdmissible (z : G.edgeSet → ℝ) : Prop :=
  Nonempty (FinitePoissonLaw (fun s : MatchingState G => s.val) z)

/-- Lemma 4.2, using the actual graph edge set and matching number.
The double sum counts each unordered disjoint pair twice. -/
theorem graph_weighted_compatibility_bound (hnu : matchingNumber G ≤ 2)
    (b : G.edgeSet → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (∑ e, ∑ f, if EdgeCompatible G e f then b e * b f else 0) / 2 ≤
      (∑ e, b e) ^ 2 / 4 := by
  have h := weighted_compatibility_bound (EdgeCompatible G)
    (fun _ _ h => edgeCompatible_symm G h) (no_compatible_triangle G hnu) b hb
  have heq : (∑ e, ∑ f, if EdgeCompatible G e f then b e * b f else 0) =
      orderedQuadratic (EdgeCompatible G) b := by
    simp only [orderedQuadratic, neighborWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    split <;> simp
  rw [heq]
  linarith

/-- Theorem 4.3 on a finite simple graph: the finite linear capacity constraints
are equivalent to the existence of a probability law on all its matchings,
with exact marginals and every nonnegative Poisson product test. -/
theorem graph_poisson_iff_pair_capacities (hnu : matchingNumber G ≤ 2)
    (z : G.edgeSet → ℝ) (hz : ∀ e, 0 ≤ z e) :
    PoissonAdmissible G z ↔ Nonempty (FeasiblePairMasses (EdgeCompatible G) z) := by
  constructor
  · rintro ⟨law⟩
    exact ⟨pairMassesOfAnyLaw (EdgeCompatible G)
      (fun _ _ h => edgeCompatible_symm G h) (no_compatible_triangle G hnu)
      (fun s : MatchingState G => s.val)
      (fun s => (matchingNumber_le_iff G 2).mp hnu s.val s.property)
      (fun s => s.property) z law⟩
  · rintro ⟨m⟩
    let states := pairState (EdgeCompatible G)
    let f : Option (G.edgeSet ⊕ (G.edgeSet × G.edgeSet)) → MatchingState G :=
      fun ω => ⟨states ω, pairState_pairwise (EdgeCompatible G)
        (fun _ _ h => edgeCompatible_symm G h) ω⟩
    have hf : ∀ ω, (f ω).val = states ω := fun _ => rfl
    exact ⟨pushforwardLaw states (fun s : MatchingState G => s.val) f hf z
      (lawOfPairMasses (EdgeCompatible G) (fun _ _ h => edgeCompatible_symm G h)
        (no_compatible_triangle G hnu) z hz m)⟩

end

end UnifiedPSD.GraphPairCapacity
