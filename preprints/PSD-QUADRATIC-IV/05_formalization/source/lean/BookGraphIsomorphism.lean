import BookStructure
import BookRationalOracle
import GraphRationalityEmbedding

/-! # A combinatorial book is isomorphic to the actual PSD book domain -/

namespace UnifiedPSD.BookGraphIsomorphism

open ChordalBookStructure BookGraphCoordinates GraphRationality
open BookRationalOracle GraphRationalityEmbedding

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Leaves (S : Finset V) (a b : V) := {v // v ∈ S ∧ v ≠ a ∧ v ≠ b}

instance (S : Finset V) (a b : V) : Fintype (Leaves S a b) := inferInstanceAs (Fintype {v // v ∈ S ∧ v ≠ a ∧ v ≠ b})

def vertexMap {S : Finset V} {a b : V} (h : BookOn G S a b) :
    BookVertex (Leaves S a b) → {v // v ∈ (S : Set V)}
  | .inl false => ⟨a,h.first_mem⟩
  | .inl true => ⟨b,h.second_mem⟩
  | .inr u => ⟨u.val,u.property.1⟩

omit [Fintype V] [DecidableEq V] in
theorem vertexMap_injective {S : Finset V} {a b : V} (h : BookOn G S a b) :
    Function.Injective (vertexMap h) := by
  intro u v he
  have hh := congrArg Subtype.val he
  rcases u with u | u <;> rcases v with v | v
  · cases u <;> cases v <;> simp_all [vertexMap,h.hubs_ne,h.hubs_ne.symm]
  · cases u
    · exact (v.property.2.1 hh.symm).elim
    · exact (v.property.2.2 hh.symm).elim
  · cases v
    · exact (u.property.2.1 hh).elim
    · exact (u.property.2.2 hh).elim
  · exact congrArg Sum.inr (Subtype.ext hh)

omit [Fintype V] in
theorem vertexMap_surjective {S : Finset V} {a b : V} (h : BookOn G S a b) :
    Function.Surjective (vertexMap h) := by
  intro u
  by_cases ha : u.val = a
  · exact ⟨.inl false,Subtype.ext ha.symm⟩
  · by_cases hb : u.val = b
    · exact ⟨.inl true,Subtype.ext hb.symm⟩
    · exact ⟨.inr ⟨u.val,u.property,ha,hb⟩,rfl⟩

def bookIso {S : Finset V} {a b : V} (h : BookOn G S a b) :
    (bookGraph : SimpleGraph (BookVertex (Leaves S a b))) ≃g G.induce (S : Set V) where
  toEquiv := Equiv.ofBijective (vertexMap h) ⟨vertexMap_injective h,vertexMap_surjective h⟩
  map_rel_iff' := by
    intro u v
    change G.Adj (vertexMap h u).val (vertexMap h v).val ↔ bookGraph.Adj u v
    rw [h.adj_iff _ (vertexMap h u).property _ (vertexMap h v).property]
    rcases u with u | u <;> rcases v with v | v
    · cases u <;> cases v <;> simp [vertexMap,bookGraph,h.hubs_ne,h.hubs_ne.symm]
    · cases u <;> simp [vertexMap,bookGraph,v.property.2.1,v.property.2.2,
        Ne.symm v.property.2.1,Ne.symm v.property.2.2]
    · cases v <;> simp [vertexMap,bookGraph,u.property.2.1,u.property.2.2]
    · simp [vertexMap,bookGraph,u.property.2.1,u.property.2.2,v.property.2.1,v.property.2.2]

/-- The rational oracle applies to any induced graph satisfying the
ordinary central-edge definition of a book. -/
theorem universallyRational_bookOn [DecidableRel G.Adj]
    {S : Finset V} {a b : V} (h : BookOn G S a b) :
    UniversallyRational (G.induce (S : Set V)) := by
  classical
  exact universallyRational_iso (bookIso h).symm (universallyRational_book (ι := Leaves S a b))

end

end UnifiedPSD.BookGraphIsomorphism
