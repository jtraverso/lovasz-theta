import FiniteBlockStructuralTools
import BookGraphCoordinates
import GraphC4

/-! # A book and a square glued at an arbitrary book vertex

The shared vertex may be a hub or a leaf. The two indicated vertex sets
are proved to be exactly the canonical blocks for every number of leaves.
-/

namespace UnifiedPSD.MixedBookSquare
open FiniteBlockDecomposition BookGraphCoordinates

abbrev Vertex (m : ℕ) := BookVertex (Fin m) ⊕ Fin 3

def graph (m : ℕ) (shared : BookVertex (Fin m)) : SimpleGraph (Vertex m) where
  Adj x y := match x,y with
    | .inl u,.inl v => bookGraph.Adj u v
    | .inl u,.inr j => u=shared ∧ j≠1
    | .inr i,.inl v => v=shared ∧ i≠1
    | .inr i,.inr j => (i=1 ∧ j≠1) ∨ (j=1 ∧ i≠1)
  symm := ⟨by
    intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v => exact h.symm
      | inr j => exact h
    | inr i =>
      cases y with
      | inl v => exact h
      | inr j => exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl u => exact bookGraph.irrefl
    | inr i => simp⟩

instance (m : ℕ) (shared : BookVertex (Fin m)) : DecidableRel (graph m shared).Adj := by
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl v => cases u <;> cases v <;> dsimp [graph,bookGraph] <;> infer_instance
    | inr j => dsimp [graph]; infer_instance
  | inr i =>
    cases y <;> dsimp [graph] <;> infer_instance

def bookSet (m : ℕ) : Finset (Vertex m) := Finset.univ.image Sum.inl
def squareSet (m : ℕ) (shared : BookVertex (Fin m)) : Finset (Vertex m) :=
  insert (Sum.inl shared) (Finset.univ.image Sum.inr)

@[simp] theorem inl_mem_bookSet (m : ℕ) (v : BookVertex (Fin m)) : Sum.inl v ∈ bookSet m := by
  simp [bookSet]
@[simp] theorem inr_not_mem_bookSet (m : ℕ) (j : Fin 3) : Sum.inr j ∉ bookSet m := by
  simp [bookSet]
@[simp] theorem inl_mem_squareSet (m : ℕ) (shared v : BookVertex (Fin m)) :
    Sum.inl v ∈ squareSet m shared ↔ v=shared := by simp [squareSet]
@[simp] theorem inr_mem_squareSet (m : ℕ) (shared : BookVertex (Fin m)) (j : Fin 3) :
    Sum.inr j ∈ squareSet m shared := by simp [squareSet]

theorem bookOn (m : ℕ) (shared : BookVertex (Fin m)) :
    ChordalBookStructure.BookOn (graph m shared) (bookSet m)
      (Sum.inl firstHub) (Sum.inl secondHub) := by
  refine ⟨by simp,by simp,by simp [firstHub,secondHub],?_⟩
  intro u hu v hv
  cases u with
  | inr i => exact (inr_not_mem_bookSet m i hu).elim
  | inl u =>
    cases v with
    | inr j => exact (inr_not_mem_bookSet m j hv).elim
    | inl v =>
      cases u with
      | inl b =>
        cases v with
        | inl c => cases b <;> cases c <;> simp [graph,bookGraph,firstHub,secondHub]
        | inr j => cases b <;> simp [graph,bookGraph,firstHub,secondHub]
      | inr i =>
        cases v with
        | inl c => cases c <;> simp [graph,bookGraph,firstHub,secondHub]
        | inr j => simp [graph,bookGraph,firstHub,secondHub]

def cycleVertex (m : ℕ) (shared : BookVertex (Fin m)) : Fin 4 → Vertex m :=
  ![Sum.inl shared,Sum.inr 0,Sum.inr 1,Sum.inr 2]

theorem cycleVertex_injective (m : ℕ) (shared : BookVertex (Fin m)) :
    Function.Injective (cycleVertex m shared) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cycleVertex]

def cycleEmbedding (m : ℕ) (shared : BookVertex (Fin m)) :
    GraphC4.square ↪g graph m shared where
  toFun := cycleVertex m shared
  inj' := cycleVertex_injective m shared
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cycleVertex,graph,GraphC4.square]

theorem cycleVertex_image (m : ℕ) (shared : BookVertex (Fin m)) :
    Finset.univ.image (cycleVertex m shared) = squareSet m shared := by
  ext v
  cases v with
  | inl u =>
    simp only [Finset.mem_image,Finset.mem_univ,true_and,inl_mem_squareSet]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i <;> simp_all [cycleVertex]
    · rintro rfl
      exact ⟨0,rfl⟩
  | inr j =>
    simp only [inr_mem_squareSet,iff_true]
    apply Finset.mem_image.mpr
    fin_cases j
    · exact ⟨1,by simp,rfl⟩
    · exact ⟨2,by simp,rfl⟩
    · exact ⟨3,by simp,rfl⟩

theorem irreducible_image {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (f : G ↪g H) {T : Finset X}
    (hT : Irreducible G T) : Irreducible H (T.image f) := by
  classical
  rintro ⟨cut⟩
  let L := T.filter (fun u => f u ∈ cut.left)
  let R := T.filter (fun u => f u ∈ cut.right)
  apply hT
  refine ⟨{
    left := L
    right := R
    left_strict := ⟨Finset.filter_subset _ _,?_⟩
    right_strict := ⟨Finset.filter_subset _ _,?_⟩
    union_eq := ?_
    inter_small := ?_
    no_cross := ?_
  }⟩
  · intro hTL
    apply cut.left_strict.2
    rintro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (hTL hu)).2
  · intro hTR
    apply cut.right_strict.2
    rintro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (hTR hu)).2
  · ext u
    simp only [L,R,Finset.mem_union,Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hu
      exact (cut.mem_left_or_right (Finset.mem_image.mpr ⟨u,hu,rfl⟩)).elim
        (fun hl => Or.inl ⟨hu,hl⟩) (fun hr => Or.inr ⟨hu,hr⟩)
  · have hsub : (L ∩ R).image f ⊆ cut.left ∩ cut.right := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2⟩
    have hc := (Finset.card_le_card hsub).trans cut.inter_small
    rwa [Finset.card_image_of_injective _ f.injective] at hc
  · intro u hu hun v hv hvn ha
    have huT := (Finset.mem_filter.mp hu).1
    have hvT := (Finset.mem_filter.mp hv).1
    exact cut.no_cross (f u) (Finset.mem_filter.mp hu).2
      (fun hur => hun (Finset.mem_filter.mpr ⟨huT,hur⟩))
      (f v) (Finset.mem_filter.mp hv).2
      (fun hvl => hvn (Finset.mem_filter.mpr ⟨hvT,hvl⟩)) (f.map_rel_iff.mpr ha)

theorem square_opposite_ne (c : Fin 4) : c+2 ≠ c := by
  fin_cases c <;> decide

theorem square_opposite_adj (c v : Fin 4) (hvc : v ≠ c) (hvo : v ≠ c+2) :
    GraphC4.square.Adj (c+2) v := by
  fin_cases c <;> fin_cases v <;> simp_all [GraphC4.square]

theorem square_irreducible :
    Irreducible GraphC4.square (Finset.univ : Finset (Fin 4)) := by
  apply irreducible_of_preconnected_erase
  · have hsq : GraphC4.square.Preconnected := by
      rw [GraphC4.square_eq_cycleGraph]
      exact SimpleGraph.cycleGraph_preconnected
    let f : GraphC4.square →g GraphC4.square.induce
        ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
      { toFun := fun v => ⟨v,by simp⟩
        map_rel' := fun h => h }
    intro u v
    exact (hsq u.val v.val).map f
  · intro c _ u v
    let S : Finset (Fin 4) := Finset.univ.erase c
    let center : {x : Fin 4 // x ∈ S} :=
      ⟨c+2,Finset.mem_erase.mpr ⟨square_opposite_ne c,Finset.mem_univ _⟩⟩
    have hreach (x : {x : Fin 4 // x ∈ S}) :
        (GraphC4.square.induce (S : Set (Fin 4))).Reachable center x := by
      by_cases hx : x.val=c+2
      · have he : x=center := Subtype.ext hx
        rw [he]
      · exact (show (GraphC4.square.induce (S : Set (Fin 4))).Adj center x from
          square_opposite_adj c x.val (Finset.mem_erase.mp x.property).1 hx).reachable
    exact (hreach u).symm.trans (hreach v)

theorem squareSet_irreducible (m : ℕ) (shared : BookVertex (Fin m)) :
    Irreducible (graph m shared) (squareSet m shared) := by
  rw [← cycleVertex_image]
  exact irreducible_image (cycleEmbedding m shared) square_irreducible

theorem bookSet_card (m : ℕ) : (bookSet m).card = 2+m := by
  rw [bookSet,Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ]
  simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]

theorem squareSet_card (m : ℕ) (shared : BookVertex (Fin m)) :
    (squareSet m shared).card = 4 := by
  rw [← cycleVertex_image,Finset.card_image_of_injective _ (cycleVertex_injective m shared)]
  simp

theorem sets_inter (m : ℕ) (shared : BookVertex (Fin m)) :
    bookSet m ∩ squareSet m shared = {Sum.inl shared} := by
  ext v
  cases v <;> simp

def separation (m : ℕ) (shared : BookVertex (Fin m)) :
    Separation (graph m shared) Finset.univ where
  left := bookSet m
  right := squareSet m shared
  left_strict := ⟨Finset.subset_univ _,by
    intro h
    exact inr_not_mem_bookSet m 0 (h (Finset.mem_univ _))⟩
  right_strict := ⟨Finset.subset_univ _,by
    intro h
    have ha := (inl_mem_squareSet m shared firstHub).mp
      (h (Finset.mem_univ (Sum.inl firstHub)))
    have hb := (inl_mem_squareSet m shared secondHub).mp
      (h (Finset.mem_univ (Sum.inl secondHub)))
    have he := ha.trans hb.symm
    simp only [firstHub,secondHub,Sum.inl.injEq,Bool.false_eq_true] at he⟩
  union_eq := by
    ext v
    cases v <;> simp
  inter_small := by rw [sets_inter]; simp
  no_cross := by
    intro u hu hun v hv hvn ha
    cases u <;> cases v <;> simp_all [graph]

theorem blocks_eq (m : ℕ) (shared : BookVertex (Fin m)) :
    blocks (graph m shared) Finset.univ = {bookSet m,squareSet m shared} := by
  classical
  let tree : Decomposition (graph m shared) Finset.univ :=
    .node (separation m shared) (.leaf (bookOn m shared).irreducible)
      (.leaf (squareSet_irreducible m shared))
  have ht := tree.filtered_leaves_eq_blocks
  change (({bookSet m,squareSet m shared} : Finset (Finset (Vertex m))).filter
      (fun B => 2 ≤ B.card)) =
    blocks (graph m shared) Finset.univ at ht
  have hf : (({bookSet m,squareSet m shared} : Finset (Finset (Vertex m))).filter
      (fun B => 2 ≤ B.card)) =
      {bookSet m,squareSet m shared} := by
    apply Finset.filter_eq_self.mpr
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · rw [bookSet_card]; omega
    · have he := Finset.mem_singleton.mp hB
      rw [he,squareSet_card]
      decide
  exact ht.symm.trans hf

end UnifiedPSD.MixedBookSquare
