import BookPaddedOptimizer

/-! # Explicit rational input coefficients for padded book optimization

These identities replace finite edge-extension sums by ordinary matrix
lookups and vertex-membership tests, preserving signed weights exactly.
-/

open scoped BigOperators
namespace UnifiedPSD.BookPaddedWeights

open BookPaddedOptimizer BookGraphCoordinates BookPoisson BookEdges
open GraphRationalityRestriction ChordalBookStructure

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def edgeWeight (w : G.edgeSet → ℚ) (u v : Fin n) : ℚ :=
  if h : G.Adj u v then w ⟨s(u,v),G.mem_edgeSet.mpr h⟩ else 0

theorem vertex_first (a b u : Fin n) : vertex a b u = Sum.inl false ↔ u = a := by
  by_cases h : u = a
  · simp [vertex,h]
  · by_cases hb : u = b <;> simp [vertex,h,hb]

theorem vertex_second {a b : Fin n} (hab : a ≠ b) (u : Fin n) :
    vertex a b u = Sum.inl true ↔ u = b := by
  by_cases h : u = a
  · subst u
    simp [vertex,hab]
  · simp [vertex,h]

theorem vertex_leaf (a b u i : Fin n) :
    vertex a b u = Sum.inr i ↔ u = i ∧ i ≠ a ∧ i ≠ b := by
  by_cases ha : u = a <;> by_cases hb : u = b <;> simp_all [vertex]
  intro hui
  simpa only [← hui] using And.intro ha hb

theorem extendRational_apply {E F : Type*} [Fintype E] [DecidableEq F]
    (f : E ↪ F) (w : E → ℚ) (i : E) : extendRational f w (f i) = w i := by
  classical
  simp [extendRational,f.injective.eq_iff]

variable {B S : Finset (Fin n)} {a b : Fin n}
variable (hbook : BookOn G B a b) (hSB : S ⊆ B) (w : G.edgeSet → ℚ)

omit [DecidableRel G.Adj] in
theorem preimage_endpoints (x y : BookVertex (Fin n)) (hxy : bookGraph.Adj x y)
    (e : (G.induce (S : Set (Fin n))).edgeSet)
    (he : (selectedEmbedding G hbook S hSB).mapEdgeSet e = ⟨s(x,y),hxy⟩) :
    ∃ u v : Fin n,u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧
      ((vertex a b u = x ∧ vertex a b v = y) ∨
        (vertex a b u = y ∧ vertex a b v = x)) := by
  rcases e with ⟨e,heG⟩
  induction e using Sym2.inductionOn
  rename_i u v
  refine ⟨u.val,v.val,u.property,v.property,heG,?_⟩
  have hh := congrArg Subtype.val he
  change s(vertex a b u.val,vertex a b v.val) = s(x,y) at hh
  exact Sym2.eq_iff.mp hh

theorem pushed_zero_of_absent (x y : BookVertex (Fin n)) (hxy : bookGraph.Adj x y)
    (hx : ∀ u ∈ S,vertex a b u ≠ x) :
    pushedWeight G w hbook S hSB ⟨s(x,y),hxy⟩ = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro e _
  apply ite_eq_right
  intro he
  obtain ⟨u,v,hu,hv,_,h | h⟩ := preimage_endpoints G hbook hSB x y hxy e he
  · exact hx u hu h.1
  · exact hx v hv h.2

theorem pushed_pair (x y : BookVertex (Fin n)) (hxy : bookGraph.Adj x y)
    (u v : Fin n)
    (hx : ∀ t,vertex a b t = x ↔ t = u)
    (hy : ∀ t,vertex a b t = y ↔ t = v) :
    pushedWeight G w hbook S hSB ⟨s(x,y),hxy⟩ =
      if u ∈ S ∧ v ∈ S then edgeWeight G w u v else 0 := by
  classical
  by_cases hs : u ∈ S ∧ v ∈ S
  · rw [ite_eq_left hs]
    by_cases hadj : G.Adj u v
    · let e : (G.induce (S : Set (Fin n))).edgeSet :=
        ⟨s((⟨u,hs.1⟩ : ↥S),(⟨v,hs.2⟩ : ↥S)),hadj⟩
      have he : (selectedEmbedding G hbook S hSB).mapEdgeSet e = ⟨s(x,y),hxy⟩ := by
        apply Subtype.ext
        change s(vertex a b u,vertex a b v) = s(x,y)
        rw [(hx u).mpr rfl,(hy v).mpr rfl]
      rw [pushedWeight,← he,extendRational_apply]
      simp only [sourceWeight,edgeWeight,dite_eq_left hadj]
      rfl
    · rw [edgeWeight,dite_eq_right hadj]
      apply Finset.sum_eq_zero
      intro e _
      apply ite_eq_right
      intro he
      obtain ⟨i,j,_,_,hij,h | h⟩ := preimage_endpoints G hbook hSB x y hxy e he
      · have hi := (hx i).mp h.1
        have hj := (hy j).mp h.2
        exact hadj (hi ▸ hj ▸ hij)
      · have hi := (hy i).mp h.1
        have hj := (hx j).mp h.2
        apply hadj
        simpa only [hi,hj] using hij.symm
  · rw [ite_eq_right hs]
    apply Finset.sum_eq_zero
    intro e _
    apply ite_eq_right
    intro he
    obtain ⟨i,j,hi,hj,_,h | h⟩ := preimage_endpoints G hbook hSB x y hxy e he
    · exact hs ⟨(hx i).mp h.1 ▸ hi,(hy j).mp h.2 ▸ hj⟩
    · exact hs ⟨(hx j).mp h.2 ▸ hj,(hy i).mp h.1 ▸ hi⟩

theorem hub_weight :
    pushedWeight G w hbook S hSB (edgeLabel none) =
      if a ∈ S ∧ b ∈ S then edgeWeight G w a b else 0 := by
  exact pushed_pair G hbook hSB w _ _ _ a b
    (vertex_first a b) (vertex_second hbook.hubs_ne)

theorem first_weight (i : Fin n) :
    pushedWeight G w hbook S hSB (edgeLabel (some (.inl i))) =
      if a ∈ S ∧ i ∈ S ∧ i ≠ a ∧ i ≠ b then edgeWeight G w a i else 0 := by
  by_cases hia : i = a
  · have hz : pushedWeight G w hbook S hSB (edgeLabel (some (.inl i))) = 0 := by
      have h := pushed_zero_of_absent G hbook hSB w (.inr i) firstHub
        (by trivial) (by intro u _; simp [vertex_leaf,hia])
      convert h using 1
      apply congrArg
      apply Subtype.ext
      exact Sym2.eq_swap
    rw [hz]
    simp [hia]
  · by_cases hib : i = b
    · have hz : pushedWeight G w hbook S hSB (edgeLabel (some (.inl i))) = 0 := by
        have h := pushed_zero_of_absent G hbook hSB w (.inr i) firstHub
          (by trivial) (by intro u _; simp [vertex_leaf,hib])
        convert h using 1
        apply congrArg
        apply Subtype.ext
        exact Sym2.eq_swap
      rw [hz]
      simp [hib]
    · have h := pushed_pair G hbook hSB w firstHub (.inr i) (by trivial) a i
        (vertex_first a b) (by intro u; simp [vertex_leaf,hia,hib])
      simpa only [edgeLabel,hia,hib,ne_eq,not_false_eq_true,and_true] using h

theorem second_weight (i : Fin n) :
    pushedWeight G w hbook S hSB (edgeLabel (some (.inr i))) =
      if b ∈ S ∧ i ∈ S ∧ i ≠ a ∧ i ≠ b then edgeWeight G w b i else 0 := by
  by_cases hia : i = a
  · have hz : pushedWeight G w hbook S hSB (edgeLabel (some (.inr i))) = 0 := by
      have h := pushed_zero_of_absent G hbook hSB w (.inr i) secondHub
        (by trivial) (by intro u _; simp [vertex_leaf,hia])
      convert h using 1
      apply congrArg
      apply Subtype.ext
      exact Sym2.eq_swap
    rw [hz]
    simp [hia]
  · by_cases hib : i = b
    · have hz : pushedWeight G w hbook S hSB (edgeLabel (some (.inr i))) = 0 := by
        have h := pushed_zero_of_absent G hbook hSB w (.inr i) secondHub
          (by trivial) (by intro u _; simp [vertex_leaf,hib])
        convert h using 1
        apply congrArg
        apply Subtype.ext
        exact Sym2.eq_swap
      rw [hz]
      simp [hib]
    · have h := pushed_pair G hbook hSB w secondHub (.inr i) (by trivial) b i
        (vertex_second hbook.hubs_ne) (by intro u; simp [vertex_leaf,hia,hib])
      simpa only [edgeLabel,hia,hib,ne_eq,not_false_eq_true,and_true] using h

end UnifiedPSD.BookPaddedWeights
