import GraphEmbeddingTransport
import BookEdges
import GraphK2m
import GraphPentagon

/-! Matching rank under graph embeddings, small vertex covers, and the
concrete block models occurring in Corollary 5.3. -/

open scoped BigOperators
namespace UnifiedPSD.GraphMatchingRank
open GraphPairCapacity GraphEmbeddingTransport EdgeLawTransport GraphReciprocal
  BookGraphCoordinates BookEdges

noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem matchingNumber_le_of_embedding (f : G ↪g H) : matchingNumber G ≤ matchingNumber H := by
  apply (matchingNumber_le_iff G _).mpr
  intro S hS
  have hm : IsMatching H (S.map f.mapEdgeSet) := by
    rintro e he e' he' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp he'
    exact (embedding_edgeCompatible_iff f a b).mpr
      (hS ha hb (fun hab => hne (congrArg f.mapEdgeSet hab)))
  simpa only [Finset.card_map] using
    (matchingNumber_le_iff H (matchingNumber H)).mp le_rfl _ hm

theorem matchingNumber_eq_of_edge_surjective (f : G ↪g H)
    (hf : Function.Surjective f.mapEdgeSet) : matchingNumber G = matchingNumber H := by
  apply le_antisymm (matchingNumber_le_of_embedding f)
  apply (matchingNumber_le_iff H _).mpr
  intro S hS
  let T := restrictState f.mapEdgeSet S
  have hT : IsMatching G T := by
    intro e he e' he' hne
    exact (embedding_edgeCompatible_iff f e e').mp
      (hS ((mem_restrictState _ _ _).mp he) ((mem_restrictState _ _ _).mp he')
        (fun h => hne (f.mapEdgeSet.injective h)))
  have hmap : T.map f.mapEdgeSet = S := by
    rw [map_restrictState]
    apply Finset.filter_eq_self.mpr
    intro e _
    exact hf e
  have hcard : T.card = S.card := by rw [← hmap, Finset.card_map]
  rw [← hcard]
  exact (matchingNumber_le_iff G (matchingNumber G)).mp le_rfl T hT

theorem matchingNumber_iso (f : G ≃g H) : matchingNumber G = matchingNumber H :=
  le_antisymm (matchingNumber_le_of_embedding f.toEmbedding)
    (matchingNumber_le_of_embedding f.symm.toEmbedding)

omit [DecidableRel G.Adj] in
theorem matching_card_double_le (S : Finset G.edgeSet) (hS : IsMatching G S) :
    2 * S.card ≤ Fintype.card V := by
  have hcard : (S.biUnion (fun e => e.val.toFinset)).card = ∑ e ∈ S, e.val.toFinset.card :=
    Finset.card_biUnion hS
  have he (e : G.edgeSet) : e.val.toFinset.card = 2 := by
    rw [edge_toFinset]
    simp [edge_endpoints_distinct G e]
  simp_rw [he] at hcard
  simpa [hcard, Nat.mul_comm] using (Finset.card_le_univ (S.biUnion (fun e => e.val.toFinset)))

theorem matchingNumber_le_two_of_card_le_five (hV : Fintype.card V ≤ 5) :
    matchingNumber G ≤ 2 := by
  apply (matchingNumber_le_iff G 2).mpr
  intro S hS
  have h := matching_card_double_le S hS
  omega

theorem matchingNumber_le_cover (C : Finset V)
    (hC : ∀ e : G.edgeSet, ∃ v ∈ C, v ∈ e.val.toFinset) : matchingNumber G ≤ C.card := by
  choose f hf hfe using hC
  apply (matchingNumber_le_iff G C.card).mpr
  intro S hS
  apply Finset.card_le_card_of_injOn f
  · intro e _
    exact hf e
  · intro e he e' he' heq
    by_contra hne
    exact (Finset.disjoint_left.mp (hS he he' hne)) (hfe e) (heq ▸ hfe e')

theorem book_matchingNumber_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matchingNumber (@bookGraph ι) ≤ 2 := by
  have hcover : ∀ e : (@bookGraph ι).edgeSet,
      ∃ v ∈ ({firstHub, secondHub} : Finset (BookVertex ι)), v ∈ e.val.toFinset := by
    intro e
    obtain ⟨k, rfl⟩ := edgeLabel_surjective e
    cases k with
    | none => exact ⟨firstHub, by simp, by simp [edgeLabel]⟩
    | some k => cases k with
      | inl i => exact ⟨firstHub, by simp, by simp [edgeLabel]⟩
      | inr i => exact ⟨secondHub, by simp, by simp [edgeLabel]⟩
  simpa [firstHub, secondHub] using matchingNumber_le_cover _ hcover

theorem completeBipartite_matchingNumber_le_two (I : Type*) [Fintype I] [DecidableEq I] :
    matchingNumber (GraphK2m.graph I) ≤ 2 := by
  have hcover : ∀ e : (GraphK2m.graph I).edgeSet,
      ∃ v ∈ ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ I)), v ∈ e.val.toFinset := by
    intro e
    obtain ⟨⟨b, i⟩, rfl⟩ := GraphK2m.edgeLabel_surjective I e
    refine ⟨Sum.inl b, ?_, ?_⟩
    · cases b <;> simp
    · simp [GraphK2m.edgeLabel]
  simpa using matchingNumber_le_cover _ hcover

theorem pentagon_matchingNumber_le_two : matchingNumber PentagonPSD.pentagon ≤ 2 :=
  matchingNumber_le_two_of_card_le_five (by norm_num)

end
end UnifiedPSD.GraphMatchingRank
