import FiniteBlockDecomposition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The usual connected-block meaning of the separator decomposition

For a finite induced graph, having no separator of order zero or one is
equivalent to preconnectedness before and after deletion of any vertex.
On nontrivial vertex sets this is exactly connectedness with no cut vertex.
Consequently the canonical blocks used in the PSD recursion are the usual
maximal connected induced subgraphs without cut vertices, including the
two-vertex (bridge) convention.
-/

namespace UnifiedPSD.FiniteBlockDecomposition

universe u

variable {V : Type u} [DecidableEq V]

private theorem reachable_preserves {W : Type*} {G : SimpleGraph W}
    (P : W → Prop) (hstep : ∀ u v, G.Adj u v → P u → P v)
    {u v : W} (hreach : G.Reachable u v) : P u → P v := by
  obtain ⟨walk⟩ := hreach
  induction walk with
  | nil => exact id
  | @cons x y z hadj rest ih => exact fun hx => ih (hstep x y hadj hx)

/-- Failure of preconnectedness supplies an actual disjoint separation. -/
theorem exists_disjoint_separation_of_not_preconnected {G : SimpleGraph V}
    {S : Finset V} (h : ¬ (G.induce (S : Set V)).Preconnected) :
    ∃ cut : Separation G S, cut.left ∩ cut.right = ∅ := by
  classical
  unfold SimpleGraph.Preconnected at h
  push Not at h
  obtain ⟨u, v, huv⟩ := h
  let L : Finset V := S.filter fun x =>
    ∃ hx : x ∈ S, (G.induce (S : Set V)).Reachable u ⟨x, hx⟩
  have huL : u.val ∈ L := by
    exact Finset.mem_filter.mpr ⟨u.property, ⟨u.property, .rfl⟩⟩
  have hvL : v.val ∉ L := by
    intro hv
    obtain ⟨_, hreach⟩ := (Finset.mem_filter.mp hv).2
    exact huv hreach
  have hLS : L ⊆ S := Finset.filter_subset _ _
  let cut : Separation G S := {
    left := L
    right := S \ L
    left_strict := ⟨hLS, fun hs => hvL (hs v.property)⟩
    right_strict := ⟨Finset.sdiff_subset,
      fun hs => (Finset.mem_sdiff.mp (hs u.property)).2 huL⟩
    union_eq := by ext x; simp only [Finset.mem_union, Finset.mem_sdiff];
                   constructor <;> intro hx
                   · rcases hx with hx | hx
                     · exact hLS hx
                     · exact hx.1
                   · by_cases hxL : x ∈ L
                     · exact Or.inl hxL
                     · exact Or.inr ⟨hx, hxL⟩
    inter_small := by simp
    no_cross := by
      intro a ha han b hb hbn hadj
      obtain ⟨haS, hra⟩ := (Finset.mem_filter.mp ha).2
      have hbS := (Finset.mem_sdiff.mp hb).1
      have hab : (G.induce (S : Set V)).Adj ⟨a, haS⟩ ⟨b, hbS⟩ := hadj
      exact hbn (Finset.mem_filter.mpr ⟨hbS, ⟨hbS, hra.trans hab.reachable⟩⟩)
  }
  exact ⟨cut, by simp [cut]⟩

/-- A disjoint separation obstructs preconnectedness of the induced graph. -/
theorem Separation.not_preconnected_of_disjoint {G : SimpleGraph V} {S : Finset V}
    (cut : Separation G S) (hdisj : cut.left ∩ cut.right = ∅) :
    ¬ (G.induce (S : Set V)).Preconnected := by
  obtain ⟨u, huS, huR⟩ := Finset.not_subset.mp cut.right_strict.2
  obtain ⟨v, hvS, hvL⟩ := Finset.not_subset.mp cut.left_strict.2
  have huL := (cut.mem_left_or_right huS).resolve_right huR
  intro hconn
  have hreach := hconn ⟨u, huS⟩ ⟨v, hvS⟩
  apply hvL
  apply reachable_preserves (fun x : {x // x ∈ (S : Set V)} => x.val ∈ cut.left)
      (fun a b hab haL => ?_) hreach huL
  by_contra hbL
  have hbR := (cut.mem_left_or_right b.property).resolve_left hbL
  have haR : a.val ∉ cut.right := by
    intro haR
    have hh : a.val ∈ cut.left ∩ cut.right := Finset.mem_inter.mpr ⟨haL, haR⟩
    simp [hdisj] at hh
  exact cut.no_cross a.val haL haR b.val hbR hbL hab

/-- Reinsert a deleted vertex as the common boundary of a disjoint cut. -/
def Separation.insert_vertex {G : SimpleGraph V} {S : Finset V} (c : V)
    (hc : c ∈ S) (cut : Separation G (S.erase c))
    (hdisj : cut.left ∩ cut.right = ∅) : Separation G S where
  left := insert c cut.left
  right := insert c cut.right
  left_strict := by
    refine ⟨Finset.insert_subset_iff.mpr ⟨hc, cut.left_subset.trans (Finset.erase_subset _ _)⟩, ?_⟩
    intro hs
    apply cut.left_strict.2
    intro x hx
    have he := Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hx))
    exact he.resolve_left (Finset.mem_erase.mp hx).1
  right_strict := by
    refine ⟨Finset.insert_subset_iff.mpr ⟨hc, cut.right_subset.trans (Finset.erase_subset _ _)⟩, ?_⟩
    intro hs
    apply cut.right_strict.2
    intro x hx
    have he := Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hx))
    exact he.resolve_left (Finset.mem_erase.mp hx).1
  union_eq := by
    rw [← Finset.insert_union_distrib, cut.union_eq, Finset.insert_erase hc]
  inter_small := by
    have he : insert c cut.left ∩ insert c cut.right = {c} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, hr⟩
        rcases hl with h | h
        · exact h
        · rcases hr with hh | hh
          · exact hh
          · have hn : x ∈ cut.left ∩ cut.right := Finset.mem_inter.mpr ⟨h, hh⟩
            simp [hdisj] at hn
      · intro h
        exact ⟨Or.inl h, Or.inl h⟩
    simp [he]
  no_cross := by
    intro u hu hun v hv hvn
    have huc : u ≠ c := fun h => hun (Finset.mem_insert.mpr (Or.inl h))
    have hvc : v ≠ c := fun h => hvn (Finset.mem_insert.mpr (Or.inl h))
    exact cut.no_cross u ((Finset.mem_insert.mp hu).resolve_left huc)
      (fun h => hun (Finset.mem_insert_of_mem h))
      v ((Finset.mem_insert.mp hv).resolve_left hvc)
      (fun h => hvn (Finset.mem_insert_of_mem h))

theorem Irreducible.preconnected {G : SimpleGraph V} {S : Finset V}
    (hS : Irreducible G S) : (G.induce (S : Set V)).Preconnected := by
  by_contra h
  obtain ⟨cut, _⟩ := exists_disjoint_separation_of_not_preconnected h
  exact hS ⟨cut⟩

theorem Irreducible.erase_preconnected {G : SimpleGraph V} {S : Finset V}
    (hS : Irreducible G S) (c : V) (hc : c ∈ S) :
    (G.induce ((S.erase c : Finset V) : Set V)).Preconnected := by
  by_contra h
  obtain ⟨cut, hdisj⟩ := exists_disjoint_separation_of_not_preconnected h
  exact hS ⟨cut.insert_vertex c hc hdisj⟩

/-- Preconnectedness and absence of a cut vertex exclude all separators
of order zero or one. -/
theorem irreducible_of_preconnected_erase {G : SimpleGraph V} {S : Finset V}
    (hconn : (G.induce (S : Set V)).Preconnected)
    (herase : ∀ c ∈ S, (G.induce ((S.erase c : Finset V) : Set V)).Preconnected) :
    Irreducible G S := by
  rintro ⟨cut⟩
  rcases cut.separator_cases with hdisj | ⟨c, hseparator⟩
  · exact cut.not_preconnected_of_disjoint hdisj hconn
  · have hc : c ∈ cut.left ∩ cut.right := by rw [hseparator]; simp
    have hcL := (Finset.mem_inter.mp hc).1
    have hcR := (Finset.mem_inter.mp hc).2
    have hcS := cut.left_subset hcL
    have hnL : ¬ S.erase c ⊆ cut.left := by
      obtain ⟨v, hvS, hvL⟩ := Finset.not_subset.mp cut.left_strict.2
      intro hs
      have hvc : v ≠ c := by intro he; subst v; exact hvL hcL
      exact hvL (hs (Finset.mem_erase.mpr ⟨hvc, hvS⟩))
    have hnR : ¬ S.erase c ⊆ cut.right := by
      obtain ⟨u, huS, huR⟩ := Finset.not_subset.mp cut.right_strict.2
      intro hs
      have huc : u ≠ c := by intro he; subst u; exact huR hcR
      exact huR (hs (Finset.mem_erase.mpr ⟨huc, huS⟩))
    let reduced := cut.restrict (S.erase c) (Finset.erase_subset _ _) hnL hnR
    have hdisj : reduced.left ∩ reduced.right = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hl := Finset.mem_inter.mp (Finset.mem_inter.mp hx).1
      have hr := Finset.mem_inter.mp (Finset.mem_inter.mp hx).2
      have hxsep : x ∈ cut.left ∩ cut.right := Finset.mem_inter.mpr ⟨hl.2, hr.2⟩
      rw [hseparator] at hxsep
      exact (Finset.mem_erase.mp hl.1).1 (Finset.mem_singleton.mp hxsep)
    exact reduced.not_preconnected_of_disjoint hdisj (herase c hcS)

theorem irreducible_iff_preconnected_erase {G : SimpleGraph V} {S : Finset V} :
    Irreducible G S ↔ (G.induce (S : Set V)).Preconnected ∧
      ∀ c ∈ S, (G.induce ((S.erase c : Finset V) : Set V)).Preconnected := by
  exact ⟨fun h => ⟨h.preconnected, h.erase_preconnected⟩,
    fun h => irreducible_of_preconnected_erase h.1 h.2⟩

theorem Irreducible.connected {G : SimpleGraph V} {S : Finset V}
    (hS : Irreducible G S) (hne : S.Nonempty) :
    (G.induce (S : Set V)).Connected := by
  obtain ⟨u, hu⟩ := hne
  let : Nonempty {v // v ∈ (S : Set V)} := ⟨⟨u, hu⟩⟩
  exact ⟨hS.preconnected⟩

/-- On a nonempty induced vertex set, the separator and usual connectivity
definitions of a graph without cut vertices coincide. -/
theorem irreducible_iff_connected_erase {G : SimpleGraph V} {S : Finset V}
    (hne : S.Nonempty) :
    Irreducible G S ↔ (G.induce (S : Set V)).Connected ∧
      ∀ c ∈ S, (G.induce ((S.erase c : Finset V) : Set V)).Preconnected := by
  exact ⟨fun h => ⟨h.connected hne, h.erase_preconnected⟩,
    fun h => irreducible_of_preconnected_erase h.1.preconnected h.2⟩

/-- The conventional induced connected blocks without cut vertices. The
cardinality bound retains two-vertex blocks and omits isolated vertices. -/
def IsConnectedBlock (G : SimpleGraph V) (S B : Finset V) : Prop :=
  B ⊆ S ∧ 2 ≤ B.card ∧
    (G.induce (B : Set V)).Connected ∧
    (∀ c ∈ B, (G.induce ((B.erase c : Finset V) : Set V)).Preconnected) ∧
    ∀ T : Finset V, B ⊆ T → T ⊆ S →
      (G.induce (T : Set V)).Connected →
      (∀ c ∈ T, (G.induce ((T.erase c : Finset V) : Set V)).Preconnected) → T = B

/-- The actual canonical blocks used by the decomposition are precisely the
usual maximal connected induced subgraphs without cut vertices. -/
theorem isBlock_iff_isConnectedBlock {G : SimpleGraph V} {S B : Finset V} :
    IsBlock G S B ↔ IsConnectedBlock G S B := by
  constructor
  · intro h
    have hn : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.2.1)
    refine ⟨h.1, h.2.1, h.2.2.1.connected hn, h.2.2.1.erase_preconnected, ?_⟩
    intro T hBT hTS hconn herase
    exact h.2.2.2 T hBT hTS (irreducible_of_preconnected_erase hconn.preconnected herase)
  · intro h
    refine ⟨h.1, h.2.1, irreducible_of_preconnected_erase h.2.2.1.preconnected h.2.2.2.1, ?_⟩
    intro T hBT hTS hT
    have hcard : 2 ≤ T.card := le_trans h.2.1 (Finset.card_le_card hBT)
    have hn : T.Nonempty := Finset.card_pos.mp (by omega)
    exact h.2.2.2.2 T hBT hTS (hT.connected hn) hT.erase_preconnected

theorem mem_blocks_iff_isConnectedBlock {G : SimpleGraph V} {S B : Finset V} :
    B ∈ blocks G S ↔ IsConnectedBlock G S B :=
  mem_blocks_iff.trans isBlock_iff_isConnectedBlock

/-- In order two, irreducibility is exactly adjacency. This confirms the
edge-block convention rather than imposing a minimum of three vertices. -/
theorem pair_irreducible_iff_adj {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    Irreducible G {u, v} ↔ G.Adj u v := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := irreducible_has_edge h (by simp [hne])
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · exact edge_irreducible

end UnifiedPSD.FiniteBlockDecomposition
