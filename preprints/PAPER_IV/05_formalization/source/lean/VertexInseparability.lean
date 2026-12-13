import OneBoundaryReachability

/-! # Vertex-pair inseparability and its behavior under an actual separator -/

namespace UnifiedPSD.VertexInseparability

open FiniteBlockDecomposition OneBoundaryReachability

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

structure Inseparable (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop where
  left_mem : u ∈ S
  right_mem : v ∈ S
  connected : (G.induce (S : Set V)).Reachable ⟨u,left_mem⟩ ⟨v,right_mem⟩
  deleted : ∀ c ∈ S,∀ (huc : u ≠ c) (hvc : v ≠ c),
    (G.induce ((S.erase c : Finset V) : Set V)).Reachable
      ⟨u,Finset.mem_erase.mpr ⟨huc,left_mem⟩⟩
      ⟨v,Finset.mem_erase.mpr ⟨hvc,right_mem⟩⟩

theorem Inseparable.symm {S : Finset V} {u v : V} (h : Inseparable G S u v) :
    Inseparable G S v u :=
  ⟨h.right_mem,h.left_mem,h.connected.symm,fun c hc hvc huc => (h.deleted c hc huc hvc).symm⟩

theorem inseparable_of_irreducible {S : Finset V} (hS : Irreducible G S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : Inseparable G S u v := by
  refine ⟨hu,hv,hS.preconnected ⟨u,hu⟩ ⟨v,hv⟩,?_⟩
  intro c hc huc hvc
  exact hS.erase_preconnected c hc _ _

def inclusionHom {S T : Finset V} (hST : S ⊆ T) :
    G.induce (S : Set V) →g G.induce (T : Set V) where
  toFun := fun v => ⟨v.val,hST v.property⟩
  map_rel' := by intro u v h; exact h

theorem Inseparable.mono {S T : Finset V} {u v : V}
    (h : Inseparable G S u v) (hST : S ⊆ T) : Inseparable G T u v := by
  refine ⟨hST h.left_mem,hST h.right_mem,h.connected.map (inclusionHom hST),?_⟩
  intro c _ huc hvc
  by_cases hcS : c ∈ S
  · exact (h.deleted c hcS huc hvc).map (inclusionHom (Finset.erase_subset_erase c hST))
  · have hs : S ⊆ T.erase c := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun he => hcS (he ▸ hx),hST hx⟩
    exact h.connected.map (inclusionHom hs)

def swapped {S : Finset V} (cut : Separation G S) : Separation G S where
  left := cut.right
  right := cut.left
  left_strict := cut.right_strict
  right_strict := cut.left_strict
  union_eq := by rw [Finset.union_comm,cut.union_eq]
  inter_small := by rw [Finset.inter_comm]; exact cut.inter_small
  no_cross := by
    intro u hu hun v hv hvn ha
    exact cut.no_cross v hv hvn u hu hun ha.symm

theorem Inseparable.in_left {S : Finset V} (cut : Separation G S)
    {u v : V} (h : Inseparable G S u v)
    (hu : u ∈ cut.left) (hv : v ∈ cut.left) : Inseparable G cut.left u v := by
  refine ⟨hu,hv,OneBoundaryReachability.Separation.reachable_left cut hu hv h.connected,?_⟩
  intro c hc huc hvc
  exact OneBoundaryReachability.Separation.reachable_left_erase cut c (Finset.mem_erase.mpr ⟨huc,hu⟩)
    (Finset.mem_erase.mpr ⟨hvc,hv⟩) (h.deleted c (cut.left_subset hc) huc hvc)

private theorem reachable_preserves {W : Type*} {H : SimpleGraph W}
    (P : W → Prop) (hstep : ∀ u v,H.Adj u v → P u → P v)
    {u v : W} (h : H.Reachable u v) : P u → P v := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => exact id
  | @cons x y z hadj rest ih => exact fun hx => ih (hstep x y hadj hx)

/-- Inseparable pairs cannot lie in opposite exclusive sides of a
separator of order zero or one. -/
theorem Inseparable.same_left {S : Finset V} (cut : Separation G S)
    {u v : V} (h : Inseparable G S u v)
    (hu : u ∈ cut.left) (hun : u ∉ cut.right) : v ∈ cut.left := by
  rcases cut.separator_cases with hd | ⟨c,hc⟩
  · apply reachable_preserves (fun x : {x // x ∈ (S : Set V)} => x.val ∈ cut.left)
      (fun a b hab ha => ?_) h.connected hu
    by_contra hb
    have hbR := (cut.mem_left_or_right b.property).resolve_left hb
    have han : a.val ∉ cut.right := by
      intro haR
      have hh : a.val ∈ cut.left ∩ cut.right := Finset.mem_inter.mpr ⟨ha,haR⟩
      simp [hd] at hh
    exact cut.no_cross a.val ha han b.val hbR hb hab
  · by_contra hvn
    have hcK : c ∈ cut.left ∩ cut.right := by rw [hc]; simp
    have hcS := cut.left_subset (Finset.mem_inter.mp hcK).1
    have huc : u ≠ c := by
      intro he
      subst u
      exact hun (Finset.mem_inter.mp hcK).2
    have hvc : v ≠ c := by
      intro he
      subst v
      exact hvn (Finset.mem_inter.mp hcK).1
    have hreach := h.deleted c hcS huc hvc
    apply hvn
    apply reachable_preserves
      (fun x : {x // x ∈ ((S.erase c : Finset V) : Set V)} => x.val ∈ cut.left)
      (fun a b hab ha => ?_) hreach hu
    by_contra hb
    have hbR := (cut.mem_left_or_right (Finset.mem_of_mem_erase b.property)).resolve_left hb
    have han : a.val ∉ cut.right := by
      intro haR
      have hh : a.val ∈ cut.left ∩ cut.right := Finset.mem_inter.mpr ⟨ha,haR⟩
      rw [hc] at hh
      exact (Finset.mem_erase.mp a.property).1 (Finset.mem_singleton.mp hh)
    exact cut.no_cross a.val ha han b.val hbR hb hab

theorem edge_third_same_left {S : Finset V} (cut : Separation G S)
    {a b v : V} (hab : G.Adj a b) (ha : a ∈ cut.left) (hb : b ∈ cut.left)
    (hav : Inseparable G S a v) (hbv : Inseparable G S b v) : v ∈ cut.left := by
  by_cases har : a ∈ cut.right
  · have hbr : b ∉ cut.right := by
      intro hbR
      apply hab.ne
      exact (Finset.card_le_one.mp cut.inter_small) a (Finset.mem_inter.mpr ⟨ha,har⟩)
        b (Finset.mem_inter.mpr ⟨hb,hbR⟩)
    exact hbv.same_left cut hb hbr
  · exact hav.same_left cut ha har

end UnifiedPSD.VertexInseparability
