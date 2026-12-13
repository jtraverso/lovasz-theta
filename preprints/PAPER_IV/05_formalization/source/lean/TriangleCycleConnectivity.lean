import TriangleCycleFamily

/-! The complete triangle-on-cycle graph is one canonical nontrivial block. -/

namespace UnifiedPSD.TriangleCycleFamily

open FiniteBlockDecomposition ChordalBookStructure

variable {k : ℕ}

def ring (k : ℕ) : Finset (Option (Fin k)) := Finset.univ.erase none

@[simp] theorem some_mem_ring (i : Fin k) : some i ∈ ring k := by simp [ring]
@[simp] theorem apex_notMem_ring : none ∉ ring k := by simp [ring]

theorem segment_reachable (S : Finset (Option (Fin k))) (i j : Fin k)
    (hij : i.val ≤ j.val)
    (hin : ∀ t : Fin k, i.val ≤ t.val → t.val ≤ j.val → some t ∈ S) :
    ((graph k).induce (S : Set (Option (Fin k)))).Reachable
      ⟨some i,hin i le_rfl hij⟩ ⟨some j,hin j hij le_rfl⟩ := by
  have hind : ∀ (d : ℕ) (hd : i.val + d ≤ j.val),
      ((graph k).induce (S : Set (Option (Fin k)))).Reachable
        ⟨some i,hin i le_rfl hij⟩
        ⟨some (⟨i.val+d,by omega⟩ : Fin k),hin _ (by simp) hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro hd
      have hp := ih (by omega)
      apply hp.trans
      apply SimpleGraph.Adj.reachable
      change (SimpleGraph.cycleGraph k).Adj
        (⟨i.val+d,by omega⟩ : Fin k) (⟨i.val+(d+1),by omega⟩ : Fin k)
      apply SimpleGraph.pathGraph_le_cycleGraph
      rw [SimpleGraph.pathGraph_adj]
      exact Or.inl (by dsimp only; omega)
  have he : i.val + (j.val-i.val) = j.val := Nat.add_sub_of_le hij
  simpa only [he,Fin.eta] using hind (j.val-i.val) (by omega)

theorem ring_preconnected : ((graph k).induce (ring k : Set (Option (Fin k)))).Preconnected := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩
  cases u with
  | none => exact (apex_notMem_ring hu).elim
  | some i =>
    cases v with
    | none => exact (apex_notMem_ring hv).elim
    | some j =>
      rcases le_total i.val j.val with hij | hji
      · exact segment_reachable (ring k) i j hij (fun t _ _ => some_mem_ring t)
      · exact (segment_reachable (ring k) j i hji (fun t _ _ => some_mem_ring t)).symm

theorem ring_erase_preconnected (hk : 4 ≤ k) (c : Fin k) :
    ((graph k).induce ((ring k).erase (some c) : Set (Option (Fin k)))).Preconnected := by
  let S := (ring k).erase (some c)
  have hs (t : Fin k) : some t ∈ S ↔ t ≠ c := by simp [S]
  have ordered (i j : Fin k) (hij : i.val ≤ j.val) (hic : i ≠ c) (hjc : j ≠ c) :
      ((graph k).induce (S : Set (Option (Fin k)))).Reachable
        ⟨some i,(hs i).mpr hic⟩ ⟨some j,(hs j).mpr hjc⟩ := by
    by_cases hout : c.val < i.val ∨ j.val < c.val
    · have hin : ∀ t : Fin k, i.val ≤ t.val → t.val ≤ j.val → some t ∈ S := by
        intro t hit htj
        apply (hs t).mpr
        intro he
        have hv := congrArg Fin.val he
        omega
      exact segment_reachable S i j hij hin
    · have hic' : i.val ≠ c.val := fun he => hic (Fin.ext he)
      have hjc' : j.val ≠ c.val := fun he => hjc (Fin.ext he)
      have hci : i.val < c.val := by omega
      have hcj : c.val < j.val := by omega
      let z : Fin k := ⟨0,by omega⟩
      let t : Fin k := ⟨k-1,by omega⟩
      have hz : some z ∈ S := (hs z).mpr (fun he => by have hh := congrArg Fin.val he; dsimp [z] at hh; omega)
      have ht : some t ∈ S := (hs t).mpr (fun he => by have hh := congrArg Fin.val he; dsimp [t] at hh; omega)
      have hzi : ((graph k).induce (S : Set (Option (Fin k)))).Reachable
          ⟨some z,hz⟩ ⟨some i,(hs i).mpr hic⟩ := by
        have hin : ∀ a : Fin k, z.val ≤ a.val → a.val ≤ i.val → some a ∈ S := by
          intro a _ hai
          apply (hs a).mpr
          intro he
          have hh := congrArg Fin.val he
          omega
        exact segment_reachable S z i (by simp [z]) hin
      have hjt : ((graph k).induce (S : Set (Option (Fin k)))).Reachable
          ⟨some j,(hs j).mpr hjc⟩ ⟨some t,ht⟩ := by
        have hin : ∀ a : Fin k, j.val ≤ a.val → a.val ≤ t.val → some a ∈ S := by
          intro a hja _
          apply (hs a).mpr
          intro he
          have hh := congrArg Fin.val he
          omega
        exact segment_reachable S j t (by dsimp [t]; omega) hin
      have hzt : ((graph k).induce (S : Set (Option (Fin k)))).Adj ⟨some z,hz⟩ ⟨some t,ht⟩ := by
        change (SimpleGraph.cycleGraph k).Adj z t
        rw [cycle_adj_iff hk]
        exact Or.inr (Or.inr (Or.inl ⟨rfl,by dsimp [t]; omega⟩))
      exact hzi.symm.trans (hzt.reachable.trans hjt.symm)
  rintro ⟨u,hu⟩ ⟨v,hv⟩
  cases u with
  | none => exact (apex_notMem_ring (Finset.mem_of_mem_erase hu)).elim
  | some i =>
    cases v with
    | none => exact (apex_notMem_ring (Finset.mem_of_mem_erase hv)).elim
    | some j =>
      have hi : i ≠ c := (hs i).mp hu
      have hj : j ≠ c := (hs j).mp hv
      rcases le_total i.val j.val with hij | hji
      · exact ordered i j hij hi hj
      · exact (ordered j i hji hj hi).symm

theorem ring_irreducible (hk : 4 ≤ k) : Irreducible (graph k) (ring k) := by
  apply irreducible_of_preconnected_erase ring_preconnected
  intro c hc
  cases c with
  | none => exact (apex_notMem_ring hc).elim
  | some i => exact ring_erase_preconnected hk i

theorem graph_irreducible (hk : 4 ≤ k) : Irreducible (graph k) Finset.univ := by
  have hu : ring k ∪ core k = Finset.univ := by
    ext v
    cases v <;> simp [ring]
  rw [←hu]
  apply (ring_irreducible hk).union_of_inter_card_ge_two (core_book hk).irreducible
  have hs : {some (zero hk),some (one hk)} ⊆ ring k ∩ core k := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp [zero]
    · have he := Finset.mem_singleton.mp hv
      subst v
      simp [one]
  have hc := Finset.card_le_card hs
  simpa [zero,one,Fin.ext_iff] using hc

theorem one_block (hk : 4 ≤ k) :
    blocks (graph k) Finset.univ = {Finset.univ} := by
  apply blocks_eq_singleton_of_irreducible (graph_irreducible hk)
  simp only [Finset.card_univ,order]
  omega

end UnifiedPSD.TriangleCycleFamily
