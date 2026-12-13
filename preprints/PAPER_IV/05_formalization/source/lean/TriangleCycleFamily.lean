import FiniteBlockStructuralTools
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Option

/-! The universal triangle-on-a-cycle family from Section 7.1.

The definition uses the actual Mathlib cycle graph on the `some` vertices.
The extra vertex `none` is joined to cycle vertices zero and one.
-/

namespace UnifiedPSD.TriangleCycleFamily

open FiniteBlockDecomposition ChordalBookStructure

def graph (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj u v := match u,v with
    | none,none => False
    | none,some i => i.val = 0 ∨ i.val = 1
    | some i,none => i.val = 0 ∨ i.val = 1
    | some i,some j => (SimpleGraph.cycleGraph k).Adj i j
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro u h
    cases u with
    | none => exact h
    | some i => exact (SimpleGraph.cycleGraph k).loopless.irrefl i h⟩

instance (k : ℕ) : DecidableRel (graph k).Adj := fun u v => by
  cases u <;> cases v <;> dsimp [graph] <;> infer_instance

@[simp] theorem adj_some {k : ℕ} (i j : Fin k) :
    (graph k).Adj (some i) (some j) ↔ (SimpleGraph.cycleGraph k).Adj i j := Iff.rfl

@[simp] theorem adj_apex {k : ℕ} (i : Fin k) :
    (graph k).Adj none (some i) ↔ i.val = 0 ∨ i.val = 1 := Iff.rfl

@[simp] theorem adj_to_apex {k : ℕ} (i : Fin k) :
    (graph k).Adj (some i) none ↔ i.val = 0 ∨ i.val = 1 := Iff.rfl

theorem cycle_adj_iff {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k) := by
  rw [SimpleGraph.cycleGraph_adj']
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · rw [Fin.coe_sub_iff_lt.mpr hij,Fin.sub_val_of_le (show i ≤ j from le_of_lt hij)]
    omega
  · have he : i = j := Fin.ext hij
    subst j
    rw [Fin.sub_val_of_le le_rfl]
    simp only [Nat.sub_self]
    omega
  · rw [Fin.sub_val_of_le (show j ≤ i from le_of_lt hij),Fin.coe_sub_iff_lt.mpr hij]
    omega

theorem cycle_triangle_false {k : ℕ} (hk : 4 ≤ k) (a b c : Fin k)
    (hab : (SimpleGraph.cycleGraph k).Adj a b)
    (hac : (SimpleGraph.cycleGraph k).Adj a c)
    (hbc : (SimpleGraph.cycleGraph k).Adj b c) : False := by
  rw [cycle_adj_iff hk] at hab hac hbc
  rcases hab with hab | hab | hab | hab <;>
    rcases hac with hac | hac | hac | hac <;>
    rcases hbc with hbc | hbc | hbc | hbc <;> omega

def core (k : ℕ) : Finset (Option (Fin k)) :=
  Finset.univ.filter fun v => v.elim true (fun i => decide (i.val ≤ 1)) = true

@[simp] theorem apex_mem_core (k : ℕ) : none ∈ core k := by simp [core]
@[simp] theorem some_mem_core {k : ℕ} (i : Fin k) : some i ∈ core k ↔ i.val ≤ 1 := by
  simp [core]

def zero {k : ℕ} (hk : 4 ≤ k) : Fin k := ⟨0,by omega⟩
def one {k : ℕ} (hk : 4 ≤ k) : Fin k := ⟨1,by omega⟩

theorem core_eq {k : ℕ} (hk : 4 ≤ k) :
    core k = {none,some (zero hk),some (one hk)} := by
  ext v
  cases v with
  | none => simp
  | some i => simp only [some_mem_core,Finset.mem_insert,Finset.mem_singleton,
      Option.some_ne_none,Option.some.injEq,Fin.ext_iff,zero,one,false_or]; omega

theorem core_card {k : ℕ} (hk : 4 ≤ k) : (core k).card = 3 := by
  rw [core_eq hk]
  simp [zero,one,Fin.ext_iff]

theorem core_book {k : ℕ} (hk : 4 ≤ k) :
    BookOn (graph k) (core k) (some (zero hk)) (some (one hk)) := by
  refine ⟨by simp [zero],by simp [one],by simp [zero,one,Fin.ext_iff],?_⟩
  intro u hu v hv
  cases u with
  | none =>
    cases v with
    | none => simp [graph]
    | some j =>
      simp [graph,zero,one,Fin.ext_iff]
  | some i =>
    have hi := (some_mem_core i).mp hu
    cases v with
    | none =>
      simp [graph,zero,one,Fin.ext_iff]
    | some j =>
      have hj := (some_mem_core j).mp hv
      simp only [adj_some,cycle_adj_iff hk,ne_eq,Option.some.injEq,Fin.ext_iff,zero,one]
      omega

theorem has_triangle {k : ℕ} (hk : 4 ≤ k) :
    (graph k).Adj none (some (zero hk)) ∧
    (graph k).Adj none (some (one hk)) ∧
    (graph k).Adj (some (zero hk)) (some (one hk)) := by
  simp [zero,one,cycle_adj_iff hk]

theorem triangle_vertices_mem_core {k : ℕ} (hk : 4 ≤ k)
    (a b c : Option (Fin k)) (hab : (graph k).Adj a b)
    (hac : (graph k).Adj a c) (hbc : (graph k).Adj b c) :
    a ∈ core k ∧ b ∈ core k ∧ c ∈ core k := by
  cases a with
  | none =>
    cases b with
    | none => exact hab.elim
    | some b =>
      cases c with
      | none => exact hac.elim
      | some c =>
        have hb : b.val = 0 ∨ b.val = 1 := hab
        have hc : c.val = 0 ∨ c.val = 1 := hac
        simp only [apex_mem_core,some_mem_core,true_and]
        omega
  | some a =>
    cases b with
    | none =>
      cases c with
      | none => exact hbc.elim
      | some c =>
        have ha : a.val = 0 ∨ a.val = 1 := hab
        have hc : c.val = 0 ∨ c.val = 1 := hbc
        simp only [apex_mem_core,some_mem_core,true_and]
        omega
    | some b =>
      cases c with
      | none =>
        have ha : a.val = 0 ∨ a.val = 1 := hac
        have hb : b.val = 0 ∨ b.val = 1 := hbc
        simp only [apex_mem_core,some_mem_core,and_true]
        omega
      | some c => exact (cycle_triangle_false hk a b c hab hac hbc).elim

theorem degree_le_three {k : ℕ} (hk : 4 ≤ k) (v : Option (Fin k)) :
    (graph k).degree v ≤ 3 := by
  cases v with
  | none =>
    have hs : (graph k).neighborFinset none ⊆ {some (zero hk),some (one hk)} := by
      intro v hv
      cases v with
      | none => simp at hv
      | some i =>
        have hi : i.val = 0 ∨ i.val = 1 := by simpa only [SimpleGraph.mem_neighborFinset,adj_apex] using hv
        simpa only [Finset.mem_insert,Finset.mem_singleton,Option.some.injEq,Fin.ext_iff,zero,one] using hi
    exact (Finset.card_le_card hs).trans (Finset.card_le_two.trans (by omega))
  | some i =>
    have hs : (graph k).neighborFinset (some i) ⊆
        insert none (((SimpleGraph.cycleGraph k).neighborFinset i).image some) := by
      intro v hv
      cases v with
      | none => exact Finset.mem_insert_self _ _
      | some j =>
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,
          by simpa only [SimpleGraph.mem_neighborFinset,adj_some] using hv,rfl⟩)
    have hc : ((SimpleGraph.cycleGraph k).neighborFinset i).card ≤ 2 := by
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k =>
          rw [SimpleGraph.cycleGraph_neighborFinset]
          exact Finset.card_le_two
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_insert_le none (((SimpleGraph.cycleGraph k).neighborFinset i).image some)
    have h3 := Finset.card_image_le (s := (SimpleGraph.cycleGraph k).neighborFinset i) (f := some)
    change ((graph k).neighborFinset (some i)).card ≤ 3
    omega

theorem not_book {k : ℕ} (hk : 4 ≤ k) :
    ¬ ∃ a b, BookOn (graph k) Finset.univ a b := by
  rintro ⟨a,b,h⟩
  have he : (graph k).neighborFinset a = Finset.univ.erase a := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset,Finset.mem_erase,Finset.mem_univ,and_true]
    exact ⟨fun hv => hv.ne.symm,fun hv => h.first_adj (Finset.mem_univ _) hv.symm⟩
  have hd : (graph k).degree a = k := by
    simp [SimpleGraph.degree,he,Fintype.card_option]
  have hb := degree_le_three hk a
  omega

theorem order (k : ℕ) : Fintype.card (Option (Fin k)) = k + 1 := by simp

theorem iso_order {k l : ℕ} (e : graph k ≃g graph l) : k = l := by
  have h := Fintype.card_congr e.toEquiv
  simp only [order] at h
  omega

end UnifiedPSD.TriangleCycleFamily
