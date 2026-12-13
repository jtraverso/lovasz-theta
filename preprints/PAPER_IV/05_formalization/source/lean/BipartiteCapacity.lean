import LeanPool.MaxFlowMinCut
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-! # Capacitated bipartite matrices from finite max-flow/min-cut

This is a genuine existence result for a nonnegative matrix with bounded rows,
columns and entries. Its cut criterion will be used for the pair-capacity LP.
-/

open scoped BigOperators

namespace UnifiedPSD.BipartiteCapacity

open Contrib.MaxFlowMinCut

noncomputable section

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

abbrev Node := Option (Option (E ⊕ F))

def capacity (x : E → ℝ) (y : F → ℝ) (c : E → F → ℝ) :
    Node (E := E) (F := F) → Node (E := E) (F := F) → ℝ
  | none, some (some (.inl i)) => x i
  | some (some (.inl i)), some (some (.inr j)) => c i j
  | some (some (.inr j)), some none => y j
  | _, _ => 0

def network (x : E → ℝ) (y : F → ℝ) (c : E → F → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hc : ∀ i j, 0 ≤ c i j) : Network (Node (E := E) (F := F)) where
  cap := capacity x y c
  capNonneg := by
    rintro (_ | _ | (_ | _)) (_ | _ | (_ | _)) <;>
      first | exact le_refl 0 | exact hx _ | exact hy _ | exact hc _ _
  s := none
  t := some none
  st := by simp

variable (x : E → ℝ) (y : F → ℝ) (c : E → F → ℝ)
variable (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hc : ∀ i j, 0 ≤ c i j)

theorem flow_zero (P : Flow (network x y c hx hy hc)) (u v : Node (E := E) (F := F))
    (huv : capacity x y c u v = 0) (hvu : capacity x y c v u = 0) :
    P.f u v = 0 := by
  have h1 := P.capacitated u v
  have h2 := P.capacitated v u
  change P.f u v ≤ capacity x y c u v at h1
  change P.f v u ≤ capacity x y c v u at h2
  rw [huv] at h1
  rw [hvu] at h2
  have h3 := P.skew u v
  linarith

theorem flow_row_sum (P : Flow (network x y c hx hy hc)) (i : E) :
    (∑ j, P.f (some (some (.inl i))) (some (some (.inr j)))) =
      P.f none (some (some (.inl i))) := by
  have h := P.conserved (some (some (.inl i))) (by simp [network]) (by simp [network])
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type] at h
  have hrow : ∀ k : E, P.f (some (some (.inl i))) (some (some (.inl k))) = 0 :=
    fun k => flow_zero x y c hx hy hc P _ _ rfl rfl
  have hrt : P.f (some (some (.inl i))) (some none) = 0 :=
    flow_zero x y c hx hy hc P _ _ rfl rfl
  simp only [hrow, hrt, Finset.sum_const_zero, zero_add] at h
  have hs := P.skew (some (some (.inl i))) none
  linarith

theorem flow_col_sum (P : Flow (network x y c hx hy hc)) (j : F) :
    (∑ i, P.f (some (some (.inl i))) (some (some (.inr j)))) =
      P.f (some (some (.inr j))) (some none) := by
  have h := P.conserved (some (some (.inr j))) (by simp [network]) (by simp [network])
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type] at h
  have hcol : ∀ k : F, P.f (some (some (.inr j))) (some (some (.inr k))) = 0 :=
    fun k => flow_zero x y c hx hy hc P _ _ rfl rfl
  have hcs : P.f (some (some (.inr j))) none = 0 :=
    flow_zero x y c hx hy hc P _ _ rfl rfl
  have hneg : (∑ i, P.f (some (some (.inr j))) (some (some (.inl i)))) =
      - ∑ i, P.f (some (some (.inl i))) (some (some (.inr j))) := by
    simp_rw [P.skew (some (some (.inr j)))]
    rw [Finset.sum_neg_distrib]
  simp only [hcol, hcs, Finset.sum_const_zero, zero_add, add_zero, hneg] at h
  linarith

theorem flow_total (P : Flow (network x y c hx hy hc)) :
    (∑ i, ∑ j, P.f (some (some (.inl i))) (some (some (.inr j)))) = P.value := by
  simp_rw [flow_row_sum x y c hx hy hc P]
  unfold Flow.value
  change _ = ∑ v, P.f none v
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type]
  have hss : P.f none none = 0 := flow_zero x y c hx hy hc P _ _ rfl rfl
  have hst : P.f none (some none) = 0 := flow_zero x y c hx hy hc P _ _ rfl rfl
  have hsc : ∀ j : F, P.f none (some (some (.inr j))) = 0 :=
    fun j => flow_zero x y c hx hy hc P _ _ rfl rfl
  simp only [hss, hst, hsc, Finset.sum_const_zero, zero_add, add_zero]

theorem cut_capacity (C : Cut (network x y c hx hy hc)) :
    C.capacity =
      (∑ i, if some (some (.inl i)) ∈ C.S then 0 else x i) +
      (∑ j, if some (some (.inr j)) ∈ C.S then y j else 0) +
      ∑ i, if some (some (.inl i)) ∈ C.S then
        ∑ j, if some (some (.inr j)) ∈ C.S then 0 else c i j else 0 := by
  have hs : (none : Node (E := E) (F := F)) ∈ C.S := C.hs
  have ht : (some none : Node (E := E) (F := F)) ∉ C.S := C.ht
  have hsum : ∀ (s : Finset (Node (E := E) (F := F))) (f : Node (E := E) (F := F) → ℝ),
      (∑ v ∈ s, f v) = ∑ v, if v ∈ s then f v else 0 := by
    intros; simp
  have hinner : ∀ u, (∑ v ∈ Finset.univ \ C.S, (network x y c hx hy hc).cap u v) =
      ∑ v, if v ∈ C.S then 0 else (network x y c hx hy hc).cap u v := by
    intro u
    rw [hsum]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ite_not]
  unfold Cut.capacity
  simp_rw [hinner]
  rw [hsum]
  simp only [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [hs, ht, ite_true, ite_false, network, capacity]
  simp only [ite_self, Finset.sum_const_zero, zero_add, add_zero]
  ring

include hx hy hc in
/-- The capacitated matrix exists whenever every bipartite cut has capacity at
least the requested total. No LP feasibility is assumed. -/
theorem exists_matrix_of_cuts (m : ℝ)
    (hcut : ∀ A : Finset E, ∀ B : Finset F,
      m ≤ (∑ i ∈ Aᶜ, x i) + (∑ j ∈ B, y j) +
        ∑ i ∈ A, ∑ j ∈ Bᶜ, c i j) :
    ∃ q : E → F → ℝ, (∀ i j, 0 ≤ q i j) ∧ (∀ i j, q i j ≤ c i j) ∧
      (∀ i, (∑ j, q i j) ≤ x i) ∧ (∀ j, (∑ i, q i j) ≤ y j) ∧
      m ≤ ∑ i, ∑ j, q i j := by
  obtain ⟨P, C, hPC⟩ := maxflow_eq_mincut (network x y c hx hy hc)
  refine ⟨fun i j => P.f (some (some (.inl i))) (some (some (.inr j))),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h := P.capacitated (some (some (.inr j))) (some (some (.inl i)))
    change P.f _ _ ≤ 0 at h
    have hs := P.skew (some (some (.inl i))) (some (some (.inr j)))
    linarith
  · intro i j
    exact P.capacitated _ _
  · intro i
    rw [flow_row_sum x y c hx hy hc P]
    exact P.capacitated _ _
  · intro j
    rw [flow_col_sum x y c hx hy hc P]
    exact P.capacitated _ _
  · rw [flow_total x y c hx hy hc P, hPC, cut_capacity]
    let A : Finset E := Finset.univ.filter (fun i => some (some (.inl i)) ∈ C.S)
    let B : Finset F := Finset.univ.filter (fun j => some (some (.inr j)) ∈ C.S)
    simpa only [A, B, Finset.compl_filter, Finset.sum_filter, ite_not] using hcut A B

/-- Every capacitated matrix obeys the cut inequalities. -/
theorem matrix_cut_bound (q : E → F → ℝ) (hq0 : ∀ i j, 0 ≤ q i j)
    (hqc : ∀ i j, q i j ≤ c i j) (hrow : ∀ i, (∑ j, q i j) ≤ x i)
    (hcol : ∀ j, (∑ i, q i j) ≤ y j) (A : Finset E) (B : Finset F) :
    (∑ i, ∑ j, q i j) ≤ (∑ i ∈ Aᶜ, x i) + (∑ j ∈ B, y j) +
      ∑ i ∈ A, ∑ j ∈ Bᶜ, c i j := by
  have hsplit : (∑ i, ∑ j, q i j) =
      (∑ i ∈ Aᶜ, ∑ j, q i j) + (∑ i ∈ A, ∑ j ∈ B, q i j) +
        ∑ i ∈ A, ∑ j ∈ Bᶜ, q i j := by
    rw [← Finset.sum_compl_add_sum A (fun i => ∑ j, q i j)]
    have hinner : ∀ i, (∑ j, q i j) =
        (∑ j ∈ B, q i j) + ∑ j ∈ Bᶜ, q i j :=
      fun i => (Finset.sum_add_sum_compl B (q i)).symm
    have hA : (∑ i ∈ A, ∑ j, q i j) =
        (∑ i ∈ A, ∑ j ∈ B, q i j) + ∑ i ∈ A, ∑ j ∈ Bᶜ, q i j := by
      calc
        _ = ∑ i ∈ A, ((∑ j ∈ B, q i j) + ∑ j ∈ Bᶜ, q i j) :=
          Finset.sum_congr rfl (fun i _ => hinner i)
        _ = _ := Finset.sum_add_distrib
    rw [hA]
    ring
  have h1 : (∑ i ∈ Aᶜ, ∑ j, q i j) ≤ ∑ i ∈ Aᶜ, x i :=
    Finset.sum_le_sum (fun i _ => hrow i)
  have h2 : (∑ i ∈ A, ∑ j ∈ B, q i j) ≤ ∑ j ∈ B, y j := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun i _ _ => hq0 i j)).trans (hcol j)
  have h3 : (∑ i ∈ A, ∑ j ∈ Bᶜ, q i j) ≤ ∑ i ∈ A, ∑ j ∈ Bᶜ, c i j :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hqc i j))
  rw [hsplit]
  linarith

include hx hy hc in
/-- Exact finite capacitated matrix criterion. -/
theorem exists_matrix_iff_cuts (m : ℝ) :
    (∃ q : E → F → ℝ, (∀ i j, 0 ≤ q i j) ∧ (∀ i j, q i j ≤ c i j) ∧
      (∀ i, (∑ j, q i j) ≤ x i) ∧ (∀ j, (∑ i, q i j) ≤ y j) ∧
      m ≤ ∑ i, ∑ j, q i j) ↔
    ∀ A : Finset E, ∀ B : Finset F,
      m ≤ (∑ i ∈ Aᶜ, x i) + (∑ j ∈ B, y j) +
        ∑ i ∈ A, ∑ j ∈ Bᶜ, c i j := by
  constructor
  · rintro ⟨q, hq0, hqc, hrow, hcol, hm⟩ A B
    exact hm.trans (matrix_cut_bound x y c q hq0 hqc hrow hcol A B)
  · exact exists_matrix_of_cuts x y c hx hy hc m

end

end UnifiedPSD.BipartiteCapacity
