import LocalClockRates
import GraphReciprocal

/-! # The local exponential race rate is the sum of endpoint degrees minus one edge -/

open scoped BigOperators

namespace UnifiedPSD.LocalClockDegree

open GraphPairCapacity GraphLocalClockState LocalClockRates GraphPoissonAllocation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def weightedDegree (x : G.edgeSet → ℝ) (v : V) : ℝ :=
  ∑ e, if v ∈ e.val.toFinset then x e else 0

omit [Fintype V] [DecidableRel G.Adj] in
theorem conflict_iff_endpoints (e f : G.edgeSet) :
    Conflict G e f ↔ e ≠ f ∧
      (edgeLeft G e ∈ f.val.toFinset ∨ edgeRight G e ∈ f.val.toFinset) := by
  simp only [Conflict, EdgeCompatible, edge_toFinset G e,
    Finset.disjoint_insert_left, Finset.disjoint_singleton_left, not_and_or, not_not]

omit [Fintype V] [DecidableRel G.Adj] in
theorem eq_of_both_endpoints (e f : G.edgeSet)
    (hl : edgeLeft G e ∈ f.val.toFinset) (hr : edgeRight G e ∈ f.val.toFinset) : f = e := by
  apply Subtype.ext
  exact ((Sym2.mem_and_mem_iff (edge_ne G e)).mp
    ⟨Sym2.mem_toFinset.mp hl, Sym2.mem_toFinset.mp hr⟩).trans (edge_rep G e)

theorem endpoint_degree_sum (x : G.edgeSet → ℝ) (e : G.edgeSet) :
    weightedDegree G x (edgeLeft G e) + weightedDegree G x (edgeRight G e) =
      2 * x e + conflictRate G x e := by
  unfold weightedDegree
  rw [← Finset.sum_add_distrib]
  have ht (f : G.edgeSet) :
      (if edgeLeft G e ∈ f.val.toFinset then x f else 0) +
        (if edgeRight G e ∈ f.val.toFinset then x f else 0) =
      (if f = e then 2 * x e else 0) + (if Conflict G e f then x f else 0) := by
    by_cases hfe : f = e
    · subst f
      simp [edge_toFinset, Conflict]
      ring
    · have hef : e ≠ f := Ne.symm hfe
      by_cases hl : edgeLeft G e ∈ f.val.toFinset
      · have hr : edgeRight G e ∉ f.val.toFinset := fun hr => hfe (eq_of_both_endpoints G e f hl hr)
        have hc := (conflict_iff_endpoints G e f).mpr ⟨hef, Or.inl hl⟩
        simp [hfe, hl, hr, hc]
      · by_cases hr : edgeRight G e ∈ f.val.toFinset
        · have hc := (conflict_iff_endpoints G e f).mpr ⟨hef, Or.inr hr⟩
          simp [hfe, hl, hr, hc]
        · have hc : ¬ Conflict G e f := by
            rw [conflict_iff_endpoints]
            simp [hl, hr]
          simp [hfe, hl, hr, hc]
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [conflictRate, conflicts, Finset.sum_filter]

theorem raceRate_eq_endpoint_degrees (x : G.edgeSet → ℝ) (e : G.edgeSet) :
    raceRate G x e =
      weightedDegree G x (edgeLeft G e) + weightedDegree G x (edgeRight G e) - x e := by
  rw [endpoint_degree_sum, raceRate]
  ring

theorem edge_le_weightedDegree (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) (e : G.edgeSet) :
    x e ≤ weightedDegree G x (edgeLeft G e) := by
  have hh := Finset.single_le_sum
    (f := fun f : G.edgeSet => if edgeLeft G e ∈ f.val.toFinset then x f else 0)
    (s := Finset.univ) (fun f _ => by split_ifs; exact hx f; exact le_rfl) (Finset.mem_univ e)
  simpa [weightedDegree, edge_toFinset G e] using hh

theorem raceRate_pos_of_rate_pos (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (e : G.edgeSet) (he : 0 < x e) : 0 < raceRate G x e :=
  add_pos_of_nonneg_of_pos (conflictRate_nonneg G x hx e) he

theorem raceRate_le_two_sub (x : G.edgeSet → ℝ)
    (hb : ∀ v, weightedDegree G x v ≤ 1) (e : G.edgeSet) :
    raceRate G x e ≤ 2 - x e := by
  rw [raceRate_eq_endpoint_degrees]
  linarith [hb (edgeLeft G e), hb (edgeRight G e)]

theorem marginal_ge_budget_ratio (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hb : ∀ v, weightedDegree G x v ≤ 1) (e : G.edgeSet) :
    x e / (2 - x e) ≤ raceMarginal G x e := by
  by_cases he : x e = 0
  · simp [raceMarginal, he]
  · have hpos : 0 < x e := lt_of_le_of_ne (hx e) (Ne.symm he)
    exact div_le_div_of_nonneg_left (hx e) (raceRate_pos_of_rate_pos G x hx e hpos)
      (raceRate_le_two_sub G x hb e)

end

end UnifiedPSD.LocalClockDegree
