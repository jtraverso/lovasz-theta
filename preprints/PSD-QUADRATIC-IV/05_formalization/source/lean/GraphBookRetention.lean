import BookEdges
import GraphPoweredRetention

/-! Exact graph-level retention constants for books and bridges (Proposition 4.1). -/

open scoped BigOperators

namespace UnifiedPSD.GraphBookRetention

open BookGraphCoordinates BookPoisson BookEdges GraphAllocation GraphReciprocal
  GraphTriangle GraphPoweredRetention GraphPairCapacity GeneralPairCapacity PoissonRankTwo
  DiagonalCouplingSupport

noncomputable section

section Singletons

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def singleMatching : Option G.edgeSet → MatchingState G
  | none => ⟨∅, by simp [IsMatching]⟩
  | some e => ⟨{e}, by simp [IsMatching]⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem singleMatching_state (ω : Option G.edgeSet) :
    (singleMatching G ω).val = singleState ω := by cases ω <;> rfl

/-- A total marginal mass at most one gives an actual graph matching law. -/
theorem poisson_of_total_mass (z : G.edgeSet → ℝ) (hz : ∀ e, 0 ≤ z e)
    (hs : ∑ e, z e ≤ 1) : PoissonAdmissible G z :=
  ⟨pushforwardLaw singleState (fun s : MatchingState G => s.val)
    (singleMatching G) (singleMatching_state G) z (lawOfTotalMass z hz hs)⟩


theorem kappa_of_at_most_one_edge (hE : Fintype.card G.edgeSet ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) : kappa G r = 1 := by
  rw [kappa_eq_one_iff]
  intro R hR
  apply poisson_of_total_mass
  · intro e
    exact Real.rpow_nonneg (abs_nonneg _) _
  · calc
      (∑ e, poweredEdge G R r e) ≤ ∑ _e : G.edgeSet, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        exact Real.rpow_le_one (abs_nonneg _)
          (supported_entry_abs_le_one G R hR _ _) hr
      _ = Fintype.card G.edgeSet := by simp
      _ ≤ 1 := by exact_mod_cast hE

/-- In particular the usual complete graph on two vertices is a bridge. -/
theorem kappa_K2 (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin 2)) r = 1 := by
  exact kappa_of_at_most_one_edge _ (by decide) r hr

end Singletons

section Books

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem square_total_le_three (R : Matrix (BookVertex ι) (BookVertex ι) ℝ)
    (hR : SupportedCorrelation bookGraph R) :
    (∑ e : (@bookGraph ι).edgeSet,
      (R (edgeLeft bookGraph e) (edgeRight bookGraph e)) ^ 2) ≤ 3 := by
  obtain ⟨u, v, hu, hv, _, ha, hb⟩ := coordinates_of_supported R hR
  have hsu : (∑ i, (u (.inr i)) ^ 2) ≤ 1 := by
    simp only [normSq, Fintype.sum_sum_type, Fintype.sum_bool] at hu
    nlinarith [sq_nonneg (u (.inl true)), sq_nonneg (u (.inl false))]
  have hsv : (∑ i, (v (.inr i)) ^ 2) ≤ 1 := by
    simp only [normSq, Fintype.sum_sum_type, Fintype.sum_bool] at hv
    nlinarith [sq_nonneg (v (.inl true)), sq_nonneg (v (.inl false))]
  have hc := supported_entry_abs_le_one bookGraph R hR firstHub secondHub
  have hc' : (R firstHub secondHub) ^ 2 ≤ 1 := by
    have := abs_le.mp hc
    nlinarith
  rw [sum_edges]
  simp only [edge_value R hR, ha, hb]
  linarith

theorem power_total_le_three (R : Matrix (BookVertex ι) (BookVertex ι) ℝ)
    (hR : SupportedCorrelation bookGraph R) (r : ℝ) (hr : 2 ≤ r) :
    (∑ e : (@bookGraph ι).edgeSet, poweredEdge bookGraph R r e) ≤ 3 := by
  refine (Finset.sum_le_sum (fun e _ => ?_)).trans (square_total_le_three R hR)
  have h := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (R (edgeLeft bookGraph e) (edgeRight bookGraph e)))
    (supported_entry_abs_le_one bookGraph R hR _ _) (show (0 : ℝ) ≤ 2 by norm_num) hr
  simpa [poweredEdge, Real.rpow_two, sq_abs] using h

theorem one_third_admissible (R : Matrix (BookVertex ι) (BookVertex ι) ℝ)
    (hR : SupportedCorrelation bookGraph R) (r : ℝ) (hr : 2 ≤ r) :
    PoissonAdmissible bookGraph (fun e => (1 / 3 : ℝ) * poweredEdge bookGraph R r e) := by
  apply poisson_of_total_mass
  · intro e
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [← Finset.mul_sum]
    linarith [power_total_le_three R hR r hr]

/-- Exact constant for every nonempty finite family of leaves. -/
theorem kappa_book (r : ℝ) (hr : 2 ≤ r) [Nonempty ι] :
    kappa (@bookGraph ι) r = 1 / 3 := by
  apply le_antisymm
  · obtain ⟨i⟩ := ‹Nonempty ι›
    apply triangle_retention_obstruction bookGraph
      (a := firstHub) (b := secondHub) (c := Sum.inr i)
      (by change false ≠ true; decide) (by trivial) (by trivial) r
    exact (le_kappa_iff bookGraph r _ (kappa_nonneg bookGraph r)
      (kappa_le_one bookGraph r)).mp le_rfl
  · exact (le_kappa_iff bookGraph r (1 / 3) (by norm_num) (by norm_num)).mpr
      (fun R hR => one_third_admissible R hR r hr)

/-- With no leaves the book is a single edge, whose retention is one. -/
theorem kappa_book_no_leaves (r : ℝ) (hr : 0 ≤ r) [IsEmpty ι] :
    kappa (@bookGraph ι) r = 1 := by
  rw [kappa_eq_one_iff]
  intro R hR
  apply poisson_of_total_mass
  · intro e
    exact Real.rpow_nonneg (abs_nonneg _) _
  · rw [sum_edges]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    unfold poweredEdge
    rw [edge_value R hR]
    exact Real.rpow_le_one (abs_nonneg _) (supported_entry_abs_le_one bookGraph R hR _ _) hr

end Books

end

end UnifiedPSD.GraphBookRetention
