import BookGraphReduction
import BookEdges
import RationalDiagonalMaximum
import GraphRationality

/-!
# Rational optimization on actual sparse PSD book matrices

This module connects the full matrix domain, the two-coordinate global
maximum, and the realized rational triangle oracle.  In addition to the
rational support value it supplies a supported correlation matrix whose
squared edge vector is rational and attains the value.
-/

open scoped BigOperators

namespace UnifiedPSD.BookRationalOracle

open GraphAllocation BookGraphCoordinates BookGraphReduction BookEdges BookPoisson
  RationalDiagonalMaximum DiagonalCouplingSupport

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def liftLeafRat (a : ι → ℚ) : BookVertex ι → ℚ
  | .inl _ => 0
  | .inr i => a i

omit [Fintype ι] [DecidableEq ι] in
theorem cast_liftLeafRat (a : ι → ℚ) :
    (fun k => (liftLeafRat a k : ℝ)) = liftLeaf (fun i => (a i : ℝ)) := by
  funext k
  cases k <;> simp [liftLeafRat, liftLeaf]

def rawSquares (R : Matrix (BookVertex ι) (BookVertex ι) ℝ) : BookEdge ι → ℝ
  | none => (R firstHub secondHub) ^ 2
  | some (.inl i) => (R firstHub (.inr i)) ^ 2
  | some (.inr i) => (R secondHub (.inr i)) ^ 2

theorem exists_rational_book_maximum (a b : ι → ℚ) (c : ℚ) :
    ∃ R : Matrix (BookVertex ι) (BookVertex ι) ℝ,
      SupportedCorrelation bookGraph R ∧
      ∃ z : BookEdge ι → ℚ, ∃ q : ℚ,
        (∀ e, rawSquares R e = (z e : ℝ)) ∧
        bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c R = (q : ℝ) ∧
        ∀ T : Matrix (BookVertex ι) (BookVertex ι) ℝ,
          SupportedCorrelation bookGraph T →
          bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c T ≤ (q : ℝ) := by
  obtain ⟨w⟩ := exists_rational_maximum (liftLeafRat a) (liftLeafRat b) c
    (by simp [BookVertex])
  let z : BookEdge ι → ℚ
    | none => w.couplingSquare
    | some (.inl i) => w.uSquares (.inr i)
    | some (.inr i) => w.vSquares (.inr i)
  refine ⟨coordinateMatrix w.u w.v, coordinateMatrix_supported _ _ w.u_unit w.v_unit,
    z, w.value, ?_, ?_, ?_⟩
  · intro e
    cases e with
    | none =>
      change (coordinateMatrix w.u w.v firstHub secondHub) ^ 2 = (w.couplingSquare : ℝ)
      rw [coordinateMatrix_hubs]
      simpa [coupling] using w.coupling_sq
    | some e => cases e with
      | inl i => simpa [rawSquares, z, coordinateMatrix_first_leaf] using w.u_sq (.inr i)
      | inr i => simpa [rawSquares, z, coordinateMatrix_second_leaf] using w.v_sq (.inr i)
  · rw [coordinate_objective]
    simpa only [cast_liftLeafRat] using w.attained
  · intro T hT
    obtain ⟨u, v, hu, hv, hvalue⟩ := coordinates_preserve_objective
      (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c T hT
    rw [hvalue]
    simpa only [cast_liftLeafRat] using w.maximal u v hu hv

omit [DecidableEq ι] in
theorem objective_eq_bookObjective (w : (@bookGraph ι).edgeSet → ℝ)
    (R : Matrix (BookVertex ι) (BookVertex ι) ℝ)
    (hR : SupportedCorrelation bookGraph R) :
    GraphRationality.objective bookGraph w R =
      bookObjective (fun i => w (edgeLabel (some (.inl i))))
        (fun i => w (edgeLabel (some (.inr i)))) (w (edgeLabel none)) R := by
  unfold GraphRationality.objective
  change (∑ e, w e * (R (GraphReciprocal.edgeLeft bookGraph e)
    (GraphReciprocal.edgeRight bookGraph e)) ^ 2) = _
  rw [sum_edges]
  simp only [edge_value R hR, bookObjective]
  ring

/-- The exact graph support value is rational and attained by a rational
squared edge vector in the raw PSD image. -/
theorem rational_graph_maximum (w : (@bookGraph ι).edgeSet → ℚ) :
    ∃ R : Matrix (BookVertex ι) (BookVertex ι) ℝ,
      SupportedCorrelation bookGraph R ∧
      ∃ z : (@bookGraph ι).edgeSet → ℚ, ∃ q : ℚ,
        (∀ e, (R (GraphReciprocal.edgeLeft bookGraph e)
          (GraphReciprocal.edgeRight bookGraph e)) ^ 2 = (z e : ℝ)) ∧
        GraphRationality.objective bookGraph (fun e => (w e : ℝ)) R = (q : ℝ) ∧
        GraphRationality.phi bookGraph (fun e => (w e : ℝ)) = (q : ℝ) := by
  obtain ⟨R, hR, z, q, hz, hvalue, hmax⟩ := exists_rational_book_maximum
    (fun i => w (edgeLabel (some (.inl i))))
    (fun i => w (edgeLabel (some (.inr i)))) (w (edgeLabel none))
  refine ⟨R, hR, fun e => z (edgeEquiv.symm e), q, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
    change (R (GraphReciprocal.edgeLeft bookGraph (edgeLabel i))
      (GraphReciprocal.edgeRight bookGraph (edgeLabel i))) ^ 2 =
        (z (edgeEquiv.symm (edgeEquiv i)) : ℝ)
    rw [edgeEquiv.symm_apply_apply, edge_value R hR]
    cases i with
    | none => exact hz none
    | some i => cases i with
      | inl j => exact hz (some (.inl j))
      | inr j => exact hz (some (.inr j))
  · rw [objective_eq_bookObjective _ R hR]
    exact hvalue
  · calc
      GraphRationality.phi bookGraph (fun e => (w e : ℝ)) =
          GraphRationality.objective bookGraph (fun e => (w e : ℝ)) R := by
        apply GraphRationality.phi_eq_of_maximizer bookGraph _ R hR
        intro T hT
        rw [objective_eq_bookObjective _ T hT, objective_eq_bookObjective _ R hR, hvalue]
        exact hmax T hT
      _ = (q : ℝ) := by rw [objective_eq_bookObjective _ R hR]; exact hvalue

/-- Universal rationality is a theorem about all rational edge weights on
the actual book graph, with no optimizer hypothesis. -/
theorem universallyRational_book : GraphRationality.UniversallyRational (@bookGraph ι) := by
  intro w
  obtain ⟨_, _, _, q, _, _, hq⟩ := rational_graph_maximum w
  exact ⟨q, hq⟩

end

end UnifiedPSD.BookRationalOracle
