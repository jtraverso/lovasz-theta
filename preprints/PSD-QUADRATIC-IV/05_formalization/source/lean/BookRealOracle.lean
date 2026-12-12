import BookElliptopeHull
import TriangleRealSupport

/-! The exact finite book support formula (3.3) for every real signed
objective on the actual graph, including the two residual coordinates. -/

open scoped BigOperators
namespace UnifiedPSD.BookRealOracle
open BookPairImages BookElliptopeHull BookGraphCoordinates BookGraphReduction
  BookRationalOracle BookPoisson BookEdges GraphAllocation GraphRationality
  TrianglePlanarHull

noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def labelWeight (a b : ι → ℝ) (c : ℝ) : BookEdge ι → ℝ
  | none => c
  | some (.inl k) => a k
  | some (.inr k) => b k

def graphWeight (a b : ι → ℝ) (c : ℝ) : (@bookGraph ι).edgeSet → ℝ :=
  fun e => labelWeight a b c (edgeEquiv.symm e)

def bookLinear (a b : ι → ℝ) (c : ℝ) : StrongDual ℝ (EdgeVector (ι := ι)) :=
  ∑ e : BookEdge ι, labelWeight a b c e • ContinuousLinearMap.proj e

omit [LinearOrder ι] in
theorem bookLinear_apply (a b : ι → ℝ) (c : ℝ) (z : EdgeVector (ι := ι)) :
    bookLinear a b c z =
      (∑ k, a k * z (some (.inl k))) + (∑ k, b k * z (some (.inr k))) + c * z none := by
  simp [bookLinear, Fintype.sum_option, Fintype.sum_sum_type, labelWeight]
  ring

omit [LinearOrder ι] in
theorem bookLinear_raw (a b : ι → ℝ) (c : ℝ) (R : Matrix (BookVertex ι) (BookVertex ι) ℝ) :
    bookLinear a b c (rawSquares R) = bookObjective a b c R := by
  rw [bookLinear_apply]
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem graphWeight_label (a b : ι → ℝ) (c : ℝ) (e : BookEdge ι) :
    graphWeight a b c (edgeLabel e) = labelWeight a b c e := by
  change labelWeight a b c (edgeEquiv.symm (edgeEquiv e)) = _
  rw [Equiv.symm_apply_apply]

omit [LinearOrder ι] in
theorem graph_objective (a b : ι → ℝ) (c : ℝ)
    (R : Matrix (BookVertex ι) (BookVertex ι) ℝ) (hR : SupportedCorrelation bookGraph R) :
    GraphRationality.objective bookGraph (graphWeight a b c) R = bookLinear a b c (rawSquares R) := by
  rw [objective_eq_bookObjective _ R hR, bookLinear_raw]
  simp only [graphWeight_label, labelWeight]

theorem sum_leaf_indicator (a : ι → ℝ) (i : Coordinate (ι := ι)) (r : ℝ) :
    (∑ k : ι, if Sum.inr k = i then a k * r else 0) = liftLeaf a i * r := by
  cases i with
  | inl j => simp [liftLeaf]
  | inr j => simp [liftLeaf]

theorem leaf_pair_sum (a : ι → ℝ) (i j : Coordinate (ι := ι)) (hij : i ≠ j) (r : ℝ) :
    (∑ k : ι, a k * (if Sum.inr k = i then (1 + r) / 2 else
      if Sum.inr k = j then (1 - r) / 2 else 0)) =
      liftLeaf a i * ((1 + r) / 2) + liftLeaf a j * ((1 - r) / 2) := by
  have he (k : ι) : a k * (if Sum.inr k = i then (1 + r) / 2 else
      if Sum.inr k = j then (1 - r) / 2 else 0) =
      (if Sum.inr k = i then a k * ((1 + r) / 2) else 0) +
      (if Sum.inr k = j then a k * ((1 - r) / 2) else 0) := by
    split_ifs <;> simp_all
  simp_rw [he]
  rw [Finset.sum_add_distrib, sum_leaf_indicator, sum_leaf_indicator]

theorem pair_score (a b : ι → ℝ) (c : ℝ) (P : Pair (ι := ι)) (p : Triple) :
    bookLinear a b c (pairImage P.val.1 P.val.2 p) =
      (liftLeaf a P.val.1 + liftLeaf a P.val.2 + liftLeaf b P.val.1 + liftLeaf b P.val.2 + c +
        TriangleRealSupport.score (liftLeaf a P.val.1 - liftLeaf a P.val.2)
          (liftLeaf b P.val.1 - liftLeaf b P.val.2) c p) / 2 := by
  rw [bookLinear_apply]
  simp only [pairImage]
  rw [leaf_pair_sum a _ _ (pair_ne P), leaf_pair_sum b _ _ (pair_ne P)]
  unfold TriangleRealSupport.score
  ring

def pairValue (a b : ι → ℝ) (c : ℝ) (P : Pair (ι := ι)) : ℝ :=
  (liftLeaf a P.val.1 + liftLeaf a P.val.2 + liftLeaf b P.val.1 + liftLeaf b P.val.2 + c +
    TriangleRealSupport.support (liftLeaf a P.val.1 - liftLeaf a P.val.2)
      (liftLeaf b P.val.1 - liftLeaf b P.val.2) c) / 2

theorem component_le_pairValue (a b : ι → ℝ) (c : ℝ) (P : Pair (ι := ι))
    (z : EdgeVector (ι := ι)) (hz : z ∈ component P) : bookLinear a b c z ≤ pairValue a b c P := by
  obtain ⟨p, hp, rfl⟩ := hz
  rw [pair_score]
  have he := TriangleRealSupport.score_le_support
    (liftLeaf a P.val.1 - liftLeaf a P.val.2) (liftLeaf b P.val.1 - liftLeaf b P.val.2) c p hp
  dsimp [pairValue]
  linarith

theorem pairValue_raw_attained (a b : ι → ℝ) (c : ℝ) (P : Pair (ι := ι)) :
    ∃ R : Matrix (BookVertex ι) (BookVertex ι) ℝ,
      SupportedCorrelation bookGraph R ∧
      GraphRationality.objective bookGraph (graphWeight a b c) R = pairValue a b c P := by
  obtain ⟨p, hp, he⟩ := TriangleRealSupport.planar_support_attained
    (liftLeaf a P.val.1 - liftLeaf a P.val.2) (liftLeaf b P.val.1 - liftLeaf b P.val.2) c
  obtain ⟨R, hR, hraw⟩ := planar_pairImage_raw P.val.1 P.val.2 (pair_ne P) p hp
  refine ⟨R, hR, ?_⟩
  rw [graph_objective a b c R hR, hraw, pair_score, he]
  rfl

theorem pairValue_le_phi (a b : ι → ℝ) (c : ℝ) (P : Pair (ι := ι)) :
    pairValue a b c P ≤ phi bookGraph (graphWeight a b c) := by
  obtain ⟨R, hR, he⟩ := pairValue_raw_attained a b c P
  rw [← he]
  exact objective_le_phi _ _ R hR

theorem optimal_pair (a b : ι → ℝ) (c : ℝ) :
    ∃ P : Pair (ι := ι), phi bookGraph (graphWeight a b c) = pairValue a b c P := by
  obtain ⟨R, hR, he⟩ := phi_attained bookGraph (graphWeight a b c)
  obtain ⟨P, z, hz, hdom⟩ := exists_dominating_component (bookLinear a b c) R hR
  refine ⟨P, le_antisymm ?_ (pairValue_le_phi a b c P)⟩
  rw [← he, graph_objective a b c R hR]
  exact hdom.trans (component_le_pairValue a b c P z hz)

/-- Equation (3.3) on the actual supported PSD domain, for arbitrary real
coefficients. The preceding theorem states attainment by a coordinate pair. -/
theorem real_book_formula (a b : ι → ℝ) (c : ℝ) :
    phi bookGraph (graphWeight a b c) = sSup (Set.range (pairValue a b c)) := by
  obtain ⟨P, he⟩ := optimal_pair a b c
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨P, he.symm⟩, by rintro z ⟨Q, rfl⟩; exact pairValue_le_phi a b c Q⟩

end
end UnifiedPSD.BookRealOracle
