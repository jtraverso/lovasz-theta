import SortedGraphMatching
import GraphMatchingStateBridge
import TriangleFreeSelectedReduction

/-! # Concrete rational squared output of the matching oracle

The executable returns the incidence matrix of the computed matching.
Its supported correlation realization is used only in the proof.
-/

open scoped BigOperators

namespace UnifiedPSD.TriangleFreeConcreteOutput

open GraphPairCapacity GraphAllocation GraphRationality GraphReciprocal
open GraphMatchingPolytopeBridge GraphTriangleFreeOracle MatchingStateReduction
open GraphBlockGraphs GraphSelectedValue

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def state (w : G.edgeSet → ℚ) (S : Finset (Fin n)) : MatchingState G :=
  SortedGraphMatching.recoverState G w (fun _ => 0) S

def value (w : G.edgeSet → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ e ∈ (state G w S).val,w e

def squaredMatrixOf (M : MatchingState G) : Matrix (Fin n) (Fin n) ℚ := fun u v =>
  if u = v then 1 else
    if h : G.Adj u v then
      if (⟨s(u,v),G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∈ M.val then 1 else 0
    else 0

def squaredMatrix (w : G.edgeSet → ℚ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℚ := squaredMatrixOf G (state G w S)

omit [DecidableRel G.Adj] in
theorem squaredVector_mk (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : SupportedCorrelation G R) {u v : Fin n} (ha : G.Adj u v) :
    squaredVector G R ⟨s(u,v),G.mem_edgeSet.mpr ha⟩ = R u v ^ 2 := by
  let e : G.edgeSet := ⟨s(u,v),G.mem_edgeSet.mpr ha⟩
  have he : s(edgeLeft G e,edgeRight G e) = s(u,v) := edge_rep G e
  rcases Sym2.eq_iff.mp he with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · change R (edgeLeft G e) (edgeRight G e) ^ 2 = _
    rw [hl,hr]
  · change R (edgeLeft G e) (edgeRight G e) ^ 2 = _
    rw [hl,hr,supported_symmetric G R hR v u]

theorem matching_realized (M : MatchingState G) (S : Finset (Fin n))
    (hMS : endpoints G M ⊆ S) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      SupportedCorrelation (blockGraph G S) R ∧
      (∀ u v,R u v ^ 2 = (squaredMatrixOf G M u v : ℝ)) ∧
      incidence G M = squaredVector G R := by
  have hm : incidence G M ∈ rawImage G := by
    rw [rawImage_eq_paperII]
    exact PSDEdmonds.matchingVectors_subset_psdSquares G
      (incidence_mem_matchingVectors G M)
  obtain ⟨R,hR,he⟩ := hm
  have hsq (u v : Fin n) : R u v ^ 2 = (squaredMatrixOf G M u v : ℝ) := by
    by_cases huv : u = v
    · subst v
      simp [squaredMatrixOf,hR.2.1]
    · by_cases ha : G.Adj u v
      · have h := congrFun he ⟨s(u,v),G.mem_edgeSet.mpr ha⟩
        rw [squaredVector_mk G R hR ha] at h
        simp only [incidence] at h
        rw [← h]
        simp only [squaredMatrixOf,huv,ha,ite_false,dite_true]
        split_ifs <;> norm_num
      · simp [squaredMatrixOf,huv,ha,hR.2.2 u v huv ha]
  refine ⟨R,⟨hR.1,hR.2.1,?_⟩,hsq,he⟩
  intro u v huv hnot
  by_cases ha : G.Adj u v
  · have hmem : (⟨s(u,v),G.mem_edgeSet.mpr ha⟩ : G.edgeSet) ∉ M.val := by
      intro hm
      have hu : u ∈ endpoints G M := Finset.mem_biUnion.mpr
        ⟨⟨s(u,v),G.mem_edgeSet.mpr ha⟩,hm,by simp⟩
      have hv : v ∈ endpoints G M := Finset.mem_biUnion.mpr
        ⟨⟨s(u,v),G.mem_edgeSet.mpr ha⟩,hm,by simp⟩
      exact hnot ⟨ha,hMS hu,hMS hv⟩
    have hz := hsq u v
    simp only [squaredMatrixOf,huv,ha,hmem,ite_false,dite_true,Rat.cast_zero] at hz
    exact sq_eq_zero_iff.mp hz
  · exact hR.2.2 u v huv ha

theorem localOutput_correct (w : G.edgeSet → ℚ) (S : Finset (Fin n)) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      SupportedCorrelation (blockGraph G S) R ∧
      (∀ u v,R u v ^ 2 = (squaredMatrix G w S u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R = (value G w S : ℝ) := by
  obtain ⟨R,hR,hz,he⟩ := matching_realized G (state G w S) S
    (SortedGraphMatching.recoverState_endpoints G w (fun _ => 0) S)
  refine ⟨R,hR,hz,?_⟩
  change PSDEdmonds.weightValue G (fun e => (w e : ℝ)) (squaredVector G R) = _
  rw [← he,TriangleFreeSelectedReduction.incidence_weightValue]
  simp only [matchingValue,value]
  push_cast
  rfl

theorem value_eq_selectedValue (w : G.edgeSet → ℚ) {B : Finset (Fin n)}
    (hB : (blockGraph G B).CliqueFree 3) (S : Finset (Fin n)) (hSB : S ⊆ B) :
    (value G w S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S := by
  rw [TriangleFreeFastMessages.selectedValue_cast_matching G w hB hSB]
  apply congrArg (fun q : ℚ => (q : ℝ))
  have hw : modifiedWeight G w (fun _ => 0) = w := by
    funext e
    simp [modifiedWeight]
  have h := SortedGraphMatching.recoverState_score G w (fun _ => 0) S
  rw [hw] at h
  exact h

end UnifiedPSD.TriangleFreeConcreteOutput
