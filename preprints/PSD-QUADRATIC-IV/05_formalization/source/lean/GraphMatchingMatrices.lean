import BinaryOptionalEncoding
import SortedGraphMatching
import BookPaddedWeights
import TriangleFreeConcreteOutput
import GraphResidualConnectivity


/-! # Canonical matrix interfaces for actual graph matching

These equalities connect the symmetric matrix words to sorted-edge input,
and the returned zero-one matrix to one actual graph matching.
-/

namespace UnifiedPSD.GraphMatchingMatrices
open scoped BigOperators
open OAI.BinaryMatching BinaryOptionalEncoding SortedGraphMatching
open GraphPairCapacity MatchingStateReduction GraphReciprocal
open TriangleFreeConcreteOutput GraphBlockGraphs

attribute [local irreducible] decodeState decodeEdges squaredMatrixOf

variable {n : ℕ}

theorem pairMatrix_eq (w : Pair n → ℚ) (A : Fin n → Fin n → ℚ)
    (hsym : ∀ i j,A i j=A j i) (hdiag : ∀ i,A i i=0)
    (hedge : ∀ e,w e=A e.val.1 e.val.2) : pairMatrix w = A := by
  funext i j
  by_cases hij : i < j
  · simp only [pairMatrix,dite_eq_left hij]
    exact hedge ⟨(i,j),hij⟩
  · by_cases hji : j < i
    · simp only [pairMatrix,dite_eq_right hij,dite_eq_left hji]
      exact (hedge ⟨(j,i),hji⟩).trans (hsym j i)
    · have he : i=j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rw [pairMatrix_diag,hdiag]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem maskMatrix_inputEdges (S : Finset (Fin n)) :
    maskMatrix (inputEdges G S) = GraphResidualConnectivity.capacity (blockGraph G S) := by
  apply pairMatrix_eq
  · intro i j
    simp only [GraphResidualConnectivity.capacity,SimpleGraph.adj_comm]
  · intro i
    simp only [GraphResidualConnectivity.capacity,SimpleGraph.irrefl,ite_false]
  · intro e
    simp only [inputEdges,Finset.mem_filter,Finset.mem_univ,true_and,
      GraphResidualConnectivity.capacity,blockGraph]
    rfl

def chargedMatrix (w : G.edgeSet → ℚ) (d : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun u v => if h : G.Adj u v then w ⟨s(u,v),G.mem_edgeSet.mpr h⟩+d u+d v else 0

theorem chargedMatrix_symm (w : G.edgeSet → ℚ) (d : Fin n → ℚ) (u v : Fin n) :
    chargedMatrix G w d u v = chargedMatrix G w d v u := by
  by_cases h : G.Adj u v
  · have hv := h.symm
    simp only [chargedMatrix,dite_eq_left h,dite_eq_left hv]
    have he : (⟨s(u,v),G.mem_edgeSet.mpr h⟩ : G.edgeSet) = ⟨s(v,u),G.mem_edgeSet.mpr hv⟩ :=
      Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))
    rw [he]
    ring
  · have hv : ¬G.Adj v u := fun hh => h hh.symm
    simp only [chargedMatrix,dite_eq_right h,dite_eq_right hv]

theorem pairMatrix_sortedWeight (w : G.edgeSet → ℚ) (d : Fin n → ℚ) :
    pairMatrix (sortedWeight G w d) = chargedMatrix G w d := by
  apply pairMatrix_eq
  · exact chargedMatrix_symm G w d
  · intro i
    simp only [chargedMatrix,SimpleGraph.irrefl,dite_false]
  · intro e
    rfl

theorem chargedMatrix_zero (w : G.edgeSet → ℚ) :
    chargedMatrix G w (fun _ => 0) = BookPaddedWeights.edgeWeight G w := by
  funext u v
  simp only [chargedMatrix,BookPaddedWeights.edgeWeight,add_zero]

theorem edge_mem_decoded (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) (hm : SortedMatchingDoubling.IsMatching M)
    (e : Pair n) (ha : G.Adj e.val.1 e.val.2) :
    edgeAt G e ha ∈ (decodeState G S M hM hm).val ↔ e ∈ M := by
  simp only [decodeState,decodeEdges,Finset.mem_map]
  constructor
  · rintro ⟨f,_,he⟩
    have hef : f.val=e := pairSym_injective (congrArg Subtype.val he)
    exact hef ▸ f.property
  · intro he
    exact ⟨⟨e,he⟩,by simp,rfl⟩

def pairVertices (M : Finset (Pair n)) : Finset (Fin n) :=
  M.biUnion (fun e => {e.val.1,e.val.2})

theorem endpoints_decoded (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) (hm : SortedMatchingDoubling.IsMatching M) :
    endpoints G (decodeState G S M hM hm) = pairVertices M := by
  ext v
  simp only [endpoints,decodeState,decodeEdges,pairVertices,Finset.mem_biUnion,Finset.mem_map]
  constructor
  · rintro ⟨e,⟨f,_,rfl⟩,hv⟩
    exact ⟨f.val,f.property,by simpa only [decodeEmbedding,edgeAt,pairSym,
      Function.Embedding.coeFn_mk,Sym2.toFinset_mk_eq] using hv⟩
  · rintro ⟨e,he,hv⟩
    refine ⟨decodeEmbedding G S M hM ⟨e,he⟩,⟨⟨e,he⟩,by simp,rfl⟩,?_⟩
    simpa only [decodeEmbedding,edgeAt,pairSym,Function.Embedding.coeFn_mk,
      Sym2.toFinset_mk_eq] using hv

omit [DecidableRel G.Adj] in
open Classical in
theorem rowSupport_maskMatrix (M : Finset (Pair n)) :
    Finset.univ.filter (fun i => ∃ j,1 ≤ maskMatrix M i j) = pairVertices M := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,pairVertices,Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj⟩
    by_cases hij : i < j
    · have he : (⟨(i,j),hij⟩ : Pair n) ∈ M := by
        by_contra hh
        rw [maskMatrix_at M ⟨(i,j),hij⟩,ite_eq_right hh] at hj
        norm_num at hj
      exact ⟨⟨(i,j),hij⟩,he,by simp⟩
    · by_cases hji : j < i
      · have he : (⟨(j,i),hji⟩ : Pair n) ∈ M := by
          by_contra hh
          rw [maskMatrix,pairMatrix_symm,← maskMatrix,maskMatrix_at M ⟨(j,i),hji⟩,
            ite_eq_right hh] at hj
          norm_num at hj
        exact ⟨⟨(j,i),hji⟩,he,by simp⟩
      · have he : i=j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
        subst j
        rw [maskMatrix,pairMatrix_diag] at hj
        norm_num at hj
  · rintro ⟨e,he,hi⟩
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      refine ⟨e.val.2,?_⟩
      simp only [maskMatrix_at,ite_eq_left he,le_refl]
    · have hi := Finset.mem_singleton.mp hi
      subst i
      refine ⟨e.val.1,?_⟩
      rw [maskMatrix,pairMatrix_symm,← maskMatrix,maskMatrix_at]
      simp only [ite_eq_left he,le_refl]

def incidenceLift (C : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun u v => if u=v then 1 else C u v

theorem incidenceLift_decoded (S : Finset (Fin n)) (M : Finset (Pair n))
    (hM : M ⊆ inputEdges G S) (hm : SortedMatchingDoubling.IsMatching M) :
    incidenceLift (maskMatrix M) = squaredMatrixOf G (decodeState G S M hM hm) := by
  have hat (e : Pair n) :
      squaredMatrixOf G (decodeState G S M hM hm) e.val.1 e.val.2 = if e∈M then 1 else 0 := by
    have hne := ne_of_lt e.property
    by_cases ha : G.Adj e.val.1 e.val.2
    · simp only [squaredMatrixOf,ite_eq_right hne,dite_eq_left ha]
      change (if edgeAt G e ha ∈ (decodeState G S M hM hm).val then 1 else 0) = _
      simp only [edge_mem_decoded G S M hM hm e ha]
    · have he : e∉M := fun he => ha (Finset.mem_filter.mp (hM he)).2.1
      simp only [squaredMatrixOf,ite_eq_right hne,dite_eq_right ha,ite_eq_right he]
  obtain ⟨R,hR,hQ,_⟩ := matching_realized G (decodeState G S M hM hm) S
    (decoded_endpoints G S M hM hm)
  have hsym (u v : Fin n) : squaredMatrixOf G (decodeState G S M hM hm) u v =
      squaredMatrixOf G (decodeState G S M hM hm) v u := by
    apply Rat.cast_injective (α := ℝ)
    rw [← hQ,← hQ,GraphReciprocal.supported_symmetric (blockGraph G S) R hR u v]
  funext u v
  by_cases huv : u=v
  · subst v
    simp only [incidenceLift,squaredMatrixOf,ite_true]
  · rw [incidenceLift,ite_eq_right huv]
    by_cases hlt : u < v
    · exact (maskMatrix_at M ⟨(u,v),hlt⟩).trans (hat ⟨(u,v),hlt⟩).symm
    · have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm huv)
      rw [maskMatrix,pairMatrix_symm,← maskMatrix,hsym u v]
      exact (maskMatrix_at M ⟨(v,u),hgt⟩).trans (hat ⟨(v,u),hgt⟩).symm

end UnifiedPSD.GraphMatchingMatrices
