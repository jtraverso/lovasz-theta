module

public import ThetaSDP.SplitCompletion

/-! Consequences of the clique completion theorem for the robust
unit box and the split partition. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every split partition gives the simplicial elimination property. -/
theorem split_simplicialElimination (G : SimpleGraph V) (K : Finset V)
    (hK : ∀ i∈K,∀ j∈K,i≠j → G.Adj i j)
    (hI : ∀ i j,i∉K → j∉K → ¬G.Adj i j) :
    HasSimplicialElimination G := by
  classical
  intro U hU
  by_cases h : U ⊆ K
  · obtain ⟨v,hv⟩ := hU
    exact ⟨v,hv,fun i hi j hj _ _ hij => hK i (h hi) j (h hj) hij⟩
  · obtain ⟨v,hv,hvK⟩ := Finset.not_subset.mp h
    refine ⟨v,hv,?_⟩
    intro i hi j hj hvi hvj hij
    have hiK : i∈K := by by_contra hn; exact hI v i hvK hn hvi
    have hjK : j∈K := by by_contra hn; exact hI v j hvK hn hvj
    exact hK i hiK j hjK hij

/-- On an elimination graph, adaptive and common diagonal feasibility
are equivalent at every strictly positive trace budget. -/
theorem elimination_reserved_iff_adaptive [Nonempty V] (G : SimpleGraph V)
    (hG : HasSimplicialElimination G) (B : ℝ) (hB : 0<B) :
    (∃ d : V → ℝ,(∑ i,d i)=B ∧
      ∀ T : Matrix V V ℝ,T.IsHermitian →
        (∀ i j,G.Adj i j → |T i j|≤1) →
        ∃ X : Matrix V V ℝ,X.PosSemidef ∧ (∀ i,X i i=d i) ∧
          ∀ i j,G.Adj i j → X i j=T i j) ↔
    (∀ T : Matrix V V ℝ,T.IsHermitian →
      (∀ i j,G.Adj i j → |T i j|≤1) →
      ∃ X : Matrix V V ℝ,X.PosSemidef ∧ X.trace=B ∧
        ∀ i j,G.Adj i j → X i j=T i j) := by
  constructor
  · rintro ⟨d,hd,h⟩ T hT ht
    obtain ⟨X,hX,hXd,hXe⟩ := h T hT ht
    refine ⟨X,hX,?_,hXe⟩
    change (∑ i,X i i)=B
    simp_rw [hXd]
    exact hd
  · intro h
    have hJ : (allOnes : Matrix V V ℝ).IsHermitian := posSemidef_allOnes.isHermitian
    have hNJ : (-(allOnes : Matrix V V ℝ)).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      change -allOnes j i= -allOnes i j
      rfl
    obtain ⟨A,hA,htr,hAe⟩ := h (-allOnes) hNJ (fun i j _ => by simp [allOnes])
    refine ⟨fun i => A i i,htr,?_⟩
    exact elimination_weighted_reserve G hG allOnes A hJ
      (fun i j _ => by simp [allOnes]) hA (by rwa [htr]) hAe

/-- Exact reciprocal clique constraints for a common diagonal. -/
theorem elimination_reserved_diagonal_iff_reciprocals [Nonempty V]
    (G : SimpleGraph V) (hG : HasSimplicialElimination G)
    (d : V → ℝ) (hd : ∀ i,0≤d i) (htr : 0<∑ i,d i) :
    (∀ T : Matrix V V ℝ,T.IsHermitian →
      (∀ i j,G.Adj i j → |T i j|≤1) →
      ∃ X : Matrix V V ℝ,X.PosSemidef ∧ (∀ i,X i i=d i) ∧
        ∀ i j,G.Adj i j → X i j=T i j) ↔
    (∀ C : Finset V,(∀ i∈C,∀ j∈C,i≠j → G.Adj i j) →
      (∑ i : C,(d i.val+1)⁻¹)≤1) := by
  classical
  let U : Matrix V V ℝ := fun i j => if i=j then d i else -1
  have hU : U.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    by_cases he : i=j
    · subst j
      rfl
    · simp [U,he,Ne.symm he]
  have hUt : 0<U.trace := by
    change 0<∑ i,U i i
    simpa [U] using htr
  have hsub (C : Finset V) :
      U.submatrix (fun i : C => i.val) (fun i : C => i.val) =
        Matrix.diagonal (fun i : C => d i.val+1)-allOnes := by
    ext i j
    change U i.val j.val =
      (Matrix.diagonal (fun i : C => d i.val+1)) i j-allOnes i j
    by_cases he : i=j
    · subst j
      simp [U,allOnes,Matrix.diagonal_apply]
    · have hne : i.val≠j.val := fun h => he (Subtype.ext h)
      simp [U,allOnes,Matrix.diagonal_apply,he,hne]
  constructor
  · intro h C hc
    obtain ⟨X,hX,hXd,hXe⟩ := h U hU (fun i j he => by simp [U,he.ne])
    have he : X.submatrix (fun i : C => i.val) (fun i : C => i.val) =
        U.submatrix (fun i : C => i.val) (fun i : C => i.val) := by
      ext i j
      change X i.val j.val=U i.val j.val
      by_cases h : i=j
      · subst j
        simp [U,hXd]
      · have hn : i.val≠j.val := fun h' => h (Subtype.ext h')
        exact hXe _ _ (hc _ i.property _ j.property hn)
    have hp := hX.submatrix (fun i : C => i.val)
    rw [he,hsub] at hp
    exact (diagonal_sub_ones_psd_iff _ (fun i => by linarith only [hd i.val])).mp hp
  · intro h T hT ht
    have hcl (C : Finset V) (hc : ∀ i∈C,∀ j∈C,i≠j → G.Adj i j) :
        (U.submatrix (fun i : C => i.val) (fun i : C => i.val)).PosSemidef := by
      rw [hsub]
      exact (diagonal_sub_ones_psd_iff _ (fun i => by linarith only [hd i.val])).mpr (h C hc)
    obtain ⟨A,hA,hAe⟩ := partial_completion_of_cliques G hG U hU hUt hcl
    have hAd (i : V) : A i i=d i := by simpa [U] using hAe i i (Or.inl rfl)
    have hAt : 0<A.trace := by
      change 0<∑ i,A i i
      simp_rw [hAd]
      exact htr
    have hJ : (allOnes : Matrix V V ℝ).IsHermitian := posSemidef_allOnes.isHermitian
    obtain ⟨X,hX,hXd,hXe⟩ := elimination_weighted_reserve G hG allOnes A hJ
      (fun i j _ => by simp [allOnes]) hA hAt
      (fun i j he => by simpa [U,allOnes,he.ne] using hAe i j (Or.inr he))
      T hT (fun i j he => by simpa [allOnes] using ht i j he)
    exact ⟨X,hX,fun i => (hXd i).trans (hAd i),hXe⟩

end ThetaSDP
