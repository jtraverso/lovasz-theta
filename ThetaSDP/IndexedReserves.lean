module

public import ThetaSDP.SplitBounds

/-! An indexed family of compatible patches allows several stars at
the same center. Also compare the split certificate with the earlier
fractional vertex-cover certificate. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Compose arbitrary finite compatible local stars, with repeated centers.
No triangle-free hypothesis on the graph. Each patch must be independent
on its own nonzero leaf support. -/
theorem indexed_star_reserve_compose {P : Type*} [Fintype P]
    (G : SimpleGraph V) (c : P → V) (W : P → V → ℝ)
    (hW : ∀ p j, 0≤W p j) (hdiag : ∀ p, W p (c p)=0)
    (hcompat : ∀ p j k, G.Adj j k → j≠c p → k≠c p → W p j=0 ∨ W p k=0) :
    ∃ d : V → ℝ, (∑ j,d j)=2*(∑ p, Real.sqrt (∑ j,(W p j)^2)) ∧
      ∀ R : P → V → ℝ, (∀ p j, |R p j|≤W p j) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ j, X j j=d j) ∧
          ∀ i j, G.Adj i j →
            X i j=∑ p, (if i=c p then R p j else if j=c p then R p i else 0) := by
  classical
  let a : P → ℝ := fun p => Real.sqrt (∑ j,(W p j)^2)
  let d : V → ℝ := fun j => ∑ p,starReserveDiag (c p) (a p) (W p) j
  refine ⟨d,?_,?_⟩
  · change (∑ j : V,∑ p : P,starReserveDiag (c p) (a p) (W p) j)=_
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ =>
      starReserveDiag_optimal_cost (c p) (W p) (hdiag p))
  · intro R hR
    have ha (p : P) : 0≤a p := Real.sqrt_nonneg _
    have hz (p : P) (hi : a p=0) (j : V) : W p j=0 := by
      have hq : 0 ≤ ∑ k,(W p k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hs : a p^2=∑ k,(W p k)^2 := Real.sq_sqrt hq
      rw [hi] at hs
      have hj := Finset.single_le_sum (f := fun k : V => (W p k)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith only [hj,hs]
    choose X hX hXd hXe using fun p => compatible_star_patch G (c p) (a p) (W p) (R p)
      (ha p) (hz p) (hW p) (hR p) (hcompat p)
    refine ⟨∑ p,X p,psd_sum_patches _ _ (fun p _ => hX p),?_,?_⟩
    · intro j
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl (fun p _ => hXd p j)
    · intro i j he
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl (fun p _ => hXe p i j he)

/-- The fractional vertex cover supplies a feasible directed edge split.
Its Euclidean row budget is no larger than the LP's row budget. -/
theorem fractional_cover_to_star_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V → ℝ) (hu : ∀ i, 0≤u i)
    (hcover : ∀ i j, G.Adj i j → 1≤u i+u j) :
    ∃ W : Matrix V V ℝ, (∀ i j, 0≤W i j) ∧
      (∀ i j, ¬G.Adj i j → W i j=0) ∧
      (∀ i j, G.Adj i j → W i j+W j i=1) ∧
      (∀ i, Real.sqrt (∑ j,(W i j)^2) ≤ u i*Real.sqrt (G.degree i : ℝ)) := by
  classical
  let W : Matrix V V ℝ := fun i j => if G.Adj i j then u i/(u i+u j) else 0
  have hn (i j : V) : 0≤W i j := by
    by_cases he : G.Adj i j
    · simp only [W,he,if_true]
      exact div_nonneg (hu i) (add_nonneg (hu i) (hu j))
    · simp [W,he]
  have hsupp (i j : V) (he : ¬G.Adj i j) : W i j=0 := by simp [W,he]
  refine ⟨W,hn,hsupp,?_,?_⟩
  · intro i j he
    have hpos : 0<u i+u j := lt_of_lt_of_le zero_lt_one (hcover i j he)
    simp only [W,he,he.symm,if_true,add_comm (u j) (u i)]
    rw [← add_div,div_self hpos.ne']
  · intro i
    have hentry (j : V) (he : G.Adj i j) : W i j≤u i := by
      have hd : 0<u i+u j := lt_of_lt_of_le zero_lt_one (hcover i j he)
      simp only [W,he,if_true]
      exact (div_le_iff₀ hd).mpr (by
        simpa using mul_le_mul_of_nonneg_left (hcover i j he) (hu i))
    have heq : (∑ j,(W i j)^2) = ∑ j ∈ G.neighborFinset i,(W i j)^2 := by
      rw [G.neighborFinset_eq_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : G.Adj i j <;> simp [he,hsupp]
    have hsq : (∑ j,(W i j)^2) ≤ (G.degree i : ℝ)*(u i)^2 := by
      rw [heq]
      calc
        _ ≤ ∑ _j ∈ G.neighborFinset i,(u i)^2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hh := hentry j (by simpa using hj)
          nlinarith only [mul_le_mul hh hh (hn i j) (hu i)]
        _ = _ := by simp [G.card_neighborFinset_eq_degree]
    have hdeg : 0≤(G.degree i : ℝ) := by positivity
    have hx : Real.sqrt ((G.degree i : ℝ)*(u i)^2) =
        u i*Real.sqrt (G.degree i : ℝ) := by
      rw [Real.sqrt_mul hdeg,Real.sqrt_sq_eq_abs,abs_of_nonneg (hu i),mul_comm]
    exact (Real.sqrt_le_sqrt hsq).trans_eq hx

end ThetaSDP
