module

public import ThetaSDP.ReserveCompletion
public import ThetaSDP.CoverBounds

/-! Compatible star reserves: split each edge between its endpoints,
reserve a diagonal for each local star before the request, and sum the
PSD completions. No constraint is imposed on free nonedge entries. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The diagonal cost of a star with central mass a and envelope w. -/
def starReserveDiag (i : V) (a : ℝ) (w : V → ℝ) (j : V) : ℝ :=
  if j=i then a else (w j)^2/a

theorem starReserveDiag_sum (i : V) (a : ℝ) (w : V → ℝ) (hw : w i=0) :
    (∑ j, starReserveDiag i a w j) = a+(∑ j,(w j)^2)/a := by
  classical
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset V)
    (starReserveDiag i a w) (Finset.mem_univ i)
  have he : (∑ j ∈ Finset.univ.erase i, starReserveDiag i a w j) =
      (∑ j ∈ Finset.univ.erase i,(w j)^2)/a := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    simp [starReserveDiag,(Finset.mem_erase.mp hj).1]
  have hw' : (∑ j ∈ Finset.univ.erase i,(w j)^2) = ∑ j,(w j)^2 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset V)
      (fun j => (w j)^2) (Finset.mem_univ i)
    rw [hw,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero] at h
    exact h
  rw [he,hw',show starReserveDiag i a w i=a by simp [starReserveDiag]] at hsplit
  linarith only [hsplit]

/-- The cost-minimizing central mass is the Euclidean envelope norm.
Zero rows are allowed and consume no reserve. -/
theorem starReserveDiag_optimal_cost (i : V) (w : V → ℝ) (hw : w i=0) :
    (∑ j, starReserveDiag i (Real.sqrt (∑ k,(w k)^2)) w j) =
      2*Real.sqrt (∑ k,(w k)^2) := by
  let q : ℝ := ∑ k,(w k)^2
  let a := Real.sqrt q
  have hq : 0 ≤ q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hs : a^2=q := Real.sq_sqrt hq
  rw [starReserveDiag_sum i a w hw]
  change a+q/a=2*a
  by_cases hz : a=0
  · simp [hz]
  · rw [← hs,pow_two,mul_div_cancel_right₀ _ hz]
    ring

/-- A single compatible star: all edges not incident to the center are
zero, even though nonedge entries may be nonzero. -/
theorem compatible_star_patch (G : SimpleGraph V) (i : V) (a : ℝ)
    (w r : V → ℝ) (ha : 0 ≤ a)
    (hzero : a=0 → ∀ j, w j=0)
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, |r j|≤w j)
    (hcompat : ∀ j k, G.Adj j k → j≠i → k≠i → w j=0 ∨ w k=0) :
    ∃ X : Matrix V V ℝ, X.PosSemidef ∧
      (∀ j, X j j=starReserveDiag i a w j) ∧
      (∀ j k, G.Adj j k →
        X j k = if j=i then r k else if k=i then r j else 0) := by
  classical
  by_cases hz : a=0
  · have hwz := hzero hz
    have hrz (j : V) : r j=0 := by
      have h := hr j
      rw [hwz j] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    exact ⟨0,Matrix.PosSemidef.zero,
      fun j => by simp [starReserveDiag,hz,hwz],
      fun j k _ => by simp [hrz]⟩
  have hap : 0<a := lt_of_le_of_ne ha (Ne.symm hz)
  let v : V → ℝ := fun j => if j=i then 1 else r j/a
  let R : Matrix V V ℝ := a • Matrix.vecMulVec v v
  have hR : R.PosSemidef := by
    apply Matrix.PosSemidef.smul _ ha
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  have hdiag (j : V) : R j j≤starReserveDiag i a w j := by
    by_cases hj : j=i
    · subst j
      simp [R,v,Matrix.vecMulVec,starReserveDiag]
    · have hsq : (r j)^2≤(w j)^2 := by
        have hm := mul_le_mul (hr j) (hr j) (abs_nonneg _) (hw j)
        simpa [← pow_two,sq_abs] using hm
      have he : R j j=(r j)^2/a := by
        simp [R,v,Matrix.vecMulVec,hj]
        field_simp
      rw [he,starReserveDiag,if_neg hj]
      exact div_le_div_of_nonneg_right hsq ha
  let d : V → ℝ := fun j => starReserveDiag i a w j-R j j
  have hd : 0≤d := fun j => sub_nonneg.mpr (hdiag j)
  refine ⟨R+Matrix.diagonal d,hR.add (Matrix.PosSemidef.diagonal hd),?_,?_⟩
  · intro j
    simp [d,Matrix.diagonal_apply]
  · intro j k hjk
    have hne := hjk.ne
    by_cases hj : j=i
    · subst j
      simp [R,v,Matrix.vecMulVec,Matrix.diagonal_apply,hne,Ne.symm hne]
      field_simp
    · by_cases hk : k=i
      · subst k
        simp [R,v,Matrix.vecMulVec,Matrix.diagonal_apply,hj,hne,Ne.symm hne]
        field_simp
      · obtain hwj|hwk := hcompat j k hjk hj hk
        · have h := hr j
          rw [hwj] at h
          have hrj := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
          simp [R,v,Matrix.vecMulVec,Matrix.diagonal_apply,hj,hk,hne,hrj]
        · have h := hr k
          rw [hwk] at h
          have hrk := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
          simp [R,v,Matrix.vecMulVec,Matrix.diagonal_apply,hj,hk,hne,hrk]

/-- A finite sum of PSD matrices remains PSD. -/
theorem psd_sum_patches {P : Type*} (s : Finset P) (X : P → Matrix V V ℝ)
    (h : ∀ i ∈ s, (X i).PosSemidef) : (∑ i ∈ s,X i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero : (0 : Matrix V V ℝ).PosSemidef)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Every compatible collection of directed star envelopes can be
reserved before the requested rows are given. -/
theorem compatible_star_reserve_compose (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : ∀ i j, 0≤W i j) (hdiag : ∀ i, W i i=0)
    (hcompat : ∀ i j k, G.Adj j k → j≠i → k≠i → W i j=0 ∨ W i k=0) :
    ∃ d : V → ℝ, (∑ j,d j)=2*(∑ i, Real.sqrt (∑ j,(W i j)^2)) ∧
      ∀ R : Matrix V V ℝ, (∀ i j, |R i j|≤W i j) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ j, X j j=d j) ∧
          ∀ i j, G.Adj i j → X i j=R i j+R j i := by
  classical
  let a : V → ℝ := fun i => Real.sqrt (∑ j,(W i j)^2)
  let d : V → ℝ := fun j => ∑ i,starReserveDiag i (a i) (W i) j
  refine ⟨d,?_,?_⟩
  · change (∑ j : V,∑ i : V,starReserveDiag i (a i) (W i) j)=_
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ =>
      starReserveDiag_optimal_cost i (W i) (hdiag i))
  · intro R hR
    have ha (i : V) : 0≤a i := Real.sqrt_nonneg _
    have hz (i : V) (hi : a i=0) (j : V) : W i j=0 := by
      have hq : 0 ≤ ∑ k,(W i k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hs : a i^2=∑ k,(W i k)^2 := Real.sq_sqrt hq
      rw [hi] at hs
      have hj := Finset.single_le_sum (f := fun k : V => (W i k)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith only [hj,hs]
    choose X hX hXd hXe using fun i => compatible_star_patch G i (a i) (W i) (R i)
      (ha i) (hz i) (hW i) (hR i) (hcompat i)
    refine ⟨∑ i,X i,psd_sum_patches _ _ (fun i _ => hX i),?_,?_⟩
    · intro j
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl (fun i _ => hXd i j)
    · intro i j he
      rw [Matrix.sum_apply]
      simp_rw [hXe _ i j he]
      have hs (k : V) :
          (if i=k then R k j else if j=k then R k i else 0) =
            (if i=k then R i j else 0)+(if j=k then R j i else 0) := by
        by_cases hi : i=k
        · subst k
          simp [he.ne,Ne.symm he.ne]
        · by_cases hj : j=k
          · subst k
            simp [hi]
          · simp [hi,hj]
      simp_rw [hs,Finset.sum_add_distrib]
      simp

/-- Split a symmetric request in proportion to the two endpoint envelopes.
The entire diagonal is reserved first. -/
theorem compatible_star_box_completion (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : ∀ i j, 0≤W i j) (hdiag : ∀ i, W i i=0)
    (hcompat : ∀ i j k, G.Adj j k → j≠i → k≠i → W i j=0 ∨ W i k=0) :
    ∃ d : V → ℝ, (∑ j,d j)=2*(∑ i, Real.sqrt (∑ j,(W i j)^2)) ∧
      ∀ T : Matrix V V ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j|≤W i j+W j i) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ j, X j j=d j) ∧
          ∀ i j, G.Adj i j → X i j=T i j := by
  classical
  obtain ⟨d,hd,hcomp⟩ := compatible_star_reserve_compose G W hW hdiag hcompat
  refine ⟨d,hd,?_⟩
  intro T hT hbound
  let R : Matrix V V ℝ := fun i j =>
    if G.Adj i j then W i j*T i j/(W i j+W j i) else 0
  have hR (i j : V) : |R i j|≤W i j := by
    by_cases he : G.Adj i j
    · have hden : 0≤W i j+W j i := add_nonneg (hW i j) (hW j i)
      change |(if G.Adj i j then W i j*T i j/(W i j+W j i) else 0)|≤_
      rw [if_pos he,abs_div,abs_mul,abs_of_nonneg (hW i j),abs_of_nonneg hden]
      by_cases hz : W i j+W j i=0
      · simpa [hz] using hW i j
      · exact (div_le_iff₀ (lt_of_le_of_ne hden (Ne.symm hz))).mpr
          (mul_le_mul_of_nonneg_left (hbound i j he) (hW i j))
    · simpa [R,he] using hW i j
  obtain ⟨X,hX,hXd,hXe⟩ := hcomp R hR
  refine ⟨X,hX,hXd,?_⟩
  intro i j he
  rw [hXe i j he]
  have hsym : T j i=T i j := by simpa using hT.apply i j
  have hden : 0≤W i j+W j i := add_nonneg (hW i j) (hW j i)
  by_cases hz : W i j+W j i=0
  · have ht := hbound i j he
    rw [hz] at ht
    have ht0 := abs_eq_zero.mp (le_antisymm ht (abs_nonneg _))
    simp [R,he,he.symm,hsym,ht0]
  · simp only [R,he,he.symm,if_true,hsym,add_comm (W j i) (W i j)]
    field_simp
    <;> ring

/-- Triangle-free supports are automatically compatible for envelopes
supported on edges. This applies to disconnected graphs as well. -/
theorem triangleFree_star_box_completion (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : ∀ i j, 0≤W i j)
    (hsupp : ∀ i j, ¬G.Adj i j → W i j=0)
    (htri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k) :
    ∃ d : V → ℝ, (∑ j,d j)=2*(∑ i, Real.sqrt (∑ j,(W i j)^2)) ∧
      ∀ T : Matrix V V ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j|≤W i j+W j i) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ j, X j j=d j) ∧
          ∀ i j, G.Adj i j → X i j=T i j := by
  apply compatible_star_box_completion G W hW (fun i => hsupp i i G.irrefl)
  intro i j k he _ _
  by_cases hij : G.Adj i j
  · by_cases hik : G.Adj i k
    · exact False.elim (htri i j k hij hik he)
    · exact Or.inr (hsupp i k hik)
  · exact Or.inl (hsupp i j hij)

end ThetaSDP
