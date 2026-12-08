module

public import ThetaSDP.ForestReserves

/-! Exact trace of a two-hub sign pattern. The vertices are Bool ⊕ J.
The lower bound is a pair of Cauchy--Schwarz and AM--GM inequalities;
the upper bound is two explicit rank-one patches. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {J : Type*} [Fintype J] [DecidableEq J]

def plusLeaves (s : J → Bool) : Finset J := Finset.univ.filter fun j => s j = true
def minusLeaves (s : J → Bool) : Finset J := Finset.univ.filter fun j => s j = false

def twoHubCost (s : J → Bool) : ℝ :=
  2*Real.sqrt (2*(plusLeaves s).card)+2*Real.sqrt (2*(minusLeaves s).card)

theorem twoHub_partition (s : J → Bool) :
    (plusLeaves s).card+(minusLeaves s).card=Fintype.card J := by
  classical
  have h : Disjoint (plusLeaves s) (minusLeaves s) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    simp [plusLeaves,minusLeaves] at hj hk
    rw [hj] at hk
    contradiction
  have hu : plusLeaves s ∪ minusLeaves s=(Finset.univ : Finset J) := by
    ext j
    cases hs : s j <;> simp [plusLeaves,minusLeaves,hs]
  rw [← Finset.card_union_of_disjoint h,hu,Finset.card_univ]

/-- AM--GM in the form needed for the exact two-hub lower bound. -/
theorem twice_sqrt_le_half_add (a b k : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hk : 0≤k) (h : 4*k≤a*b) :
    2*Real.sqrt (2*k)≤a/2+b := by
  have hs := Real.sq_sqrt (show 0≤2*k by positivity)
  have ht := Real.sqrt_nonneg (2*k)
  by_contra! hh
  have hpos : 0<2*Real.sqrt (2*k)+(a/2+b) := by linarith
  have hp := mul_pos (sub_pos.mpr hh) hpos
  nlinarith only [hp,hs,h,sq_nonneg (a/2-b)]

/-- A PSD Gram representation of the two prescribed hub rows forces the
sum of the two exact local trace costs. -/
theorem twoHub_pattern_trace_lower (s : J → Bool) (X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ)
    (hp : X.PosSemidef)
    (h0 : ∀ j, X (Sum.inl false) (Sum.inr j)=1)
    (h1 : ∀ j, X (Sum.inl true) (Sum.inr j)=if s j then 1 else -1) :
    twoHubCost s≤X.trace := by
  classical
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  have he (i j : Bool ⊕ J) : X i j=∑ k,M k i*M k j := by
    rw [hM]
    simp [Matrix.mul_apply]
  let A : ℝ := ∑ k : Bool ⊕ J,(M k (Sum.inl false)+M k (Sum.inl true))^2
  let D : ℝ := ∑ k : Bool ⊕ J,(M k (Sum.inl false)-M k (Sum.inl true))^2
  let Lp : ℝ := ∑ j∈plusLeaves s,X (Sum.inr j) (Sum.inr j)
  let Lm : ℝ := ∑ j∈minusLeaves s,X (Sum.inr j) (Sum.inr j)
  have hA : 0≤A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0≤D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpL : 0≤Lp := Finset.sum_nonneg (fun _ _ => hp.diag_nonneg)
  have hmL : 0≤Lm := Finset.sum_nonneg (fun _ _ => hp.diag_nonneg)
  have hsum : A+D=2*(X (Sum.inl false) (Sum.inl false)+X (Sum.inl true) (Sum.inl true)) := by
    dsimp [A,D]
    rw [← Finset.sum_add_distrib,he (Sum.inl false) (Sum.inl false),
      he (Sum.inl true) (Sum.inl true),← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hplus (j : J) (hj : j∈plusLeaves s) : 4≤A*X (Sum.inr j) (Sum.inr j) := by
    have hs : s j=true := by simpa [plusLeaves] using hj
    have hq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bool ⊕ J))
      (fun k => M k (Sum.inl false)+M k (Sum.inl true)) (fun k => M k (Sum.inr j))
    have hcross : (∑ k : Bool ⊕ J,(M k (Sum.inl false)+M k (Sum.inl true))*M k (Sum.inr j))=2 := by
      simp_rw [add_mul,Finset.sum_add_distrib,← he]
      rw [h0 j,h1 j,hs]
      norm_num
    have hd : (∑ k : Bool ⊕ J,(M k (Sum.inr j))^2)=X (Sum.inr j) (Sum.inr j) := by
      rw [he]
      simp [pow_two]
    change (∑ k : Bool ⊕ J,(M k (Sum.inl false)+M k (Sum.inl true))*M k (Sum.inr j))^2≤A*∑ k,(M k (Sum.inr j))^2 at hq
    rw [hcross,hd] at hq
    norm_num at hq ⊢
    exact hq
  have hminus (j : J) (hj : j∈minusLeaves s) : 4≤D*X (Sum.inr j) (Sum.inr j) := by
    have hs : s j=false := by simpa [minusLeaves] using hj
    have hq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bool ⊕ J))
      (fun k => M k (Sum.inl false)-M k (Sum.inl true)) (fun k => M k (Sum.inr j))
    have hcross : (∑ k : Bool ⊕ J,(M k (Sum.inl false)-M k (Sum.inl true))*M k (Sum.inr j))=2 := by
      simp_rw [sub_mul,Finset.sum_sub_distrib,← he]
      rw [h0 j,h1 j,hs]
      norm_num
    have hd : (∑ k : Bool ⊕ J,(M k (Sum.inr j))^2)=X (Sum.inr j) (Sum.inr j) := by
      rw [he]
      simp [pow_two]
    change (∑ k : Bool ⊕ J,(M k (Sum.inl false)-M k (Sum.inl true))*M k (Sum.inr j))^2≤D*∑ k,(M k (Sum.inr j))^2 at hq
    rw [hcross,hd] at hq
    norm_num at hq ⊢
    exact hq
  have hp' : 4*((plusLeaves s).card:ℝ)≤A*Lp := by
    have h := Finset.sum_le_sum (s:=plusLeaves s) (fun j hj => hplus j hj)
    change 4*((plusLeaves s).card:ℝ)≤A*(∑ j∈plusLeaves s,X (Sum.inr j) (Sum.inr j))
    rw [Finset.mul_sum]
    simpa [mul_comm] using h
  have hm' : 4*((minusLeaves s).card:ℝ)≤D*Lm := by
    have h := Finset.sum_le_sum (s:=minusLeaves s) (fun j hj => hminus j hj)
    change 4*((minusLeaves s).card:ℝ)≤D*(∑ j∈minusLeaves s,X (Sum.inr j) (Sum.inr j))
    rw [Finset.mul_sum]
    simpa [mul_comm] using h
  have hleaves : Lp+Lm=∑ j : J,X (Sum.inr j) (Sum.inr j) := by
    have h : Disjoint (plusLeaves s) (minusLeaves s) := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      simp [plusLeaves,minusLeaves] at hj hk
      rw [hj] at hk
      contradiction
    have hu : plusLeaves s ∪ minusLeaves s=(Finset.univ : Finset J) := by
      ext j
      cases hs : s j <;> simp [plusLeaves,minusLeaves,hs]
    dsimp [Lp,Lm]
    rw [← Finset.sum_union h,hu]
  have htrace : X.trace=X (Sum.inl false) (Sum.inl false)+X (Sum.inl true) (Sum.inl true)+
      ∑ j : J,X (Sum.inr j) (Sum.inr j) := by
    change (∑ i : Bool ⊕ J,X i i)=_
    rw [Fintype.sum_sum_type]
    have hbool : (Finset.univ : Finset Bool)={false,true} := by decide
    simp [hbool]
    <;> ring
  have ha := twice_sqrt_le_half_add A Lp ((plusLeaves s).card:ℝ) hA hpL (by positivity) hp'
  have hd := twice_sqrt_le_half_add D Lm ((minusLeaves s).card:ℝ) hD hmL (by positivity) hm'
  unfold twoHubCost
  linarith only [ha,hd,hsum,hleaves,htrace]

/-- An explicit two-hub patch for one leaf type. Its trace is the optimal
cost for those leaf entries. -/
theorem twoHub_type_patch (P : Finset J) (σ : ℝ) (hσ : σ^2=1) :
    ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ,X.PosSemidef ∧
      X.trace=2*Real.sqrt (2*(P.card:ℝ)) ∧
      (∀ j,X (Sum.inl false) (Sum.inr j)=if j∈P then 1 else 0) ∧
      ∀ j,X (Sum.inl true) (Sum.inr j)=if j∈P then σ else 0 := by
  classical
  by_cases hem : P=∅
  · subst P
    refine ⟨0,Matrix.PosSemidef.zero,?_,?_,?_⟩ <;> simp
  let a : ℝ := Real.sqrt ((P.card:ℝ)/2)
  have ha : 0<a := Real.sqrt_pos.2 (by
    have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
    exact div_pos (by exact_mod_cast h) (by norm_num))
  have hs : a^2=(P.card:ℝ)/2 := Real.sq_sqrt (by positivity)
  let v : Bool ⊕ J → ℝ := Sum.elim (fun i => if i then σ else 1)
    (fun j => if j∈P then a⁻¹ else 0)
  let X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ := a • Matrix.vecMulVec v v
  have hp : X.PosSemidef := by
    apply Matrix.PosSemidef.smul _ ha.le
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  refine ⟨X,hp,?_,?_,?_⟩
  · have hv : (∑ i : Bool ⊕ J,(v i)^2)=2+(P.card:ℝ)*(a⁻¹)^2 := by
      rw [Fintype.sum_sum_type]
      have h : (∑ j : J,(v (Sum.inr j))^2)=(P.card:ℝ)*(a⁻¹)^2 := by
        simp only [v,Sum.elim_inr,ite_pow,zero_pow (by norm_num : (2:ℕ)≠0)]
        rw [← Finset.sum_filter]
        simp
      rw [h]
      have hbool : (Finset.univ : Finset Bool)={false,true} := by decide
      simp [v,hbool,hσ]
      <;> ring
    change (a • Matrix.vecMulVec v v).trace=_
    rw [Matrix.trace_smul,smul_eq_mul,trace_vecMulVec,hv]
    have hs' : Real.sqrt (2*(P.card:ℝ))=2*a := by
      have h1 := Real.sq_sqrt (show 0≤2*(P.card:ℝ) by positivity)
      have h2 := Real.sqrt_nonneg (2*(P.card:ℝ))
      nlinarith only [h1,h2,hs,ha.le]
    rw [hs']
    have hcard : (P.card:ℝ)=2*a^2 := by linarith only [hs]
    rw [hcard]
    field_simp
    <;> ring
  · intro j
    change a*(v (Sum.inl false)*v (Sum.inr j))=_
    by_cases hj : j∈P
    · simp [v,hj,ha.ne']
    · simp [v,hj]
  · intro j
    change a*(v (Sum.inl true)*v (Sum.inr j))=_
    by_cases hj : j∈P
    · simp [v,hj,← mul_assoc,mul_comm a σ,ha.ne']
    · simp [v,hj]

theorem twoHub_pattern_attains_cost (s : J → Bool) :
    ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ,X.PosSemidef ∧
      X.trace=twoHubCost s ∧
      (∀ j,X (Sum.inl false) (Sum.inr j)=1) ∧
      ∀ j,X (Sum.inl true) (Sum.inr j)=if s j then 1 else -1 := by
  obtain ⟨A,hA,htA,hA0,hA1⟩ := twoHub_type_patch (plusLeaves s) 1 (by norm_num)
  obtain ⟨D,hD,htD,hD0,hD1⟩ := twoHub_type_patch (minusLeaves s) (-1) (by norm_num)
  refine ⟨A+D,hA.add hD,?_,?_,?_⟩
  · rw [Matrix.trace_add,htA,htD,twoHubCost]
  · intro j
    change A (Sum.inl false) (Sum.inr j)+D (Sum.inl false) (Sum.inr j)=1
    rw [hA0,hD0]
    cases hs : s j <;> simp [plusLeaves,minusLeaves,hs]
  · intro j
    change A (Sum.inl true) (Sum.inr j)+D (Sum.inl true) (Sum.inr j)=_
    rw [hA1,hD1]
    cases hs : s j <;> simp [plusLeaves,minusLeaves,hs]

end ThetaSDP
