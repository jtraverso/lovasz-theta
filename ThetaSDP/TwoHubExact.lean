module

public import ThetaSDP.BipartiteReserves

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Every finite leaf type admits the balanced sign partition. -/
theorem exists_twoHub_balanced_partition :
    ∃ s : J → Bool,(plusLeaves s).card=Fintype.card J/2 := by
  classical
  obtain ⟨P,_,hP⟩ := Finset.exists_subset_card_eq
    (s:=(Finset.univ : Finset J)) (by rw [Finset.card_univ]; omega : Fintype.card J/2≤Finset.univ.card)
  let s : J → Bool := fun j => decide (j∈P)
  have he : plusLeaves s=P := by
    ext j
    simp [plusLeaves,s]
  exact ⟨s,he ▸ hP⟩

theorem twoHub_adaptive_exact (B : ℝ) :
    (∀ r : Bool×J → ℝ,(∀ i,|r i|≤1) →
      ∃ X : Matrix (Bool⊕J) (Bool⊕J) ℝ,X.PosSemidef ∧ X.trace≤B ∧
        ∀ b j,X (Sum.inl b) (Sum.inr j)=r (b,j)) ↔
    twoHubWorstCost (Fintype.card J)≤B := by
  obtain ⟨s,hs⟩ := exists_twoHub_balanced_partition (J:=J)
  exact twoHub_adaptive_exact_of_balanced s hs B

/-- The adaptive cost never exceeds the reserved formula. -/
theorem twoHubCost_le_reserve (m : ℕ) :
    twoHubWorstCost m≤4*Real.sqrt (m:ℝ) := by
  let a := m/2
  let b := m-m/2
  let x := Real.sqrt (2*(a:ℝ))
  let y := Real.sqrt (2*(b:ℝ))
  let z := Real.sqrt (m:ℝ)
  have hab : a+b=m := by dsimp [a,b]; omega
  have hab' : (a:ℝ)+(b:ℝ)=m := by exact_mod_cast hab
  have hx : 0≤x := Real.sqrt_nonneg _
  have hy : 0≤y := Real.sqrt_nonneg _
  have hz : 0≤z := Real.sqrt_nonneg _
  have hxs : x^2=2*(a:ℝ) := Real.sq_sqrt (by positivity)
  have hys : y^2=2*(b:ℝ) := Real.sq_sqrt (by positivity)
  have hzs : z^2=(m:ℝ) := Real.sq_sqrt (by positivity)
  change 2*x+2*y≤4*z
  by_contra! h
  have hp := mul_pos (show 0<x+y-2*z by linarith) (show 0<x+y+2*z by linarith)
  nlinarith only [hp,hxs,hys,hzs,hab',sq_nonneg (x-y)]

/-- Equality holds exactly when the leaf cardinality is even. -/
theorem twoHubCost_eq_reserve_iff_even (m : ℕ) :
    twoHubWorstCost m=4*Real.sqrt (m:ℝ) ↔ m%2=0 := by
  let a := m/2
  let b := m-m/2
  let x := Real.sqrt (2*(a:ℝ))
  let y := Real.sqrt (2*(b:ℝ))
  let z := Real.sqrt (m:ℝ)
  have hab : a+b=m := by dsimp [a,b]; omega
  have hab' : (a:ℝ)+(b:ℝ)=m := by exact_mod_cast hab
  have hxs : x^2=2*(a:ℝ) := Real.sq_sqrt (by positivity)
  have hys : y^2=2*(b:ℝ) := Real.sq_sqrt (by positivity)
  have hzs : z^2=(m:ℝ) := Real.sq_sqrt (by positivity)
  change 2*x+2*y=4*z ↔ m%2=0
  constructor
  · intro h
    have he : x+y=2*z := by linarith only [h]
    have hs : (x+y)^2=4*(m:ℝ) := by rw [he,mul_pow,hzs]; ring
    have hh : (x-y)^2=0 := by nlinarith only [hxs,hys,hab',hs]
    have hxy : x=y := by
      by_contra hne
      exact (ne_of_gt (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hh
    have hr : (a:ℝ)=(b:ℝ) := by rw [hxy] at hxs; linarith only [hxs,hys]
    have hn : a=b := by exact_mod_cast hr
    dsimp [a,b] at hn
    omega
  · intro hm
    have hna : 2*a=m := by dsimp [a]; omega
    have hnb : 2*b=m := by dsimp [b]; omega
    have hra : 2*(a:ℝ)=(m:ℝ) := by exact_mod_cast hna
    have hrb : 2*(b:ℝ)=(m:ℝ) := by exact_mod_cast hnb
    dsimp [x,y,z]
    rw [hra,hrb]
    ring

theorem twoHubCost_lt_reserve_iff_odd (m : ℕ) :
    twoHubWorstCost m<4*Real.sqrt (m:ℝ) ↔ m%2=1 := by
  rw [lt_iff_le_and_ne]
  have h := twoHubCost_le_reserve m
  have he := twoHubCost_eq_reserve_iff_even m
  constructor
  · rintro ⟨_,hne⟩
    have hn : m%2≠0 := fun hh => hne (he.mpr hh)
    omega
  · intro ho
    refine ⟨h,?_⟩
    intro hEq
    have hz := he.mp hEq
    omega

end ThetaSDP
