module

public import ThetaSDP.TwoHubPatterns

/-! From sign corners to the entire two-hub box. The exact integer
balance is retained; no spectral approximation or rounding is needed. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {I : Type*} [Fintype I]

theorem unit_box_of_corners (S : Set (I → ℝ)) (hS : Convex ℝ S)
    (h : ∀ x : I → ℝ,(∀ i,x i=1 ∨ x i = -1) → x∈S)
    (x : I → ℝ) (hx : ∀ i,|x i|≤1) : x∈S := by
  classical
  have hmem : x∈convexHull ℝ (Set.univ.pi fun _ : I => ({(-1:ℝ),1}:Set ℝ)) := by
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair,segment_eq_Icc (by norm_num : (-1:ℝ)≤1)]
    exact abs_le.mp (hx i)
  apply convexHull_min _ hS hmem
  intro y hy
  apply h y
  intro i
  have hi := hy i (Set.mem_univ i)
  simpa [or_comm] using hi

variable {J : Type*} [Fintype J] [DecidableEq J]

def twoHubWorstCost (m : ℕ) : ℝ :=
  2*Real.sqrt (2*((m/2:ℕ):ℝ))+2*Real.sqrt (2*((m-m/2:ℕ):ℝ))

/-- Integer balancing maximizes the sum of the two square roots. -/
theorem twoHubCost_le_balanced (s : J → Bool) :
    twoHubCost s≤twoHubWorstCost (Fintype.card J) := by
  let m := Fintype.card J
  let k := (plusLeaves s).card
  let l := (minusLeaves s).card
  let a := m/2
  let b := m-m/2
  have hkl : k+l=m := twoHub_partition s
  have hab : a+b=m := by dsimp [a,b]; omega
  have hsmall : k≤a ∨ l≤a := by dsimp [a]; omega
  have hab' : a≤b := by dsimp [a,b]; omega
  have hsum : (k:ℝ)+(l:ℝ)=(a:ℝ)+(b:ℝ) := by exact_mod_cast (hkl.trans hab.symm)
  have hprod : (k:ℝ)*(l:ℝ)≤(a:ℝ)*(b:ℝ) := by
    rcases hsmall with hk|hl
    · have h1 : (k:ℝ)≤a := by exact_mod_cast hk
      have h2 : (k:ℝ)≤b := by exact_mod_cast hk.trans hab'
      have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have h4 : (l:ℝ)=(a:ℝ)+(b:ℝ)-(k:ℝ) := by linarith only [hsum]
      rw [h4]
      nlinarith only [h3]
    · have h1 : (l:ℝ)≤a := by exact_mod_cast hl
      have h2 : (l:ℝ)≤b := by exact_mod_cast hl.trans hab'
      have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have h4 : (k:ℝ)=(a:ℝ)+(b:ℝ)-(l:ℝ) := by linarith only [hsum]
      rw [h4]
      nlinarith only [h3]
  have hroot := Real.sqrt_le_sqrt (show (2*(k:ℝ))*(2*(l:ℝ))≤(2*(a:ℝ))*(2*(b:ℝ)) by
    nlinarith only [hprod])
  rw [Real.sqrt_mul (by positivity : 0≤2*(k:ℝ)),Real.sqrt_mul (by positivity : 0≤2*(a:ℝ))] at hroot
  have hsq1 := Real.sq_sqrt (show 0≤2*(k:ℝ) by positivity)
  have hsq2 := Real.sq_sqrt (show 0≤2*(l:ℝ) by positivity)
  have hsq3 := Real.sq_sqrt (show 0≤2*(a:ℝ) by positivity)
  have hsq4 := Real.sq_sqrt (show 0≤2*(b:ℝ) by positivity)
  have hs1 : 0≤Real.sqrt (2*(k:ℝ))+Real.sqrt (2*(l:ℝ)) := by positivity
  have hs2 : 0≤Real.sqrt (2*(a:ℝ))+Real.sqrt (2*(b:ℝ)) := by positivity
  change 2*Real.sqrt (2*(k:ℝ))+2*Real.sqrt (2*(l:ℝ))≤
    2*Real.sqrt (2*(a:ℝ))+2*Real.sqrt (2*(b:ℝ))
  by_contra! h
  have hh := mul_pos (show 0<Real.sqrt (2*(k:ℝ))+Real.sqrt (2*(l:ℝ))-
      (Real.sqrt (2*(a:ℝ))+Real.sqrt (2*(b:ℝ))) by linarith)
    (show 0<Real.sqrt (2*(k:ℝ))+Real.sqrt (2*(l:ℝ))+
      (Real.sqrt (2*(a:ℝ))+Real.sqrt (2*(b:ℝ))) by linarith)
  nlinarith only [hh,hroot,hsq1,hsq2,hsq3,hsq4,hsum]

/-- Switch signs at vertices by Schur multiplication with a rank-one
correlation matrix; diagonal entries and trace are preserved. -/
theorem sign_switch_psd {V : Type*} [Fintype V]
    (X : Matrix V V ℝ) (hp : X.PosSemidef) (s : V → ℝ) (hs : ∀ i,s i*s i=1) :
    ∃ Y : Matrix V V ℝ,Y.PosSemidef ∧ Y.trace=X.trace ∧
      ∀ i j,Y i j=X i j*(s i*s j) := by
  have hR : (Matrix.vecMulVec s s).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star s
  refine ⟨X.hadamard (Matrix.vecMulVec s s),hp.hadamard hR,?_,fun i j => rfl⟩
  change (∑ i : V,X i i*(s i*s i))=∑ i : V,X i i
  simp_rw [hs,mul_one]

theorem twoHub_sign_completion_upper (r : Bool×J → ℝ)
    (hr : ∀ i,r i=1 ∨ r i = -1) :
    ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ,X.PosSemidef ∧
      X.trace≤twoHubWorstCost (Fintype.card J) ∧
      ∀ b j,X (Sum.inl b) (Sum.inr j)=r (b,j) := by
  classical
  let s : J → Bool := fun j => decide (r (false,j)=r (true,j))
  obtain ⟨A,hA,htr,h0,h1⟩ := twoHub_pattern_attains_cost s
  let f : Bool ⊕ J → ℝ := Sum.elim (fun _ => 1) (fun j => r (false,j))
  have hf (i : Bool ⊕ J) : f i*f i=1 := by
    rcases i with b|j
    · simp [f]
    · rcases hr (false,j) with h|h <;> simp [f,h]
  obtain ⟨X,hX,htrX,hXe⟩ := sign_switch_psd A hA f hf
  refine ⟨X,hX,by rw [htrX,htr]; exact twoHubCost_le_balanced s,?_⟩
  intro b j
  cases b
  · rw [hXe,h0]
    simp [f]
  · rw [hXe,h1]
    rcases hr (false,j) with ha|ha <;> rcases hr (true,j) with hb|hb <;>
      norm_num [f,s,ha,hb]

def twoHubCompletionSet (B : ℝ) : Set (Bool×J → ℝ) :=
  {r | ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ,X.PosSemidef ∧ X.trace≤B ∧
    ∀ b j,X (Sum.inl b) (Sum.inr j)=r (b,j)}

theorem twoHubCompletionSet_convex (B : ℝ) : Convex ℝ (twoHubCompletionSet (J:=J) B) := by
  intro r hr s hs a b ha hb hab
  obtain ⟨X,hX,htr,hXe⟩ := hr
  obtain ⟨Y,hY,htrY,hYe⟩ := hs
  refine ⟨a • X+b • Y,(hX.smul ha).add (hY.smul hb),?_,?_⟩
  · rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
    calc
      _ ≤ a*B+b*B := add_le_add (mul_le_mul_of_nonneg_left htr ha) (mul_le_mul_of_nonneg_left htrY hb)
      _ = B := by rw [← add_mul,hab,one_mul]
  · intro c j
    change a*X (Sum.inl c) (Sum.inr j)+b*Y (Sum.inl c) (Sum.inr j)=
      a*r (c,j)+b*s (c,j)
    rw [hXe,hYe]

theorem twoHub_adaptive_upper (r : Bool×J → ℝ) (hr : ∀ i,|r i|≤1) :
    ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ,X.PosSemidef ∧
      X.trace≤twoHubWorstCost (Fintype.card J) ∧
      ∀ b j,X (Sum.inl b) (Sum.inr j)=r (b,j) :=
  unit_box_of_corners _ (twoHubCompletionSet_convex _) twoHub_sign_completion_upper r hr

/-- If a balanced sign partition is provided, the robust upper bound is
also necessary. The partition exists for every Fin m. -/
theorem twoHub_adaptive_exact_of_balanced (s : J → Bool)
    (hs : (plusLeaves s).card=Fintype.card J/2) (B : ℝ) :
    (∀ r : Bool×J → ℝ,(∀ i,|r i|≤1) →
      ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ,X.PosSemidef ∧ X.trace≤B ∧
        ∀ b j,X (Sum.inl b) (Sum.inr j)=r (b,j)) ↔
    twoHubWorstCost (Fintype.card J)≤B := by
  constructor
  · intro h
    let r : Bool×J → ℝ := fun p => if p.1 then (if s p.2 then 1 else -1) else 1
    have hr (i : Bool×J) : |r i|≤1 := by
      rcases i with ⟨b,j⟩
      cases b <;> cases h : s j <;> simp [r,h]
    obtain ⟨X,hX,htr,hXe⟩ := h r hr
    have hb := twoHub_pattern_trace_lower s X hX
      (fun j => by simpa [r] using hXe false j)
      (fun j => by simpa [r] using hXe true j)
    have hm : (minusLeaves s).card=Fintype.card J-Fintype.card J/2 := by
      have h' := twoHub_partition s
      omega
    unfold twoHubCost at hb
    rw [hs,hm] at hb
    exact hb.trans htr
  · intro hb r hr
    obtain ⟨X,hX,htr,hXe⟩ := twoHub_adaptive_upper r hr
    exact ⟨X,hX,htr.trans hb,hXe⟩

end ThetaSDP
