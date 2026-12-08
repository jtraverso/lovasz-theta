module

public import ThetaSDP.ChordalCompletion

/-! Reciprocal clique constraint and exact complete-split trace budget.
The lower bound uses the all-negative request; the upper construction
reserves a clique patch and compatible star patches separately. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal minus the all-ones rank-one matrix. -/
theorem diagonal_sub_ones_psd_iff (a : V → ℝ) (ha : ∀ i,0<a i) :
    (Matrix.diagonal a-allOnes).PosSemidef ↔ (∑ i,(a i)⁻¹)≤1 := by
  classical
  have hHerm : (Matrix.diagonal a-allOnes).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    by_cases he : i=j
    · subst j
      rfl
    · simp [Matrix.diagonal_apply,allOnes,he,Ne.symm he]
  have hq (z : V → ℝ) :
      pairing (Matrix.diagonal a-allOnes) (Matrix.vecMulVec z z) =
        (∑ i,a i*(z i)^2)-(∑ i,z i)^2 := by
    rw [pairing_sub_left,pairing_diagonal_left]
    have hJ : pairing allOnes (Matrix.vecMulVec z z)=(∑ i,z i)^2 := by
      unfold pairing allOnes
      simp only [Matrix.of_apply,Matrix.vecMulVec,one_mul,← Finset.mul_sum]
      rw [← Finset.sum_mul,pow_two]
    rw [hJ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.vecMulVec,pow_two]
  constructor
  · intro hp
    let z : V → ℝ := fun i => (a i)⁻¹
    have h := hp.dotProduct_mulVec_nonneg z
    rw [star_trivial,← pairing_vecMulVec,hq] at h
    have he : (∑ i,a i*(z i)^2)=∑ i,z i := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [z]
      field_simp [(ha i).ne']
    rw [he] at h
    by_contra! hn
    change 1<∑ i,z i at hn
    have hpos := mul_pos (show 0<∑ i,z i by linarith) (sub_pos.mpr hn)
    nlinarith only [h,hpos]
  · intro h
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm,?_⟩
    intro z
    rw [star_trivial,← pairing_vecMulVec,hq]
    let r : V → ℝ := fun i => Real.sqrt (a i)
    have hr (i : V) : 0<r i := Real.sqrt_pos.2 (ha i)
    have hrs (i : V) : (r i)^2=a i := Real.sq_sqrt (ha i).le
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun i => r i*z i) (fun i => (r i)⁻¹)
    have h1 : (∑ i,r i*z i*(r i)⁻¹)=∑ i,z i := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(hr i).ne']
    have h2 : (∑ i,(r i*z i)^2)=∑ i,a i*(z i)^2 := by
      simp_rw [mul_pow,hrs]
    have h3 : (∑ i,((r i)⁻¹)^2)=∑ i,(a i)⁻¹ := by
      simp_rw [inv_pow,hrs]
    rw [h1,h2,h3] at hc
    have hn : 0≤∑ i,a i*(z i)^2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (ha i).le (sq_nonneg _))
    have hh := mul_le_mul_of_nonneg_left h hn
    nlinarith only [hc,hh]

variable {P J : Type*} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]

/-- Complete-split pattern: all cross edges, all distinct hub pairs,
and no leaf-leaf constraints. -/
def completeSplitGraph (P J : Type*) : SimpleGraph (P⊕J) where
  Adj i j := match i,j with
    | Sum.inl p,Sum.inl q => p≠q
    | Sum.inl _,Sum.inr _ => True
    | Sum.inr _,Sum.inl _ => True
    | _,_ => False
  symm := ⟨by rintro (i|i) (j|j) <;> simp [ne_comm]⟩
  loopless := ⟨by rintro (i|i) <;> simp⟩

/-- Lower bound from the all-negative cross block and hub clique. -/
theorem completeSplit_negative_trace_lower
    (X : Matrix (P⊕J) (P⊕J) ℝ) (hp : X.PosSemidef)
    (hK : ∀ i j : P,i≠j → X (Sum.inl i) (Sum.inl j)= -1)
    (hI : ∀ i : P,∀ j : J,X (Sum.inl i) (Sum.inr j)= -1) :
    (Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1)+
      2*(Fintype.card P:ℝ)*Real.sqrt (Fintype.card J:ℝ)≤X.trace := by
  classical
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  have he (i j : P⊕J) : X i j=∑ k,M k i*M k j := by
    rw [hM]
    simp [Matrix.mul_apply]
  let k : ℝ := Fintype.card P
  let m : ℝ := Fintype.card J
  let H : ℝ := ∑ i : P,X (Sum.inl i) (Sum.inl i)
  let L : ℝ := ∑ j : J,X (Sum.inr j) (Sum.inr j)
  let z : P⊕J → ℝ := fun a => ∑ i : P,M a (Sum.inl i)
  let A : ℝ := ∑ a,z a^2
  have hA : 0≤A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hL : 0≤L := Finset.sum_nonneg (fun _ _ => hp.diag_nonneg)
  have hsum : A=∑ i : P,∑ j : P,X (Sum.inl i) (Sum.inl j) := by
    unfold A z
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have hrow (i : P) : (∑ j : P,X (Sum.inl i) (Sum.inl j)) =
      X (Sum.inl i) (Sum.inl i)-(k-1) := by
    have hs := Finset.sum_erase_add (Finset.univ : Finset P)
      (fun j => X (Sum.inl i) (Sum.inl j)) (Finset.mem_univ i)
    have hh : (∑ j ∈ Finset.univ.erase i,X (Sum.inl i) (Sum.inl j)) =
        -(k-1) := by
      calc
        _ = ∑ j ∈ Finset.univ.erase i,(-1:ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hK i j (Ne.symm (Finset.mem_erase.mp hj).1)
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i)]
          have hk : 1≤Fintype.card P := Fintype.card_pos_iff.mpr ⟨i⟩
          rw [Finset.card_univ,Nat.cast_sub hk]
          simp [k]
    rw [hh] at hs
    linarith only [hs]
  have hH : A=H-k*(k-1) := by
    rw [hsum]
    simp_rw [hrow,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    dsimp [k,H]
    ring
  have hleaf (j : J) : k^2≤A*X (Sum.inr j) (Sum.inr j) := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (P⊕J))
      z (fun a => M a (Sum.inr j))
    have hcross : (∑ a : P⊕J,z a*M a (Sum.inr j))= -k := by
      unfold z
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [← he,hI,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      simp [k]
    have hd : (∑ a : P⊕J,(M a (Sum.inr j))^2)=X (Sum.inr j) (Sum.inr j) := by
      rw [he]
      simp [pow_two]
    rw [hcross,hd] at hc
    simpa [A,neg_sq] using hc
  have hprod : m*k^2≤A*L := by
    have hs := Finset.sum_le_sum (s:=(Finset.univ : Finset J)) (fun j _ => hleaf j)
    rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hs
    exact hs
  have hk : 0≤k := by dsimp [k]; positivity
  have hm : 0≤m := by dsimp [m]; positivity
  have hr := Real.sq_sqrt hm
  have hrs : 0≤Real.sqrt m := Real.sqrt_nonneg _
  have hbound : 2*k*Real.sqrt m≤A+L := by
    by_contra! hh
    have hpos := mul_pos (sub_pos.mpr hh) (show 0<2*k*Real.sqrt m+(A+L) by linarith)
    have hh' : (k*Real.sqrt m)^2=m*k^2 := by rw [mul_pow,hr,mul_comm]
    nlinarith only [hpos,hh',hprod,sq_nonneg (A-L)]
  have htr : X.trace=H+L := by
    change (∑ i : P⊕J,X i i)=_
    rw [Fintype.sum_sum_type]
  change k*(k-1)+2*k*Real.sqrt m≤X.trace
  linarith only [htr,hH,hbound]

/-- Upper construction for the complete split pattern. All leaves are
independent in each compatible star, so none changes a hub edge. -/
theorem completeSplit_reserved_upper [Nonempty P] :
    ∃ d : P⊕J → ℝ,
      (∑ i,d i)=(Fintype.card P:ℝ)*((Fintype.card P:ℝ)-1)+
        2*(Fintype.card P:ℝ)*Real.sqrt (Fintype.card J:ℝ) ∧
      ∀ T : Matrix (P⊕J) (P⊕J) ℝ,T.IsHermitian →
        (∀ i j,(completeSplitGraph P J).Adj i j → |T i j|≤1) →
        ∃ X : Matrix (P⊕J) (P⊕J) ℝ,X.PosSemidef ∧
          (∀ i,X i i=d i) ∧
          ∀ i j,(completeSplitGraph P J).Adj i j → X i j=T i j := by
  classical
  let G := completeSplitGraph P J
  let W : P → P⊕J → ℝ := fun _ => Sum.elim (fun _ => 0) (fun _ => 1)
  have hn (p : P) (i : P⊕J) : 0≤W p i := by cases i <;> simp [W]
  have hz (p : P) : W p (Sum.inl p)=0 := rfl
  have hc (p : P) (i j : P⊕J) (he : G.Adj i j)
      (_ : i≠Sum.inl p) (_ : j≠Sum.inl p) : W p i=0 ∨ W p j=0 := by
    cases i <;> cases j <;> simp [G,completeSplitGraph,W] at he ⊢
  obtain ⟨d,hd,hcomp⟩ := indexed_star_reserve_compose G Sum.inl W hn hz hc
  let k : ℝ := Fintype.card P
  let e : P⊕J → ℝ := Sum.elim (fun _ => k-1) (fun _ => 0)
  have hd' : (∑ i,d i)=2*k*Real.sqrt (Fintype.card J:ℝ) := by
    have hr (p : P) : (∑ j : P⊕J,(W p j)^2)=(Fintype.card J:ℝ) := by
      rw [Fintype.sum_sum_type]
      simp [W]
    simp_rw [hr] at hd
    simpa [k,Finset.sum_const,nsmul_eq_mul,mul_assoc] using hd
  have he' : (∑ i,e i)=k*(k-1) := by
    rw [Fintype.sum_sum_type]
    simp [e,k,Finset.sum_const,nsmul_eq_mul]
    <;> ring
  refine ⟨fun i => d i+e i,?_,?_⟩
  · rw [Finset.sum_add_distrib,hd',he']
    change 2*k*Real.sqrt (Fintype.card J:ℝ)+k*(k-1)=_
    ring
  · intro T hT ht
    let R : P → P⊕J → ℝ := fun p => Sum.elim (fun _ => 0) (fun j => T (Sum.inl p) (Sum.inr j))
    have hR (p : P) (i : P⊕J) : |R p i|≤W p i := by
      cases i with
      | inl i => simp [R,W]
      | inr j => exact ht _ _ (by trivial)
    obtain ⟨A,hA,hAd,hAe⟩ := hcomp R hR
    let F : Matrix (P⊕J) (P⊕J) ℝ := fun i j =>
      match i,j with
      | Sum.inl p,Sum.inl q => if p=q then 0 else 1
      | _,_ => 0
    let Z : Matrix (P⊕J) (P⊕J) ℝ := fun i j =>
      match i,j with
      | Sum.inl p,Sum.inl q => if p=q then 0 else T i j
      | _,_ => 0
    have hF : F.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      cases i <;> cases j <;> simp [F,ne_comm,eq_comm]
    have hnF (i j : P⊕J) : 0≤F i j := by
      cases i <;> cases j <;> simp [F] <;> split <;> norm_num
    have hZ : Z.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      have hh : T j i=T i j := by simpa using hT.apply i j
      cases i <;> cases j <;> simp [Z,eq_comm,hh]
    have hab (i j : P⊕J) : |Z i j|≤F i j := by
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          by_cases hij : i=j
          · simp [Z,F,hij]
          · simpa [Z,F,hij] using ht (Sum.inl i) (Sum.inl j) hij
        | inr j => simp [Z,F]
      | inr i => cases j <;> simp [Z,F]
    have hrows (i : P⊕J) : (∑ j,F i j)=e i := by
      rw [Fintype.sum_sum_type]
      cases i with
      | inl i =>
        have hh := Finset.sum_erase_add (Finset.univ : Finset P)
          (fun j => if i=j then (0:ℝ) else 1) (Finset.mem_univ i)
        have heq : (∑ j ∈ Finset.univ.erase i,if i=j then (0:ℝ) else 1)=
            ((Finset.univ.erase i).card:ℝ) := by
          calc
            _ = ∑ j ∈ Finset.univ.erase i,(1:ℝ) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [Ne.symm (Finset.mem_erase.mp hj).1]
            _ = _ := by simp
        rw [heq,if_pos rfl,add_zero] at hh
        have hk : 1≤Fintype.card P := Fintype.card_pos_iff.mpr ⟨i⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Nat.cast_sub hk] at hh
        simp [F,e,k,← hh]
      | inr i => simp [F,e]
    have hp : (Matrix.diagonal e-F).PosSemidef := by
      have hh := weighted_laplacian_psd F hF hnF
      simp_rw [hrows] at hh
      exact hh
    have hB := (robust_diagonal_center_psd_iff e F hF hnF).mpr hp Z hZ hab
    refine ⟨A+(Matrix.diagonal e+Z),hA.add hB,?_,?_⟩
    · intro i
      have hz' : Z i i=0 := by cases i <;> simp [Z]
      simp [hAd,hz',Matrix.diagonal_apply]
    · intro i j he
      have hne := he.ne
      change A i j+(Matrix.diagonal e+Z) i j=T i j
      rw [hAe i j he]
      change (∑ p, if i=Sum.inl p then R p j else if j=Sum.inl p then R p i else 0)+
        ((Matrix.diagonal e) i j+Z i j)=T i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          have hh : i≠j := he
          simp [R,Z,Matrix.diagonal_apply,hh,hne]
        | inr j => simp [R,Z,Matrix.diagonal_apply]
      | inr i =>
        cases j with
        | inl j =>
          have hh : T (Sum.inl j) (Sum.inr i)=T (Sum.inr i) (Sum.inl j) := by
            simpa using hT.apply (Sum.inr i) (Sum.inl j)
          simp [R,Z,Matrix.diagonal_apply,hh]
        | inr j => exact False.elim he

end ThetaSDP
