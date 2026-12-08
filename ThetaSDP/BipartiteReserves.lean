module

public import ThetaSDP.TwoHubAdaptive

/-! Common-diagonal lower bound for two hubs, using a mixed pair of
leaf types and averaging over pairs. General complete-bipartite
upper construction uses indexed compatible star reserves. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {P J : Type*} [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]

def crossGraph (P J : Type*) : SimpleGraph (P ⊕ J) where
  Adj i j := match i,j with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _,_ => False
  symm := ⟨by rintro (i|i) (j|j) <;> simp⟩
  loopless := ⟨by rintro (i|i) <;> simp⟩

/-- Reserve a common diagonal for every complete bipartite cross block. -/
theorem bipartite_reserved_upper :
    ∃ d : P⊕J → ℝ,
      (∑ i,d i)=2*(Fintype.card P:ℝ)*Real.sqrt (Fintype.card J:ℝ) ∧
      ∀ r : P×J → ℝ,(∀ i,|r i|≤1) →
        ∃ X : Matrix (P⊕J) (P⊕J) ℝ,X.PosSemidef ∧
          (∀ i,X i i=d i) ∧
          ∀ p j,X (Sum.inl p) (Sum.inr j)=r (p,j) := by
  classical
  let G := crossGraph P J
  let W : P → P⊕J → ℝ := fun _ => Sum.elim (fun _ => 0) (fun _ => 1)
  have hn (p : P) (i : P⊕J) : 0≤W p i := by
    cases i <;> simp [W]
  have hz (p : P) : W p (Sum.inl p)=0 := rfl
  have hcompat (p : P) (i j : P⊕J) (h : G.Adj i j)
      (_ : i≠Sum.inl p) (_ : j≠Sum.inl p) : W p i=0 ∨ W p j=0 := by
    cases i <;> cases j <;> simp [G,crossGraph,W] at h ⊢
  obtain ⟨d,hd,hcomp⟩ := indexed_star_reserve_compose G Sum.inl W hn hz hcompat
  refine ⟨d,?_,?_⟩
  · have hrow (p : P) : (∑ j : P⊕J,(W p j)^2)=(Fintype.card J:ℝ) := by
      rw [Fintype.sum_sum_type]
      simp [W]
    simp_rw [hrow] at hd
    simpa [Finset.sum_const,nsmul_eq_mul,mul_assoc] using hd
  · intro r hr
    let R : P → P⊕J → ℝ := fun p => Sum.elim (fun _ => 0) (fun j => r (p,j))
    have hR (p : P) (i : P⊕J) : |R p i|≤W p i := by
      cases i with
      | inl i => simp [R,W]
      | inr j => exact hr (p,j)
    obtain ⟨X,hX,hXd,hXe⟩ := hcomp R hR
    refine ⟨X,hX,hXd,?_⟩
    intro p j
    have h : G.Adj (Sum.inl p) (Sum.inr j) := by trivial
    rw [hXe _ _ h]
    simp [R]

/-- In any mixed pair of leaves the common diagonal must pay at least
four square roots of the leaf cardinality after the pair is rescaled. -/
theorem twoHub_mixed_pair_budget (X : Matrix (Bool⊕J) (Bool⊕J) ℝ)
    (hp : X.PosSemidef) (j k : J) (m : ℝ) (hm : 0≤m)
    (h0j : X (Sum.inl false) (Sum.inr j)=1)
    (h1j : X (Sum.inl true) (Sum.inr j)=1)
    (h0k : X (Sum.inl false) (Sum.inr k)=1)
    (h1k : X (Sum.inl true) (Sum.inr k)= -1) :
    4*Real.sqrt m ≤ X (Sum.inl false) (Sum.inl false)+X (Sum.inl true) (Sum.inl true)+
      (m/2)*(X (Sum.inr j) (Sum.inr j)+X (Sum.inr k) (Sum.inr k)) := by
  classical
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  have he (i j : Bool⊕J) : X i j=∑ k,M k i*M k j := by
    rw [hM]
    simp [Matrix.mul_apply]
  let A : ℝ := ∑ k : Bool⊕J,(M k (Sum.inl false)+M k (Sum.inl true))^2
  let D : ℝ := ∑ k : Bool⊕J,(M k (Sum.inl false)-M k (Sum.inl true))^2
  have hA : 0≤A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0≤D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum : A+D=2*(X (Sum.inl false) (Sum.inl false)+X (Sum.inl true) (Sum.inl true)) := by
    dsimp [A,D]
    rw [← Finset.sum_add_distrib,he (Sum.inl false) (Sum.inl false),
      he (Sum.inl true) (Sum.inl true),← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hj : 4≤A*X (Sum.inr j) (Sum.inr j) := by
    have hq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bool⊕J))
      (fun k => M k (Sum.inl false)+M k (Sum.inl true)) (fun k => M k (Sum.inr j))
    have hcross : (∑ k : Bool⊕J,(M k (Sum.inl false)+M k (Sum.inl true))*M k (Sum.inr j))=2 := by
      simp_rw [add_mul,Finset.sum_add_distrib,← he]
      rw [h0j,h1j]
      norm_num
    have hd : (∑ k : Bool⊕J,(M k (Sum.inr j))^2)=X (Sum.inr j) (Sum.inr j) := by
      rw [he]
      simp [pow_two]
    change (∑ k : Bool⊕J,(M k (Sum.inl false)+M k (Sum.inl true))*M k (Sum.inr j))^2≤A*∑ k,(M k (Sum.inr j))^2 at hq
    rw [hcross,hd] at hq
    norm_num at hq ⊢
    exact hq
  have hk : 4≤D*X (Sum.inr k) (Sum.inr k) := by
    have hq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bool⊕J))
      (fun l => M l (Sum.inl false)-M l (Sum.inl true)) (fun l => M l (Sum.inr k))
    have hcross : (∑ l : Bool⊕J,(M l (Sum.inl false)-M l (Sum.inl true))*M l (Sum.inr k))=2 := by
      simp_rw [sub_mul,Finset.sum_sub_distrib,← he]
      rw [h0k,h1k]
      norm_num
    have hd : (∑ l : Bool⊕J,(M l (Sum.inr k))^2)=X (Sum.inr k) (Sum.inr k) := by
      rw [he]
      simp [pow_two]
    change (∑ l : Bool⊕J,(M l (Sum.inl false)-M l (Sum.inl true))*M l (Sum.inr k))^2≤D*∑ l,(M l (Sum.inr k))^2 at hq
    rw [hcross,hd] at hq
    norm_num at hq ⊢
    exact hq
  have h1 := mul_le_mul_of_nonneg_left hj (show 0≤m/2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hk (show 0≤m/2 by positivity)
  have ha := twice_sqrt_le_half_add A ((m/2)*X (Sum.inr j) (Sum.inr j)) (m/2) hA
    (mul_nonneg (by positivity) hp.diag_nonneg) (by positivity) (by linarith only [h1])
  have hd := twice_sqrt_le_half_add D ((m/2)*X (Sum.inr k) (Sum.inr k)) (m/2) hD
    (mul_nonneg (by positivity) hp.diag_nonneg) (by positivity) (by linarith only [h2])
  have he' : 2*(m/2)=m := by ring
  rw [he'] at ha hd
  linarith only [ha,hd,hsum]

/-- Averaging over ordered distinct leaf pairs removes the assumption
of a uniform reserved diagonal. -/
theorem twoHub_reserved_lower (d : Bool⊕J → ℝ)
    (hm : 2≤Fintype.card J)
    (hcomp : ∀ r : Bool×J → ℝ,(∀ i,|r i|≤1) →
      ∃ X : Matrix (Bool⊕J) (Bool⊕J) ℝ,X.PosSemidef ∧
        (∀ i,X i i=d i) ∧ ∀ b j,X (Sum.inl b) (Sum.inr j)=r (b,j)) :
    4*Real.sqrt (Fintype.card J:ℝ)≤∑ i,d i := by
  classical
  let m : ℝ := Fintype.card J
  let H : ℝ := d (Sum.inl false)+d (Sum.inl true)
  let L : ℝ := ∑ j : J,d (Sum.inr j)
  let c := 4*Real.sqrt m
  have hm' : 2≤m := by
    dsimp [m]
    exact_mod_cast hm
  have hpair (j k : J) (hne : j≠k) :
      c≤H+(m/2)*(d (Sum.inr j)+d (Sum.inr k)) := by
    let r : Bool×J → ℝ := fun p => if p.1 && decide (p.2=k) then -1 else 1
    have hr (p : Bool×J) : |r p|≤1 := by simp [r]; split <;> norm_num
    obtain ⟨X,hX,hXd,hXe⟩ := hcomp r hr
    have h := twoHub_mixed_pair_budget X hX j k m (by linarith)
      (by simpa [r] using hXe false j)
      (by simpa [r,hne] using hXe true j)
      (by simpa [r] using hXe false k)
      (by simpa [r] using hXe true k)
    simp_rw [hXd] at h
    exact h
  have hrow (j : J) :
      (m-1)*c ≤ (m-1)*H+(m/2)*((m-1)*d (Sum.inr j)+(L-d (Sum.inr j))) := by
    have h := Finset.sum_le_sum (s:=Finset.univ.erase j)
      (fun k hk => hpair j k (Ne.symm (Finset.mem_erase.mp hk).1))
    have hcard : ((Finset.univ.erase j).card:ℝ)=m-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Nat.cast_sub (by omega : 1≤Fintype.card J)]
      simp [m]
    have hsum : (∑ k∈Finset.univ.erase j,d (Sum.inr k))=L-d (Sum.inr j) := by
      have hh := Finset.sum_erase_add (Finset.univ : Finset J)
        (fun k => d (Sum.inr k)) (Finset.mem_univ j)
      change (∑ k∈Finset.univ.erase j,d (Sum.inr k))+d (Sum.inr j)=L at hh
      linarith
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h
    rw [hcard,hsum] at h
    linarith only [h]
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset J)) (fun j _ => hrow j)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum] at h
  change m*((m-1)*c)≤m*((m-1)*H)+(m/2)*((m-1)*L+(m*L-L)) at h
  have hfact : 0<m*(m-1) := mul_pos (by linarith) (by linarith)
  have hmul : (m*(m-1))*c ≤ (m*(m-1))*(H+L) := by nlinarith only [h]
  have hbound := le_of_mul_le_mul_left hmul hfact
  have htrace : (∑ i : Bool⊕J,d i)=H+L := by
    rw [Fintype.sum_sum_type]
    have hb : (Finset.univ : Finset Bool)={false,true} := by decide
    simp [hb,H,L]
    <;> ring
  rw [htrace]
  exact hbound

theorem twoHub_reserved_exact (B : ℝ) (hm : 2≤Fintype.card J) :
    (∃ d : Bool⊕J → ℝ,(∑ i,d i)=B ∧
      ∀ r : Bool×J → ℝ,(∀ i,|r i|≤1) →
        ∃ X : Matrix (Bool⊕J) (Bool⊕J) ℝ,X.PosSemidef ∧
          (∀ i,X i i=d i) ∧ ∀ b j,X (Sum.inl b) (Sum.inr j)=r (b,j)) ↔
    4*Real.sqrt (Fintype.card J:ℝ)≤B := by
  constructor
  · rintro ⟨d,hd,h⟩
    have h' := twoHub_reserved_lower d hm h
    rwa [hd] at h'
  · intro hB
    obtain ⟨d,hd,hcomp⟩ := bipartite_reserved_upper (P:=Bool) (J:=J)
    have hd' : (∑ i,d i)=4*Real.sqrt (Fintype.card J:ℝ) := by
      norm_num at hd ⊢
      exact hd
    let a := B-∑ i,d i
    have ha : 0≤a := by rw [show a=B-∑ i,d i from rfl,hd']; linarith
    let e : Bool⊕J → ℝ := fun i => if i=Sum.inl false then a else 0
    have he : 0≤e := fun i => by by_cases hi : i=Sum.inl false <;> simp [e,hi,ha]
    refine ⟨fun i => d i+e i,?_,?_⟩
    · rw [Finset.sum_add_distrib]
      simp [e,a]
    · intro r hr
      obtain ⟨X,hX,hXd,hXe⟩ := hcomp r hr
      refine ⟨X+Matrix.diagonal e,hX.add (Matrix.PosSemidef.diagonal he),?_,?_⟩
      · intro i
        simp [hXd,Matrix.diagonal_apply]
      · intro b j
        simp [hXe,Matrix.diagonal_apply]

end ThetaSDP
