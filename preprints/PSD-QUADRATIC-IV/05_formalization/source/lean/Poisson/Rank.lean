module

public import Poisson.Equipartition
public import Poisson.Transversal

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

noncomputable def compatibleSubfamilies {E : Type*} [DecidableEq E]
    (R : E → E → Prop) (H : Finset E) : Finset (Finset E) := by
  classical
  exact H.powerset.filter (pairCompatible R)

/-- Intrinsic rank of an observed family. The empty family has rank zero. -/
noncomputable def disjointRank {E : Type*} [DecidableEq E]
    (R : E → E → Prop) (H : Finset E) : ℕ :=
  (compatibleSubfamilies R H).sup Finset.card

private theorem mem_compatibleSubfamilies {E : Type*} [DecidableEq E]
    (R : E → E → Prop) (H T : Finset E) :
    T ∈ compatibleSubfamilies R H ↔ T ⊆ H ∧ pairCompatible R T := by
  classical
  simp [compatibleSubfamilies]

theorem rank_witness {E : Type*} [DecidableEq E] (R : E → E → Prop) (H : Finset E) :
    ∃ K ⊆ H, pairCompatible R K ∧ K.card = disjointRank R H ∧
      ∀ T ⊆ H, pairCompatible R T → T.card ≤ K.card := by
  classical
  have hne : (compatibleSubfamilies R H).Nonempty :=
    ⟨∅, (mem_compatibleSubfamilies R H _).mpr ⟨Finset.empty_subset _, by simp [pairCompatible]⟩⟩
  obtain ⟨K,hK,hmax⟩ :=
    Finset.exists_max_image (compatibleSubfamilies R H) Finset.card hne
  obtain ⟨hKH,hcomp⟩ := (mem_compatibleSubfamilies R H K).mp hK
  refine ⟨K,hKH,hcomp,?_,?_⟩
  · exact le_antisymm (Finset.le_sup hK) (Finset.sup_le hmax)
  · exact fun T hT hc => hmax T ((mem_compatibleSubfamilies R H T).mpr ⟨hT,hc⟩)

@[simp] theorem disjointRank_empty {E : Type*} [DecidableEq E] (R : E → E → Prop) :
    disjointRank R ∅ = 0 := by
  obtain ⟨K,hK,_,hk,_⟩ := rank_witness R ∅
  have he : K = ∅ := Finset.subset_empty.mp hK
  simpa [he] using hk.symm

theorem disjointRank_pos {E : Type*} [DecidableEq E] (R : E → E → Prop)
    {H : Finset E} (hH : H.Nonempty) : 0 < disjointRank R H := by
  classical
  obtain ⟨x,hx⟩ := hH
  have hs : pairCompatible R {x} := by
    intro i hi j hj hne
    simp only [Finset.mem_singleton] at hi hj
    exact (hne (hi.trans hj.symm)).elim
  have hmem := (mem_compatibleSubfamilies R H {x}).mpr ⟨Finset.singleton_subset_iff.mpr hx,hs⟩
  have hle : ({x} : Finset E).card ≤ disjointRank R H := Finset.le_sup hmem
  simp only [Finset.card_singleton] at hle
  omega

/-- A normalized finite uniform law gives transform exactly one on the empty observation. -/
theorem uniform_poisson_empty {Ω E : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq E]
    (M : Ω → Finset E) (p : ℝ) :
    PoissonOn (fun _ : Ω => (1:ℝ)/(Fintype.card Ω : ℝ)) M ∅ p := by
  intro a _
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [transform, nsmul_eq_mul, hcard]

/-- Sharp finite equipartition criterion, stated only in terms of H. -/
theorem equipartition_poisson_rank_iff {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (H : Finset (Block m q)) :
    PoissonOn rowWeight rowSample H (1 / blockProfile q m 0) ↔
      ((disjointRank blockDisjoint H : ℝ)-1) * blockProfile q m 0 ≤
      (disjointRank blockDisjoint H : ℝ) * blockProfile q m 1 := by
  classical
  by_cases hH : H = ∅
  · subst H
    rw [disjointRank_empty]
    constructor
    · intro _
      have : 0 ≤ blockProfile q m 0 := by unfold blockProfile; positivity
      simp only [Nat.cast_zero, zero_sub, neg_one_mul, zero_mul]
      linarith
    · intro _
      change PoissonOn (fun _ : Equiv.Perm (Fin m × Fin q) =>
        1 / (Nat.card (Equiv.Perm (Fin m × Fin q)) : ℝ)) rowSample ∅ _
      rw [Nat.card_eq_fintype_card]
      exact uniform_poisson_empty (@rowSample m q) (1 / blockProfile q m 0)
  · obtain ⟨K,hKH,hK,hcard,hmax⟩ := rank_witness blockDisjoint H
    have hpos := disjointRank_pos blockDisjoint (Finset.nonempty_iff_ne_empty.mpr hH)
    rw [← hcard] at hpos ⊢
    exact equipartition_poisson_iff hq hm H K hKH hK hmax hpos

/-- Sharp finite transversal criterion for d independent permutations and any H. -/
theorem transversal_poisson_rank_iff {n d : ℕ} (hn : 0 < n) (H : Finset (TranEdge n d)) :
    PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d) ↔
      ((disjointRank transDisjoint H : ℝ)-1) * (n:ℝ)^d ≤
      (disjointRank transDisjoint H : ℝ) * ((n-1 : ℕ):ℝ)^d := by
  classical
  by_cases hH : H = ∅
  · subst H
    rw [disjointRank_empty]
    constructor
    · intro _
      have hh : 0 ≤ (n:ℝ)^d := by positivity
      simp only [Nat.cast_zero, zero_sub, neg_one_mul, zero_mul]
      linarith
    · intro _
      exact uniform_poisson_empty transMatching (1 / (n:ℝ)^d)
  · obtain ⟨K,hKH,hK,hcard,hmax⟩ := rank_witness transDisjoint H
    have hpos := disjointRank_pos transDisjoint (Finset.nonempty_iff_ne_empty.mpr hH)
    rw [← hcard] at hpos ⊢
    exact transversal_poisson_iff hn H K hKH hK hmax hpos

private theorem second_block_count_lt {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    (q*m-1-q).choose (q-1) < (q*m-1).choose (q-1) := by
  let j := q*m-1-q
  have h2q := Nat.mul_le_mul_left q hm
  have hj : j+1 ≤ q*m-1 := by dsimp [j]; omega
  have hk : q-2 ≤ j := by dsimp [j]; omega
  have hpos := Nat.choose_pos hk
  have hpas := Nat.choose_succ_succ' j (q-2)
  rw [show q-2+1=q-1 by omega] at hpas
  have hmon := Nat.choose_le_choose (q-1) hj
  change j.choose (q-1) < _
  omega

/-- The floor form of the sharp threshold for equipartitions. The division is in ℕ. -/
theorem equipartition_floor_iff {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (H : Finset (Block m q)) :
    PoissonOn rowWeight rowSample H (1 / blockProfile q m 0) ↔
      disjointRank blockDisjoint H ≤ (q*m-1).choose (q-1) /
        ((q*m-1).choose (q-1) - (q*m-1-q).choose (q-1)) := by
  let B₀ := (q*m-1).choose (q-1)
  let B₁ := (q*m-1-q).choose (q-1)
  let s := disjointRank blockDisjoint H
  have hlt : B₁ < B₀ := second_block_count_lt hq hm
  have h0 : blockProfile q m 0 = (B₀:ℝ) := by simp [blockProfile, B₀]
  have h1 : blockProfile q m 1 = (B₁:ℝ) := by simp [blockProfile, B₁]
  rw [equipartition_poisson_rank_iff hq hm H, h0, h1]
  change ((s:ℝ)-1)*(B₀:ℝ) ≤ (s:ℝ)*(B₁:ℝ) ↔ s ≤ B₀/(B₀-B₁)
  rw [Nat.le_div_iff_mul_le (show 0 < B₀-B₁ by omega)]
  have he (s : ℕ) : (s * (B₀-B₁) ≤ B₀) ↔ (s:ℝ)*((B₀:ℝ)-(B₁:ℝ)) ≤ B₀ := by
    rw [← Nat.cast_sub hlt.le, ← Nat.cast_mul]
    norm_cast
  rw [he]
  constructor <;> intro h <;> linarith

/-- Three equal classes: the uniform external transversal passes exactly up to ⌊n/2⌋. -/
theorem three_classes_half_iff {n : ℕ} (hn : 2 ≤ n) (H : Finset (TranEdge n 2)) :
    PoissonOn (transLaw n 2) transMatching H (1 / (n:ℝ)^2) ↔
      disjointRank transDisjoint H ≤ n/2 := by
  rw [transversal_poisson_rank_iff (by omega : 0 < n)]
  let s := disjointRank transDisjoint H
  have hpos : (0:ℝ) < 2*(n:ℝ)-1 := by
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  change ((s:ℝ)-1)*(n:ℝ)^2 ≤ (s:ℝ)*((n:ℝ)-1)^2 ↔ s ≤ n/2
  constructor
  · intro h
    by_contra! hs
    have ht : n+1 ≤ 2*s := by omega
    have ht' : (n:ℝ)+1 ≤ 2*(s:ℝ) := by exact_mod_cast ht
    have hmul := mul_le_mul_of_nonneg_right ht' hpos.le
    have htwo : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hmul, htwo, h]
  · intro hs
    have ht : 2*s ≤ n := by omega
    have ht' : 2*(s:ℝ) ≤ n := by exact_mod_cast ht
    have hmul := mul_le_mul_of_nonneg_right ht' (show (0:ℝ) ≤ n by positivity)
    have hs' : (0:ℝ) ≤ s := by positivity
    nlinarith only [hmul, hs']

/-- For perfect pairings of 2m labels, a marked full matching is exactly the obstruction. -/
theorem perfect_pairing_poisson_iff_no_marked_perfect {m : ℕ} (hm : 2 ≤ m)
    (H : Finset (Block m 2)) :
    PoissonOn rowWeight rowSample H (1 / blockProfile 2 m 0) ↔
      ¬ ∃ K ⊆ H, pairCompatible blockDisjoint K ∧ K.card = m := by
  rw [equipartition_floor_iff (by decide : 2 ≤ 2) hm]
  simp only [show 2-1=1 by decide, Nat.choose_one_right]
  have hden : 2*m-1-(2*m-1-2) = 2 := by omega
  rw [hden]
  obtain ⟨K,hKH,hK,hcard,hmax⟩ := rank_witness blockDisjoint H
  rw [← hcard]
  have hbound := block_rank_le (by decide : 0 < 2) K hK
  constructor
  · rintro hl ⟨T,hT,hc,he⟩
    have hle := hmax T hT hc
    omega
  · intro h
    by_contra! hn
    exact h ⟨K,hKH,hK,by omega⟩

end PoissonRoute
