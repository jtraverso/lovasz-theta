module
public import Poisson.BlockLaw
public import Poisson.Envelope
public import Poisson.LawCriterion

@[expose] public section
open scoped BigOperators
open PoissonMatching
namespace PoissonRoute

/-- There are d+1 parts. An edge records its vertex in the first part and one in
    each of the other d parts. A sample consists of d independent permutations. -/
abbrev TranEdge (n d : ℕ) := Fin n × (Fin d → Fin n)
abbrev TranSample (n d : ℕ) := Fin d → Equiv.Perm (Fin n)

def transMatching {n d : ℕ} (σ : TranSample n d) : Finset (TranEdge n d) :=
  Finset.univ.image (fun x => (x, fun j => σ j x))

def transDisjoint {n d : ℕ} (x y : TranEdge n d) : Prop :=
  x.1 ≠ y.1 ∧ ∀ j, x.2 j ≠ y.2 j

@[simp] theorem mem_transMatching {n d : ℕ} (σ : TranSample n d) (x : TranEdge n d) :
    x ∈ transMatching σ ↔ ∀ j, σ j x.1 = x.2 j := by
  constructor
  · intro hx
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx
    cases x with
    | mk z f =>
      cases hy
      simp
  · intro h
    exact Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, Prod.ext rfl (funext h)⟩

theorem transMatching_pairwise {n d : ℕ} (σ : TranSample n d) :
    pairCompatible transDisjoint (transMatching σ) := by
  intro x hx y hy hxy
  have hx' := (mem_transMatching σ x).mp hx
  have hy' := (mem_transMatching σ y).mp hy
  have hfirst : x.1 ≠ y.1 := by
    intro h
    apply hxy
    apply Prod.ext h
    funext j
    rw [← hx' j, ← hy' j, h]
  refine ⟨hfirst, fun j h => hfirst ((σ j).injective ?_)⟩
  exact (hx' j).trans (h.trans (hy' j).symm)

private def projection {n d : ℕ} (T : Finset (TranEdge n d))
    (hT : pairCompatible transDisjoint T) : T ↪ Fin n where
  toFun x := x.val.1
  inj' x y h := by
    apply Subtype.ext
    by_contra hne
    exact (hT _ x.property _ y.property hne).1 h

private def projectionAt {n d : ℕ} (T : Finset (TranEdge n d))
    (hT : pairCompatible transDisjoint T) (j : Fin d) : T ↪ Fin n where
  toFun x := x.val.2 j
  inj' x y h := by
    apply Subtype.ext
    by_contra hne
    exact (hT _ x.property _ y.property hne).2 j h

private def goodColumn {n d : ℕ} (T : Finset (TranEdge n d))
    (hT : pairCompatible transDisjoint T) (j : Fin d) : Set (Equiv.Perm (Fin n)) :=
  (permRestriction (projection T hT)) ⁻¹' {projectionAt T hT j}

private def transColumnEquiv {n d : ℕ} (T : Finset (TranEdge n d))
    (hT : pairCompatible transDisjoint T) :
    {σ : TranSample n d // T ⊆ transMatching σ} ≃ (∀ j : Fin d, goodColumn T hT j) where
  toFun σ j := ⟨σ.val j, by
    change permRestriction (projection T hT) (σ.val j) = projectionAt T hT j
    apply DFunLike.ext
    intro x
    exact (mem_transMatching σ.val x.val).mp (σ.property x.property) j⟩
  invFun g := ⟨fun j => (g j).val, by
    intro x hx
    apply (mem_transMatching _ _).mpr
    intro j
    have h : permRestriction (projection T hT) (g j).val = projectionAt T hT j := (g j).property
    exact DFunLike.congr_fun h (⟨x,hx⟩ : T)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem trans_count {n d : ℕ} (T : Finset (TranEdge n d))
    (hT : pairCompatible transDisjoint T) :
    Nat.card {σ : TranSample n d // T ⊆ transMatching σ} * n.descFactorial T.card ^ d =
      Nat.card (TranSample n d) := by
  classical
  have hj (j : Fin d) :
      Nat.card (goodColumn T hT j) * n.descFactorial T.card = Nat.card (Equiv.Perm (Fin n)) := by
    have h := uniform_restriction_count (projection T hT) ({projectionAt T hT j} : Set (T ↪ Fin n))
    simpa [goodColumn, Nat.card_eq_fintype_card, Fintype.card_embedding_eq] using h
  calc
    _ = (∏ j : Fin d, Nat.card (goodColumn T hT j)) * ∏ _j : Fin d, n.descFactorial T.card := by
      rw [Nat.card_congr (transColumnEquiv T hT), Nat.card_pi]
      simp
    _ = ∏ _j : Fin d, Nat.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun j _ => hj j)
    _ = _ := by rw [Nat.card_fun]; simp

noncomputable def transLaw (n d : ℕ) (_ : TranSample n d) : ℝ :=
  1 / (Fintype.card (TranSample n d) : ℝ)

theorem trans_inclusion {n d : ℕ} (T : Finset (TranEdge n d))
    [Decidable (pairCompatible transDisjoint T)] :
    inclusionMass (transLaw n d) transMatching T =
      if pairCompatible transDisjoint T then (1:ℝ) / (n.descFactorial T.card : ℝ)^d else 0 := by
  classical
  unfold inclusionMass transLaw
  by_cases hT : pairCompatible transDisjoint T
  · rw [ite_eq_left hT, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hk : T.card ≤ n := by
      simpa using Fintype.card_le_of_injective _ (projection T hT).injective
    have hn : (0:ℝ) < Fintype.card (TranSample n d) := by exact_mod_cast Fintype.card_pos
    have hd : (0:ℝ) < (n.descFactorial T.card : ℝ)^d := by
      exact pow_pos (by exact_mod_cast (Nat.descFactorial_pos.mpr hk)) d
    have hc := trans_count T hT
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card] at hc
    have hreal : ((Finset.univ.filter (fun σ : TranSample n d => T ⊆ transMatching σ)).card : ℝ)
          * (n.descFactorial T.card : ℝ)^d = (Fintype.card (TranSample n d) : ℝ) := by
      exact_mod_cast hc
    rw [mul_one_div, div_eq_div_iff hn.ne' hd.ne']
    simpa using hreal
  · rw [ite_eq_right hT]
    apply Finset.sum_eq_zero
    intro σ _
    rw [ite_eq_right]
    intro hs
    exact hT (fun x hx y hy hxy => transMatching_pairwise σ x (hs hx) y (hs hy) hxy)

/-- Sharp threshold for the uniform transversal matching, supplied with a
    maximum disjoint marked subfamily witnessing its rank. Here d=q−1. -/
theorem transversal_poisson_iff {n d : ℕ} (hn : 0 < n)
    (H K : Finset (TranEdge n d)) (hKH : K ⊆ H)
    (hK : pairCompatible transDisjoint K)
    (hrank : ∀ T ⊆ H, pairCompatible transDisjoint T → T.card ≤ K.card)
    (hs : 0 < K.card) :
    PoissonOn (transLaw n d) transMatching H (1 / (n:ℝ)^d) ↔
      ((K.card : ℝ)-1) * (n:ℝ)^d ≤ (K.card : ℝ) * ((n-1 : ℕ):ℝ)^d := by
  classical
  have hsn : K.card ≤ n := by
    simpa using Fintype.card_le_of_injective _ (projection K hK).injective
  let B : ℕ → ℝ := fun i => ((n-i : ℕ):ℝ)^d
  have h0 : 0 < B 0 := by
    dsimp [B]
    exact pow_pos (by exact_mod_cast hn) _
  have hB (i : ℕ) : 0 ≤ B i := by dsimp [B]; positivity
  have hp (i : ℕ) (hi : i < K.card) : 0 < B i := by
    dsimp [B]
    exact pow_pos (by exact_mod_cast (show 0 < n-i by omega)) _
  have step (j : ℕ) (hj : j+1 < K.card) :
      B j - B (j+1) ≤ B 0 - B 1 := by
    have hfit : 1 * (j+1) ≤ n := by omega
    simpa [B] using reverse_step_loss (power_convexSteps d) hfit
  have hinc (T : Finset (TranEdge n d)) (_hT : T ⊆ H) :
      inclusionMass (transLaw n d) transMatching T =
        if pairCompatible transDisjoint T then 1 / ∏ i ∈ Finset.range T.card, B i else 0 := by
    rw [trans_inclusion]
    by_cases h : pairCompatible transDisjoint T
    · simp only [ite_eq_left h]
      simp [B, Nat.descFactorial_eq_prod_range, Finset.prod_pow]
    · simp [h]
  simpa [B] using finite_law_poisson_iff (transLaw n d) transMatching H K
    transDisjoint B hKH hK hrank hs h0 hB hp step hinc

end PoissonRoute
