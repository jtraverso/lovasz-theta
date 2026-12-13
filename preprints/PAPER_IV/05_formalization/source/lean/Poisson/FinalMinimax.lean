module
public import Poisson.SharpObstruction

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- The binomial basis is triangular on the integers from zero to a fixed cutoff. -/
private theorem expand_binomial_score (φ : ℕ → ℝ) (s : ℕ) :
    ∃ c : ℕ → ℝ, ∀ k ≤ s, φ k = ∑ r ∈ Finset.range (s+1), c r * (k.choose r : ℝ) := by
  induction s with
  | zero =>
      refine ⟨fun _ => φ 0, ?_⟩
      intro k hk
      have : k = 0 := by omega
      simp [this]
  | succ s ih =>
      obtain ⟨c,hc⟩ := ih
      let a := φ (s+1) - ∑ r ∈ Finset.range (s+1), c r * ((s+1).choose r : ℝ)
      let b := Function.update c (s+1) a
      refine ⟨b, ?_⟩
      intro k hk
      have he : (∑ r ∈ Finset.range (s+1), b r * (k.choose r : ℝ)) =
          ∑ r ∈ Finset.range (s+1), c r * (k.choose r : ℝ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        simp [b,Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hr))]
      rw [Finset.sum_range_succ, he]
      by_cases h : k = s+1
      · subst k
        simp [b,a]
      · have hk' : k ≤ s := by omega
        simpa [Nat.choose_eq_zero_of_lt (show k < s+1 by omega)] using hc k hk'

/-- The expected payoff for a test of size cutoff, expressed in binomial
coordinates. Only the observed sizes up to the cutoff enter the expansion. -/
private theorem row_score_expansion {m q : ℕ} (hq : 0 < q)
    (F : Finset (Block m q)) (hF : pairCompatible blockDisjoint F)
    (φ c : ℕ → ℝ)
    (hc : ∀ k ≤ F.card, φ k = ∑ r ∈ Finset.range (F.card+1), c r * (k.choose r : ℝ)) :
    (∑ σ, rowWeight σ * φ ((F ∩ rowSample σ).card)) =
      ∑ r ∈ Finset.range (F.card+1), c r * ((F.card.choose r : ℝ) /
        ∏ i ∈ Finset.range r, blockProfile q m i) := by
  simp_rw [show ∀ σ, φ ((F ∩ rowSample σ).card) =
    ∑ r ∈ Finset.range (F.card+1), c r * (((F ∩ rowSample σ).card.choose r : ℕ) : ℝ) from
    fun σ => hc _ (Finset.card_le_card Finset.inter_subset_left)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← uniform_test_binomial_moment_partial hq F hF r, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun σ _ => mul_left_comm _ _ _)

/-- Uniformly tested compatible block families have an intersection distribution
depending only on their cardinality. This includes arbitrary real scores. -/
theorem uniform_partial_hit_score_eq {m q : ℕ} (hq : 0 < q)
    (F G : Finset (Block m q)) (hF : pairCompatible blockDisjoint F)
    (hG : pairCompatible blockDisjoint G) (hk : F.card = G.card) (φ : ℕ → ℝ) :
    (∑ σ, rowWeight σ * φ ((F ∩ rowSample σ).card)) =
    ∑ σ, rowWeight σ * φ ((G ∩ rowSample σ).card) := by
  obtain ⟨c,hc⟩ := expand_binomial_score φ F.card
  rw [row_score_expansion hq F hF φ c hc,
    row_score_expansion hq G hG φ c (hk ▸ hc), hk]

/-- Equalizing the value of a uniform test yields both the extremal lower
bound and an attaining sampler. Normalization alone suffices on the given
support because the averaging identity also holds for signed weights. -/
private theorem minimax_of_constant_row {m q : ℕ} {Ω : Type*} [Fintype Ω]
    (S : Ω → Finset (Block m q)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1)
    (φ : ℕ → ℝ) (v : ℝ)
    (hrow : ∀ F : Finset (Block m q), IsUnorderedPartition F →
      (∑ σ, rowWeight σ * φ ((F ∩ rowSample σ).card)) = v) :
    (∃ F : Finset (Block m q), IsUnorderedPartition F ∧
      v ≤ ∑ ω, w ω * φ ((S ω ∩ F).card)) ∧
    (∀ F : Finset (Block m q), IsUnorderedPartition F →
      (∑ σ, rowWeight σ * φ ((rowSample σ ∩ F).card)) = v) := by
  classical
  constructor
  · let f (σ : Equiv.Perm (Fin m × Fin q)) := ∑ ω, w ω * φ ((S ω ∩ rowSample σ).card)
    have hav : (∑ σ, rowWeight σ * f σ) = v := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ ω, w ω * ∑ σ, rowWeight σ * φ ((S ω ∩ rowSample σ).card) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun σ _ => mul_left_comm _ _ _)
        _ = ∑ ω, w ω * v := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : w ω = 0
          · simp [h]
          · rw [hrow _ (hS ω h)]
        _ = v := by rw [← Finset.sum_mul, hw, one_mul]
    obtain ⟨σ,_,hmax⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
    refine ⟨rowSample σ, rowSample_partition σ, ?_⟩
    have hn : (∑ τ : Equiv.Perm (Fin m × Fin q), rowWeight τ) = 1 := by
      simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul]
    calc
      v = ∑ τ, rowWeight τ * f τ := hav.symm
      _ ≤ ∑ τ, rowWeight τ * f σ := Finset.sum_le_sum (fun τ hτ =>
        mul_le_mul_of_nonneg_left (hmax τ hτ) (by unfold rowWeight; positivity))
      _ = f σ := by rw [← Finset.sum_mul, hn, one_mul]
  · intro F hF
    simpa only [Finset.inter_comm] using hrow F hF

/-- The uniform equipartition is minimax for every real payoff of the hit count,
including each tail and each atom. The reference partition may be chosen freely. -/
theorem partition_hit_score_minimax {m q : ℕ} (hq : 0 < q)
    (φ : ℕ → ℝ) (G : Finset (Block m q)) (hG : IsUnorderedPartition G)
    {Ω : Type*} [Fintype Ω] (S : Ω → Finset (Block m q)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1) :
    (∃ F : Finset (Block m q), IsUnorderedPartition F ∧
      (∑ σ, rowWeight σ * φ ((G ∩ rowSample σ).card)) ≤
        ∑ ω, w ω * φ ((S ω ∩ F).card)) ∧
    (∀ F : Finset (Block m q), IsUnorderedPartition F →
      (∑ σ, rowWeight σ * φ ((rowSample σ ∩ F).card)) =
      ∑ σ, rowWeight σ * φ ((G ∩ rowSample σ).card)) := by
  apply minimax_of_constant_row S w hS hw
  intro F hF
  exact uniform_partial_hit_score_eq hq F G hF.1 hG.1
    ((unorderedPartition_card hq hF).trans (unorderedPartition_card hq hG).symm) φ

/-- The exact hit polynomial of any compatible family under a uniform
equipartition. The real base may have either sign. -/
theorem uniform_partial_hit_polynomial {m q : ℕ} (hq : 0 < q)
    (F : Finset (Block m q)) (hF : pairCompatible blockDisjoint F) (t : ℝ) :
    (∑ σ, rowWeight σ * t^((F ∩ rowSample σ).card)) =
      ∑ r ∈ Finset.range (F.card+1), (t-1)^r * ((F.card.choose r : ℝ) /
        ∏ i ∈ Finset.range r, blockProfile q m i) := by
  apply row_score_expansion hq F hF (fun k => t^k) (fun r => (t-1)^r)
  intro k hk
  calc
    t^k = (t-1+1)^k := by rw [sub_add_cancel]
    _ = ∑ r ∈ Finset.range (k+1), (t-1)^r*(k.choose r : ℝ) := by
      simp only [add_pow, one_pow, mul_one]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
      intro r _ hr
      simp [Nat.choose_eq_zero_of_lt (show k < r by
        simp only [Finset.mem_range] at hr
        omega)]

/-- On all equipartitions the minimax positive transform, or generating
function at any real base, has one exact finite-sum value. -/
theorem partition_hit_polynomial_minimax {m q : ℕ} (hq : 0 < q)
    (t : ℝ) {Ω : Type*} [Fintype Ω] (S : Ω → Finset (Block m q)) (w : Ω → ℝ)
    (hS : ∀ ω, w ω ≠ 0 → IsUnorderedPartition (S ω)) (hw : ∑ ω, w ω = 1) :
    (∃ F : Finset (Block m q), IsUnorderedPartition F ∧
      (∑ r ∈ Finset.range (m+1), (t-1)^r * ((m.choose r : ℝ) /
        ∏ i ∈ Finset.range r, blockProfile q m i)) ≤
        ∑ ω, w ω * t^((S ω ∩ F).card)) ∧
    (∀ F : Finset (Block m q), IsUnorderedPartition F →
      (∑ σ, rowWeight σ * t^((rowSample σ ∩ F).card)) =
      ∑ r ∈ Finset.range (m+1), (t-1)^r * ((m.choose r : ℝ) /
        ∏ i ∈ Finset.range r, blockProfile q m i)) := by
  apply minimax_of_constant_row S w hS hw (fun k => t^k)
  intro F hF
  simpa only [unorderedPartition_card hq hF] using uniform_partial_hit_polynomial hq F hF.1 t

end PoissonRoute
