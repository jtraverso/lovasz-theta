import GraphPairCapacity

/-! # Homogeneous bounds for arbitrary rank-two finite Poisson laws

The coefficients are defined by the actual powerset-cardinality expansion of
each sampled state. For rank two the generating polynomial has degree at most
two, and its second coefficient is bounded directly by the positive Poisson
tests at zero. This proves assertion 2 of Corollary 4.4.
-/

open scoped BigOperators

namespace UnifiedPSD.RankTwoHomogeneous

open PoissonRankTwo GraphPairCapacity

noncomputable section

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

def pairTerm (s : Finset E) (a : E → ℝ) : ℝ :=
  if s.card = 2 then ∏ e ∈ s, a e else 0

def homogeneous (states : Ω → Finset E) (w : Ω → ℝ) (a : E → ℝ) (j : ℕ) : ℝ :=
  ∑ ω, w ω * ∑ T ∈ (states ω).powersetCard j, ∏ e ∈ T, a e

omit [Fintype E] in
theorem state_transform (s : Finset E) (hc : s.card ≤ 2) (a : E → ℝ) (t : ℝ) :
    (∏ e ∈ s, (1 + t * a e)) =
      1 + t * (∑ e ∈ s, a e) + t ^ 2 * pairTerm s a := by
  have hs : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hs with hzero | hone | htwo
  · have he : s = ∅ := Finset.card_eq_zero.mp hzero
    simp [he, pairTerm]
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hone
    simp [pairTerm]
  · obtain ⟨e, f, hne, rfl⟩ := Finset.card_eq_two.mp htwo
    simp [pairTerm, hne]
    ring

theorem expected_sum (states : Ω → Finset E) (z : E → ℝ)
    (law : FinitePoissonLaw states z) (a : E → ℝ) :
    (∑ ω, law.weight ω * ∑ e ∈ states ω, a e) = ∑ e, z e * a e := by
  have hsum : ∀ s : Finset E, (∑ e ∈ s, a e) =
      ∑ e, if e ∈ s then a e else 0 := by
    intro s
    simp
  simp_rw [hsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = (∑ ω, if e ∈ states ω then law.weight ω else 0) * a e := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases he : e ∈ states ω <;> simp [he]
    _ = _ := by rw [law.marginal]

theorem law_transform (states : Ω → Finset E) (hc : ∀ ω, (states ω).card ≤ 2)
    (z : E → ℝ) (law : FinitePoissonLaw states z) (a : E → ℝ) (t : ℝ) :
    (∑ ω, law.weight ω * ∏ e ∈ states ω, (1 + t * a e)) =
      1 + t * (∑ e, z e * a e) +
        t ^ 2 * (∑ ω, law.weight ω * pairTerm (states ω) a) := by
  have hterm : ∀ ω, law.weight ω * ∏ e ∈ states ω, (1 + t * a e) =
      law.weight ω + t * (law.weight ω * ∑ e ∈ states ω, a e) +
        t ^ 2 * (law.weight ω * pairTerm (states ω) a) := by
    intro ω
    rw [state_transform (states ω) (hc ω)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [law.normalized, expected_sum]

theorem quadratic_poisson_cap (s q : ℝ) (hs : 0 ≤ s)
    (h : ∀ t : ℝ, 0 ≤ t → 1 + t * s + t ^ 2 * q ≤ Real.exp (t * s)) :
    q ≤ s ^ 2 / 2 := by
  by_cases hs0 : s = 0
  · have h1 := h 1 (by norm_num)
    simp only [hs0, mul_zero, one_pow, one_mul, add_zero, Real.exp_zero] at h1
    rw [hs0]
    nlinarith
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hc : 4 * q / s ^ 2 ≤ 2 := quadratic_coefficient_le_two _ (by
      intro t ht
      have hscaled := h (2 * t / s) (div_nonneg (mul_nonneg (by norm_num) ht) hs)
      have hm : (2 * t / s) * s = 2 * t := by field_simp
      have hq : (2 * t / s) ^ 2 * q = (4 * q / s ^ 2) * t ^ 2 := by field_simp; ring
      rw [hm, hq] at hscaled
      exact hscaled)
    have hmul := (div_le_iff₀ (sq_pos_of_pos hspos)).mp hc
    linarith

theorem pairTerm_bound (states : Ω → Finset E) (hc : ∀ ω, (states ω).card ≤ 2)
    (z : E → ℝ) (law : FinitePoissonLaw states z)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    (∑ ω, law.weight ω * pairTerm (states ω) a) ≤ (∑ e, z e * a e) ^ 2 / 2 := by
  have hz : ∀ e, 0 ≤ z e := GeneralPairCapacity.finiteLaw_marginal_nonneg states z law
  apply quadratic_poisson_cap _ _ (Finset.sum_nonneg (fun e _ => mul_nonneg (hz e) (ha e)))
  intro t ht
  have h := law.poisson (fun e => t * a e) (fun e => mul_nonneg ht (ha e))
  rw [law_transform states hc z law] at h
  have heq : (∑ e, z e * (t * a e)) = t * ∑ e, z e * a e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  simpa only [heq] using h

theorem homogeneous_zero (states : Ω → Finset E) (z : E → ℝ)
    (law : FinitePoissonLaw states z) (a : E → ℝ) :
    homogeneous states law.weight a 0 = 1 := by
  simpa [homogeneous] using law.normalized

theorem homogeneous_one (states : Ω → Finset E) (z : E → ℝ)
    (law : FinitePoissonLaw states z) (a : E → ℝ) :
    homogeneous states law.weight a 1 = ∑ e, z e * a e := by
  simpa [homogeneous, Finset.powersetCard_one] using expected_sum states z law a

omit [Fintype E] [DecidableEq E] in
theorem state_homogeneous_two (s : Finset E) (hc : s.card ≤ 2) (a : E → ℝ) :
    (∑ T ∈ s.powersetCard 2, ∏ e ∈ T, a e) = pairTerm s a := by
  by_cases heq : s.card = 2
  · have hp : s.powersetCard 2 = {s} := by
      simpa only [heq] using Finset.powersetCard_self s
    simp [hp, pairTerm, heq]
  · have hlt : s.card < 2 := by omega
    rw [Finset.powersetCard_eq_empty.mpr hlt]
    simp [pairTerm, heq]

omit [Fintype E] [DecidableEq E] in
theorem homogeneous_two (states : Ω → Finset E) (hc : ∀ ω, (states ω).card ≤ 2)
    (w : Ω → ℝ) (a : E → ℝ) :
    homogeneous states w a 2 = ∑ ω, w ω * pairTerm (states ω) a := by
  unfold homogeneous
  simp_rw [state_homogeneous_two _ (hc _)]

omit [Fintype E] [DecidableEq E] in
theorem homogeneous_vanishes (states : Ω → Finset E) (hc : ∀ ω, (states ω).card ≤ 2)
    (w : Ω → ℝ) (a : E → ℝ) {j : ℕ} (hj : 2 < j) :
    homogeneous states w a j = 0 := by
  have hempty : ∀ ω, (states ω).powersetCard j = ∅ := fun ω =>
    Finset.powersetCard_eq_empty.mpr ((hc ω).trans_lt hj)
  simp [homogeneous, hempty]

/-- Every homogeneous degree of every finite rank-two Poisson law obeys the
Poisson bound after fixing the nonnegative activity vector. -/
theorem homogeneous_bounds (states : Ω → Finset E) (hc : ∀ ω, (states ω).card ≤ 2)
    (z : E → ℝ) (law : FinitePoissonLaw states z)
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (j : ℕ) :
    homogeneous states law.weight a j ≤ (∑ e, z e * a e) ^ j / (j.factorial : ℝ) := by
  by_cases hj0 : j = 0
  · subst j
    simp [homogeneous_zero states z law a]
  by_cases hj1 : j = 1
  · subst j
    simp [homogeneous_one states z law a]
  by_cases hj2 : j = 2
  · subst j
    rw [homogeneous_two states hc]
    simpa using pairTerm_bound states hc z law a ha
  have hj : 2 < j := by omega
  rw [homogeneous_vanishes states hc law.weight a hj]
  apply div_nonneg
  · apply pow_nonneg
    exact Finset.sum_nonneg (fun e _ => mul_nonneg
      (GeneralPairCapacity.finiteLaw_marginal_nonneg states z law e) (ha e))
  · positivity

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Corollary 4.4(2), with the actual graph's edge and matching state spaces. -/
theorem graph_homogeneous_bounds (hnu : matchingNumber G ≤ 2)
    (z : G.edgeSet → ℝ) (law : FinitePoissonLaw (fun s : MatchingState G => s.val) z)
    (a : G.edgeSet → ℝ) (ha : ∀ e, 0 ≤ a e) (j : ℕ) :
    homogeneous (fun s : MatchingState G => s.val) law.weight a j ≤
      (∑ e, z e * a e) ^ j / (j.factorial : ℝ) :=
  homogeneous_bounds _ (fun s : MatchingState G =>
    (matchingNumber_le_iff G 2).mp hnu s.val s.property)
    z law a ha j

end

end UnifiedPSD.RankTwoHomogeneous
