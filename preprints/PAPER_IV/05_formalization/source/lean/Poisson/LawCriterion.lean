module

public import Poisson.Envelope
public import Poisson.Polynomial

@[expose] public section
open scoped BigOperators
open PoissonMatching

namespace PoissonRoute

/-- Uniform Poisson domination on a family of observed objects, for all nonnegative activities. -/
def PoissonOn {E Ω : Type*} [DecidableEq E] [Fintype Ω] (w : Ω → ℝ)
    (M : Ω → Finset E) (H : Finset E) (p : ℝ) : Prop :=
  ∀ a : E → ℝ, (∀ e, 0 ≤ a e) → transform w M H a ≤ Real.exp (p * ∑ e ∈ H, a e)

theorem poissonOn_empty {E Ω : Type*} [DecidableEq E] [Fintype Ω]
    (w : Ω → ℝ) (M : Ω → Finset E) (hw : ∑ u, w u = 1) (p : ℝ) :
    PoissonOn w M ∅ p := by
  intro a _
  simp [transform, hw]

private theorem pairCompatible_mono {E : Type*} {R : E → E → Prop}
    {T K : Finset E} (hTK : T ⊆ K) (hK : pairCompatible R K) : pairCompatible R T :=
  fun i hi j hj hij => hK i (hTK hi) j (hTK hj) hij

/-- Any finite marked family admits a largest pairwise-compatible subfamily. -/
theorem exists_maximum_support {E : Type*} [DecidableEq E] (H : Finset E)
    (R : E → E → Prop) :
    ∃ K ⊆ H, pairCompatible R K ∧ ∀ T ⊆ H, pairCompatible R T → T.card ≤ K.card := by
  classical
  let C := H.powerset.filter (pairCompatible R)
  have hC (S : Finset E) : S ∈ C ↔ S ⊆ H ∧ pairCompatible R S := by
    simp [C]
  have hzero : (∅ : Finset E) ∈ C := (hC _).mpr
    ⟨Finset.empty_subset _, by simp [pairCompatible]⟩
  obtain ⟨K, hK, hmax⟩ := C.exists_max_image Finset.card ⟨∅, hzero⟩
  exact ⟨K, ((hC _).mp hK).1, ((hC _).mp hK).2,
    fun T hT hD => hmax T ((hC _).mpr ⟨hT,hD⟩)⟩

theorem profilePolynomial_quadratic_lower {B : ℕ → ℝ} {s : ℕ} (hs : 2 ≤ s)
    (hB : ∀ i, 0 ≤ B i) {t : ℝ} (ht : 0 ≤ t) :
    1 + ((s:ℝ)/B 0)*t + ((s.choose 2 : ℝ)/(B 0*B 1))*t^2 ≤ profilePolynomial B s t := by
  let term := fun r : ℕ => (s.choose r : ℝ) * t^r / ∏ i ∈ Finset.range r, B i
  have hsubset : Finset.range 3 ⊆ Finset.range (s+1) :=
    Finset.range_mono (by omega)
  have hle : (∑ r ∈ Finset.range 3, term r) ≤ ∑ r ∈ Finset.range (s+1), term r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
      intro r _ _
      exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg ht r))
        (Finset.prod_nonneg (fun i _ => hB i)))
  calc
    _ = ∑ r ∈ Finset.range 3, term r := by
      norm_num [term, Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose_one_right]
      ring
    _ ≤ _ := hle

section Law

variable {E Ω : Type*} [DecidableEq E] [Fintype Ω]

/-- A maximum disjoint support realizes the polynomial in the original observation family. -/
theorem attain_profile (w : Ω → ℝ) (M : Ω → Finset E)
    {H K : Finset E} (hKH : K ⊆ H) (B : ℕ → ℝ)
    (hinc : ∀ T ⊆ K, inclusionMass w M T = 1 / ∏ i ∈ Finset.range T.card, B i)
    (t : ℝ) :
    transform w M H (fun e => if e ∈ K then t else 0) = profilePolynomial B K.card t := by
  classical
  rw [transform_restrict_zero w M hKH _ (by intro e _ he; simp [he])]
  have heq : transform w M K (fun e => if e ∈ K then t else 0) =
      transform w M K (fun _ => t) := by
    unfold transform
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun e he => by simp [he]
  rw [heq, transform_constant_on_disjoint w M K
    (fun r : ℕ => (1 : ℝ) / ∏ i ∈ Finset.range r, B i) t hinc]
  unfold profilePolynomial
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The positive-test bound is equivalent to the explicit second-order test, for a
finite model with the prescribed joint inclusion probabilities and decreasing losses. -/
theorem finite_law_poisson_iff
    (w : Ω → ℝ) (M : Ω → Finset E) (H K : Finset E)
    (R : E → E → Prop) [DecidablePred (pairCompatible R)]
    (B : ℕ → ℝ) (hKH : K ⊆ H) (hK : pairCompatible R K)
    (hrank : ∀ T ⊆ H, pairCompatible R T → T.card ≤ K.card)
    (hs : 0 < K.card) (h0 : 0 < B 0) (hB : ∀ i, 0 ≤ B i)
    (hpos : ∀ i < K.card, 0 < B i)
    (hstep : ∀ j, j + 1 < K.card → B j - B (j+1) ≤ B 0 - B 1)
    (hinc : ∀ T ⊆ H, inclusionMass w M T =
      if pairCompatible R T then 1 / ∏ i ∈ Finset.range T.card, B i else 0) :
    PoissonOn w M H (1 / B 0) ↔
      ((K.card : ℝ)-1) * B 0 ≤ (K.card : ℝ) * B 1 := by
  classical
  have hsR : (0:ℝ) < K.card := by exact_mod_cast hs
  constructor
  · intro hZ
    by_cases hs1 : K.card = 1
    · simpa [hs1] using hB 1
    have hs2 : 2 ≤ K.card := by omega
    have hb1 := hpos 1 hs2
    have hfun (t : ℝ) (ht : 0 < t) :
        profilePolynomial B K.card t ≤ Real.exp (((K.card : ℝ)/B 0)*t) := by
      let a := fun e => if e ∈ K then t else (0:ℝ)
      have ha : ∀ e, 0 ≤ a e := by intro e; dsimp [a]; split_ifs <;> linarith
      have ha_sum : (∑ e ∈ H, a e) = (K.card:ℝ)*t := by
        calc
          _ = ∑ e ∈ K, a e := (Finset.sum_subset hKH (fun e _ h => by simp [a,h])).symm
          _ = ∑ _e ∈ K, t := Finset.sum_congr rfl fun e he => by simp [a,he]
          _ = _ := by simp [nsmul_eq_mul]
      have hprof := attain_profile w M hKH B (fun T hT => by
        rw [hinc T (hT.trans hKH), ite_eq_left (pairCompatible_mono hT hK)]) t
      have hh := hZ a ha
      rw [ha_sum] at hh
      calc
        _ = transform w M H a := hprof.symm
        _ ≤ Real.exp (1 / B 0 * ((K.card:ℝ)*t)) := hh
        _ = _ := by congr 1; ring
    have hc := second_coefficient_necessary (profilePolynomial B K.card)
      ((K.card:ℝ)/B 0) ((K.card.choose 2 : ℝ)/(B 0*B 1))
      (div_nonneg hsR.le h0.le)
      (fun t ht => profilePolynomial_quadratic_lower hs2 hB ht.le) hfun
    have hquad : (K.card.choose 2 : ℝ) * (2 * B 0^2) ≤
        (K.card:ℝ)^2 * (B 0 * B 1) := by
      rw [div_pow, div_div] at hc
      have h := (div_le_div_iff₀ (mul_pos h0 hb1)
        (mul_pos (pow_pos h0 2) (by norm_num : (0:ℝ)<2))).mp hc
      linear_combination h
    apply le_of_mul_le_mul_left _ (mul_pos hsR h0)
    rw [Nat.cast_choose_two] at hquad
    linear_combination hquad
  · intro hcrit a ha
    let α := fun r : ℕ => 1 / ∏ i ∈ Finset.range r, B i
    have hα : ∀ r, 0 ≤ α r := fun r =>
      div_nonneg zero_le_one (Finset.prod_nonneg (fun i _ => hB i))
    let A := ∑ e ∈ H, a e
    let t := A / (K.card:ℝ)
    have ht : 0 ≤ t := div_nonneg (Finset.sum_nonneg (fun e _ => ha e)) hsR.le
    have hend := transform_le_envelope w M H R K.card hrank a ha α hα hinc
    have htrunc : (∑ r ∈ Finset.range (H.card+1), α r * ((K.card.choose r : ℝ)*t^r)) =
        ∑ r ∈ Finset.range (K.card+1), α r * ((K.card.choose r : ℝ)*t^r) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by have := Finset.card_le_card hKH; omega)) ?_
      intro r _ hr
      have hz : K.card < r := by simp only [Finset.mem_range] at hr; omega
      simp [Nat.choose_eq_zero_of_lt hz]
    have hfac := (profile_factorial_iff hs h0 hB hstep).mpr hcrit
    have he := profilePolynomial_upper h0 hpos ht hfac
    calc
      _ ≤ ∑ r ∈ Finset.range (H.card+1), α r * ((K.card.choose r : ℝ)*t^r) := hend
      _ = _ := htrunc
      _ = profilePolynomial B K.card t := by
        unfold profilePolynomial
        exact Finset.sum_congr rfl fun r _ => by dsimp [α]; ring
      _ ≤ Real.exp ((K.card:ℝ)/B 0*t) := he
      _ = _ := by
        congr 1
        dsimp [t,A]
        field_simp [ne_of_gt hsR, ne_of_gt h0]

end Law
end PoissonRoute
