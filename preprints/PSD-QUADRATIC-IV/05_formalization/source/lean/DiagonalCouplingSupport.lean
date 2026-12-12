import TwoMomentReduction
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-coordinate reduction for diagonal quadratic couplings

The scalar reconstruction treats repeated diagonal entries directly. At a
pole, the eigenvector equation forces the coupled coordinate to vanish;
no perturbation to distinct diagonal entries is used.
-/

open scoped BigOperators

namespace UnifiedPSD.DiagonalCouplingSupport

open TwoMomentReduction

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normSq (u : ι → ℝ) : ℝ := ∑ i, (u i) ^ 2

def diagonalValue (a u : ι → ℝ) : ℝ := ∑ i, a i * (u i) ^ 2

def coupling (d u v : ι → ℝ) : ℝ := ∑ i, d i * u i * v i

def objective (a b d : ι → ℝ) (c : ℝ) (u v : ι → ℝ) : ℝ :=
  diagonalValue a u + (diagonalValue b v + c * (coupling d u v) ^ 2)

def jointSupport (u v : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => u i ≠ 0 ∨ v i ≠ 0)

def coordinate (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0

omit [DecidableEq ι] in
theorem exists_nonzero_of_normSq_one (u : ι → ℝ) (hu : normSq u = 1) :
    ∃ i, u i ≠ 0 := by
  by_contra h
  push Not at h
  simp [normSq, h] at hu

theorem normSq_coordinate (i : ι) : normSq (coordinate i) = 1 := by
  simp [normSq, coordinate]

theorem diagonalValue_coordinate (a : ι → ℝ) (i : ι) :
    diagonalValue a (coordinate i) = a i := by
  simp [diagonalValue, coordinate, mul_ite]

theorem coupling_coordinate (d : ι → ℝ) (i j : ι) :
    coupling d (coordinate i) (coordinate j) = if i = j then d i else 0 := by
  by_cases h : i = j
  · subst j
    simp [coupling, coordinate, mul_ite]
  · simp [coupling, coordinate, mul_ite, h, Ne.symm h]

theorem jointSupport_coordinate_card (i j : ι) :
    (jointSupport (coordinate i) (coordinate j)).card ≤ 2 := by
  have hs : jointSupport (coordinate i) (coordinate j) ⊆ {i, j} := by
    intro k hk
    have hh := (Finset.mem_filter.mp hk).2
    by_cases hki : k = i
    · simp [hki]
    · have hkj : k = j := by
        by_contra hkj
        simp [coordinate, hki, hkj] at hh
      simp [hkj]
  exact (Finset.card_le_card hs).trans Finset.card_le_two

omit [DecidableEq ι] in
/-- A unit vector's diagonal value is bounded by a coordinate on its own
positive squared support, including when the weights have either sign. -/
theorem exists_supported_coordinate_ge (a u : ι → ℝ) (hu : normSq u = 1) :
    ∃ i, u i ≠ 0 ∧ diagonalValue a u ≤ a i := by
  by_contra h
  push Not at h
  have hs : diagonalValue a u < ∑ i, diagonalValue a u * (u i) ^ 2 := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : u i = 0
      · simp [hi]
      · exact (mul_lt_mul_of_pos_right (h i hi) (sq_pos_of_ne_zero hi)).le
    · obtain ⟨i, hi⟩ := exists_nonzero_of_normSq_one u hu
      exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right (h i hi) (sq_pos_of_ne_zero hi)⟩
  rw [← Finset.mul_sum] at hs
  change diagonalValue a u < diagonalValue a u * normSq u at hs
  rw [hu, mul_one] at hs
  exact (lt_irrefl _ hs)

omit [DecidableEq ι] in
/-- Multiplying the actual coordinate eigenvector equation by the unit
vector gives its exact coupled quadratic value. -/
theorem stationary_value (b d u v : ι → ℝ) (c μ : ℝ) (hv : normSq v = 1)
    (heigen : ∀ i, (μ - b i) * v i = c * d i * u i * coupling d u v) :
    diagonalValue b v + c * (coupling d u v) ^ 2 = μ := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => congrArg (fun x : ℝ => x * v i) (heigen i))
  have hl (i : ι) : (μ - b i) * v i * v i = μ * (v i) ^ 2 - b i * (v i) ^ 2 := by ring
  have hr (i : ι) : c * d i * u i * coupling d u v * v i =
      (c * coupling d u v) * (d i * u i * v i) := by ring
  simp_rw [hl, hr] at hs
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  change μ * normSq v - diagonalValue b v = (c * coupling d u v) * coupling d u v at hs
  rw [hv, mul_one] at hs
  nlinarith

theorem two_supported_uncoupled (a b d u v : ι → ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1) :
    ∃ u' v' : ι → ℝ, normSq u' = 1 ∧ normSq v' = 1 ∧
      objective a b d 0 u v ≤ objective a b d 0 u' v' ∧ (jointSupport u' v').card ≤ 2 := by
  obtain ⟨i, hi, hia⟩ := exists_supported_coordinate_ge a u hu
  obtain ⟨j, hj, hjb⟩ := exists_supported_coordinate_ge b v hv
  refine ⟨coordinate i, coordinate j, normSq_coordinate i, normSq_coordinate j, ?_,
    jointSupport_coordinate_card i j⟩
  simp only [objective, zero_mul, add_zero, diagonalValue_coordinate]
  exact add_le_add hia hjb

/-- The zero-coupling eigenvector case is resolved by coordinate vectors;
the one-dimensional eigenspace case forces the selected u-coordinate away
from its nonzero coupled coordinate. -/
theorem two_supported_zero_coupling (a b d u v : ι → ℝ) (c μ : ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1)
    (hη : coupling d u v = 0)
    (heigen : ∀ i, (μ - b i) * v i = c * d i * u i * coupling d u v) :
    ∃ u' v' : ι → ℝ, normSq u' = 1 ∧ normSq v' = 1 ∧
      objective a b d c u v ≤ objective a b d c u' v' ∧ (jointSupport u' v').card ≤ 2 := by
  obtain ⟨i, hui, hai⟩ := exists_supported_coordinate_ge a u hu
  have hdiag (j : ι) (hvj : v j ≠ 0) : b j = μ := by
    have he : (μ - b j) * v j = 0 := by simpa only [hη, mul_zero] using heigen j
    have hz := (mul_eq_zero.mp he).resolve_right hvj
    linarith
  have hchoose : ∃ j, b j = μ ∧ (i ≠ j ∨ d i = 0) := by
    by_cases hd : d i = 0
    · obtain ⟨j, hj⟩ := exists_nonzero_of_normSq_one v hv
      exact ⟨j, hdiag j hj, Or.inr hd⟩
    · have hex : ∃ j, v j ≠ 0 ∧ i ≠ j := by
        by_contra hn
        push Not at hn
        have hout (j : ι) (hji : j ≠ i) : v j = 0 := by
          by_contra hj
          exact hji (hn j hj).symm
        have hvi : v i ≠ 0 := by
          intro hi
          have hz : ∀ j, v j = 0 := by
            intro j
            by_cases hji : j = i
            · simpa only [hji] using hi
            · exact hout j hji
          simp [normSq, hz] at hv
        have he : coupling d u v = d i * u i * v i := by
          unfold coupling
          apply Finset.sum_eq_single i
          · intro j hj hji
            simp [hout j hji]
          · intro hn
            exact (hn (Finset.mem_univ i)).elim
        exact mul_ne_zero (mul_ne_zero hd hui) hvi (he.symm.trans hη)
      obtain ⟨j, hvj, hij⟩ := hex
      exact ⟨j, hdiag j hvj, Or.inl hij⟩
  obtain ⟨j, hbj, hgood⟩ := hchoose
  have hm : coupling d (coordinate i) (coordinate j) = 0 := by
    rw [coupling_coordinate]
    rcases hgood with hne | hz
    · simp [hne]
    · by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact hz
      · rw [ite_eq_right hij]
  refine ⟨coordinate i, coordinate j, normSq_coordinate i, normSq_coordinate j, ?_,
    jointSupport_coordinate_card i j⟩
  rw [objective, stationary_value b d u v c μ hv heigen, objective,
    diagonalValue_coordinate, diagonalValue_coordinate, hbj, hm]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  linarith

/-- Nonzero coupling is reduced by the explicitly proved two-moment LP.
The reconstruction remains valid at repeated diagonal entries and poles
whose diagonal-coupling coefficient is zero. -/
theorem two_supported_nonzero_coupling (a b d u v : ι → ℝ) (c μ : ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1) (hc : c ≠ 0)
    (hη : coupling d u v ≠ 0)
    (heigen : ∀ i, (μ - b i) * v i = c * d i * u i * coupling d u v) :
    ∃ u' v' : ι → ℝ, normSq u' = 1 ∧ normSq v' = 1 ∧
      objective a b d c u v ≤ objective a b d c u' v' ∧ (jointSupport u' v').card ≤ 2 := by
  let p : ι → ℝ := fun i => (u i) ^ 2
  let β : ι → ℝ := fun i => c * (d i) ^ 2 / (μ - b i)
  have hp : ∀ i, 0 ≤ p i := fun i => sq_nonneg _
  have hpole (i : ι) (hi : μ - b i = 0) : d i * u i = 0 := by
    have he := heigen i
    rw [hi, zero_mul] at he
    have hh : (c * coupling d u v) * (d i * u i) = 0 := by
      calc
        _ = c * d i * u i * coupling d u v := by ring
        _ = 0 := he.symm
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hc hη)
  have hβpoint (i : ι) : β i * p i * coupling d u v = d i * u i * v i := by
    by_cases hi : μ - b i = 0
    · simp [β, hi, hpole i hi]
    · have hvi : v i = c * d i * u i * coupling d u v / (μ - b i) := by
        apply (eq_div_iff hi).mpr
        nlinarith only [heigen i]
      rw [hvi]
      dsimp [β, p]
      ring
  have hβscale : linearValue β p * coupling d u v = coupling d u v := by
    unfold linearValue
    rw [Finset.sum_mul]
    simp_rw [hβpoint]
    rfl
  have hβ : linearValue β p = 1 :=
    mul_right_cancel₀ hη (by simpa only [one_mul] using hβscale)
  obtain ⟨q, hq, hqm, hqβ, hqa, hqs, hqc⟩ := exists_two_supported a β p hp
  have hqmass : (∑ i, q i) = 1 := hqm.trans hu
  have hqmoment : linearValue β q = 1 := hqβ.trans hβ
  have hqzero (i : ι) (hi : p i = 0) : q i = 0 := by
    by_contra hn
    have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hn)
    have hpi := (Finset.mem_filter.mp (hqs
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hqi⟩))).2
    linarith
  let u' : ι → ℝ := fun i => Real.sqrt (q i)
  have husq (i : ι) : (u' i) ^ 2 = q i := Real.sq_sqrt (hq i)
  have hunorm : normSq u' = 1 := by
    simpa only [normSq, husq] using hqmass
  have hau : diagonalValue a u' = linearValue a q := by
    unfold diagonalValue linearValue
    simp only [husq]
  have hpole' (i : ι) (hi : μ - b i = 0) : d i * u' i = 0 := by
    by_cases hd : d i = 0
    · simp [hd]
    · have hui : u i = 0 := (mul_eq_zero.mp (hpole i hi)).resolve_left hd
      have hpz : p i = 0 := by simp [p, hui]
      simp [u', hqzero i hpz]
  let w : ι → ℝ := fun i => d i * u' i / (μ - b i)
  have hwden (i : ι) : (μ - b i) * w i = d i * u' i := by
    by_cases hi : μ - b i = 0
    · simp [hi, hpole' i hi]
    · dsimp [w]
      field_simp
  have hcw : c * coupling d u' w = 1 := by
    calc
      c * coupling d u' w = linearValue β q := by
        unfold coupling linearValue
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [w, β]
        calc
          c * (d i * u' i * (d i * u' i / (μ - b i))) =
              (c * (d i) ^ 2 / (μ - b i)) * (u' i) ^ 2 := by ring
          _ = _ := by rw [husq]
      _ = 1 := hqmoment
  have hwne : ∃ i, w i ≠ 0 := by
    by_contra hn
    push Not at hn
    simp [coupling, hn] at hcw
  have hwmass : 0 < normSq w := by
    obtain ⟨i, hi⟩ := hwne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
  let s : ℝ := Real.sqrt (normSq w)
  have hs : 0 < s := Real.sqrt_pos.mpr hwmass
  have hssq : s ^ 2 = normSq w := Real.sq_sqrt hwmass.le
  let v' : ι → ℝ := fun i => w i / s
  have hvnorm : normSq v' = 1 := by
    calc
      normSq v' = (∑ i, (w i) ^ 2) / s ^ 2 := by
        simp only [normSq, v', div_pow, Finset.sum_div]
      _ = normSq w / normSq w := by rw [hssq]; rfl
      _ = 1 := div_self (ne_of_gt hwmass)
  have hvη : coupling d u' v' = coupling d u' w / s := by
    unfold coupling
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [v']
    ring
  have heigen' (i : ι) : (μ - b i) * v' i = c * d i * u' i * coupling d u' v' := by
    rw [hvη]
    have hci : c * d i * u' i * coupling d u' w = d i * u' i := by
      calc
        _ = (d i * u' i) * (c * coupling d u' w) := by ring
        _ = _ := by rw [hcw, mul_one]
    calc
      (μ - b i) * v' i = ((μ - b i) * w i) / s := by dsimp [v']; ring
      _ = (d i * u' i) / s := by rw [hwden]
      _ = (c * d i * u' i * coupling d u' w) / s := by rw [hci]
      _ = c * d i * u' i * (coupling d u' w / s) := by ring
  have hsupport : jointSupport u' v' ⊆ positiveSupport q := by
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hn
    have hqz : q i = 0 := le_antisymm (le_of_not_gt hn) (hq i)
    have huz : u' i = 0 := by simp [u', hqz]
    have hvz : v' i = 0 := by simp [v', w, huz]
    exact hh.elim (fun h => h huz) (fun h => h hvz)
  refine ⟨u', v', hunorm, hvnorm, ?_, (Finset.card_le_card hsupport).trans hqc⟩
  rw [objective, stationary_value b d u v c μ hv heigen, objective,
    stationary_value b d u' v' c μ hvnorm heigen', hau]
  change linearValue a p + μ ≤ linearValue a q + μ
  linarith only [hqa]

/-- A unit eigenvector pair always has a no-worse pair on at most two
coordinates, with no simplicity assumption on the diagonal entries. -/
theorem two_supported_of_stationary (a b d u v : ι → ℝ) (c μ : ℝ)
    (hu : normSq u = 1) (hv : normSq v = 1)
    (heigen : ∀ i, (μ - b i) * v i = c * d i * u i * coupling d u v) :
    ∃ u' v' : ι → ℝ, normSq u' = 1 ∧ normSq v' = 1 ∧
      objective a b d c u v ≤ objective a b d c u' v' ∧ (jointSupport u' v').card ≤ 2 := by
  by_cases hc : c = 0
  · subst c
    exact two_supported_uncoupled a b d u v hu hv
  · by_cases hη : coupling d u v = 0
    · exact two_supported_zero_coupling a b d u v c μ hu hv hη heigen
    · exact two_supported_nonzero_coupling a b d u v c μ hu hv hc hη heigen

end

end UnifiedPSD.DiagonalCouplingSupport
