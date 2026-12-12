import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi

/-! # Read-two Hölder on independent coordinates

The estimate is obtained by integrating one independent coordinate at a
time. At most two nonconstant factors are present at each integration, so
ordinary Cauchy--Schwarz suffices.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace UnifiedPSD.ReadTwoHolder

noncomputable section

def L2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)

theorem L2_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ≥0∞) :
    L2 μ f ^ (2 : ℕ) = ∫⁻ x, f x ^ (2 : ℕ) ∂μ := by
  dsimp [L2]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  exact ENNReal.rpow_inv_natCast_pow (by norm_num) _

theorem L2_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (c : ℝ≥0∞) : L2 μ (fun _ => c) = c := by
  dsimp [L2]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  exact ENNReal.pow_rpow_inv_natCast (by norm_num) _

theorem integral_mul_le_L2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ≤ L2 μ f * L2 μ g := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simpa only [Pi.mul_apply, ENNReal.rpow_ofNat, L2] using hh

theorem integral_le_L2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) ≤ L2 μ f := by
  simpa only [mul_one, L2_const] using integral_mul_le_L2 μ hf (measurable_const (a := (1 : ℝ≥0∞)))

theorem small_product_le {I X : Type*} [DecidableEq I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset I) (hs : s.card ≤ 2)
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i ∈ s, f i x ∂μ) ≤ ∏ i ∈ s, L2 μ (f i) := by
  rcases show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega with hc | hc | hc
  · have he := Finset.card_eq_zero.mp hc
    simp [he]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    simpa only [Finset.prod_singleton] using integral_le_L2 μ (hf i)
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
    simpa only [Finset.prod_pair hij] using integral_mul_le_L2 μ (hf i) (hf j)

/-- A one-coordinate product bound, allowing any number of constant factors
and at most two factors which depend on the integrated coordinate. -/
theorem one_coordinate_le {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (s : Finset I) (hs : s.card ≤ 2) (f : I → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (c : I → ℝ≥0∞)
    (hconst : ∀ i, i ∉ s → ∀ x, f i x = c i) :
    (∫⁻ x, ∏ i, f i x ∂μ) ≤ ∏ i, L2 μ (f i) := by
  have hsplit (x : X) : (∏ i, f i x) = (∏ i ∈ sᶜ, c i) * ∏ i ∈ s, f i x := by
    rw [← Finset.prod_compl_mul_prod s]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact hconst i (Finset.mem_compl.mp hi) x
  have hnorm (i : I) (hi : i ∈ sᶜ) : L2 μ (f i) = c i := by
    have he : f i = fun _ => c i := funext (hconst i (Finset.mem_compl.mp hi))
    rw [he, L2_const]
  simp_rw [hsplit]
  rw [lintegral_const_mul _ (Finset.measurable_prod s (fun i _ => hf i))]
  rw [← Finset.prod_compl_mul_prod s]
  simp_rw [Finset.prod_congr rfl (fun i hi => hnorm i hi)]
  exact mul_le_mul' le_rfl (small_product_le μ s hs f hf)

theorem measurable_cons {n : ℕ} :
    Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  | succ j =>
    simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × (Fin n → ℝ) → (Fin n → ℝ)))

set_option backward.isDefEq.respectTransparency false in
theorem lintegral_pi_succ {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi μ) =
      ∫⁻ y, ∫⁻ z, f (Fin.cons z y) ∂μ 0 ∂Measure.pi (fun i => μ i.succ) := by
  have he := ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp hf
  have heq : (∫⁻ x, f x ∂Measure.pi μ) =
      ∫⁻ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2)
        ∂((μ 0).prod (Measure.pi (fun i => μ i.succ))) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq] using he.symm
  rw [heq]
  exact lintegral_prod_symm _ (hf.comp measurable_cons).aemeasurable

def DependsOn {n : ℕ} (s : Finset (Fin n)) (f : (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y

/-- Finner's read-two inequality for a finite product of real probability
spaces. The support condition is proved coordinate by coordinate and the
conclusion uses the original functions' full L² norms. -/
theorem read_two_fin {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ)
    (μ : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (f : I → (Fin n → ℝ) → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (S : I → Finset (Fin n)) (hdep : ∀ i, DependsOn (S i) (f i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ 2) :
    (∫⁻ x, ∏ i, f i x ∂Measure.pi μ) ≤ ∏ i, L2 (Measure.pi μ) (f i) := by
  induction n with
  | zero =>
    let z : Fin 0 → ℝ := Fin.elim0
    have he (i : I) : f i = fun _ => f i z := by
      funext x
      exact congrArg (f i) (Subsingleton.elim x z)
    have hnorm (i : I) : L2 (Measure.pi μ) (f i) = f i z := by
      rw [he i, L2_const]
    have hint : (∫⁻ x, ∏ i, f i x ∂Measure.pi μ) = ∏ i, f i z := by
      have hh : (fun x => ∏ i, f i x) = (fun _ => ∏ i, f i z) := by
        funext x
        rw [show x = z from Subsingleton.elim x z]
      rw [hh]
      simp
    rw [hint]
    simp only [hnorm, le_refl]
  | succ n ih =>
    let ν : Fin n → Measure ℝ := fun j => μ j.succ
    let g : I → (Fin n → ℝ) → ℝ≥0∞ :=
      fun i y => L2 (μ 0) (fun z => f i (Fin.cons z y))
    let T : I → Finset (Fin n) := fun i => Finset.univ.filter (fun j => j.succ ∈ S i)
    have hg : ∀ i, Measurable (g i) := by
      intro i
      have hjoint : Measurable (fun p : ℝ × (Fin n → ℝ) => f i (Fin.cons p.1 p.2) ^ (2 : ℕ)) :=
        ((hf i).comp measurable_cons).pow_const 2
      exact hjoint.lintegral_prod_left'.pow_const (1 / 2 : ℝ)
    have hTdep : ∀ i, DependsOn (T i) (g i) := by
      intro i x y hxy
      apply congrArg (fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ))
      apply lintegral_congr
      intro z
      change (f i (Fin.cons z x)) ^ (2 : ℕ) = (f i (Fin.cons z y)) ^ (2 : ℕ)
      rw [hdep i (Fin.cons z x) (Fin.cons z y) (by
        intro j hj
        cases j using Fin.cases with
        | zero => rfl
        | succ k => exact hxy k (by simpa [T] using hj))]
    have hTread : ∀ j, (Finset.univ.filter (fun i => j ∈ T i)).card ≤ 2 := by
      intro j
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hread j.succ
    have hnorm (i : I) : L2 (Measure.pi ν) (g i) = L2 (Measure.pi μ) (f i) := by
      have hi : (∫⁻ y, g i y ^ (2 : ℕ) ∂Measure.pi ν) =
          ∫⁻ x, f i x ^ (2 : ℕ) ∂Measure.pi μ := by
        simp_rw [g, L2_sq]
        exact (lintegral_pi_succ μ (fun x => f i x ^ (2 : ℕ)) ((hf i).pow_const 2)).symm
      exact congrArg (fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ)) hi
    calc
      (∫⁻ x, ∏ i, f i x ∂Measure.pi μ) =
          ∫⁻ y, ∫⁻ z, ∏ i, f i (Fin.cons z y) ∂μ 0 ∂Measure.pi ν :=
        lintegral_pi_succ μ _ (Finset.measurable_prod _ (fun i _ => hf i))
      _ ≤ ∫⁻ y, ∏ i, g i y ∂Measure.pi ν := by
        apply lintegral_mono
        intro y
        apply one_coordinate_le (μ 0) (Finset.univ.filter (fun i => 0 ∈ S i)) (hread 0)
          (fun i z => f i (Fin.cons z y))
          (fun i => (hf i).comp (measurable_cons.comp (measurable_id.prodMk measurable_const)))
          (fun i => f i (Fin.cons 0 y))
        intro i hi z
        have hi0 : (0 : Fin (n + 1)) ∉ S i := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
        apply hdep i
        intro j hj
        cases j using Fin.cases with
        | zero => exact (hi0 hj).elim
        | succ k => rfl
      _ ≤ ∏ i, L2 (Measure.pi ν) (g i) := ih ν g hg T hTdep hTread
      _ = ∏ i, L2 (Measure.pi μ) (f i) := Finset.prod_congr rfl (fun i _ => hnorm i)

/-- The same read-two estimate with arbitrary finite sets of factors and
independent real coordinates. -/
theorem read_two {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (f : I → (J → ℝ) → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (S : I → Finset J)
    (hdep : ∀ i x y, (∀ j ∈ S i, x j = y j) → f i x = f i y)
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ 2) :
    (∫⁻ x, ∏ i, f i x ∂Measure.pi μ) ≤ ∏ i, L2 (Measure.pi μ) (f i) := by
  let e := (Fintype.equivFin J).symm
  let φ := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e
  let ν : Fin (Fintype.card J) → Measure ℝ := fun j => μ (e j)
  let g : I → (Fin (Fintype.card J) → ℝ) → ℝ≥0∞ := fun i x => f i (φ x)
  let T : I → Finset (Fin (Fintype.card J)) := fun i =>
    Finset.univ.filter (fun j => e j ∈ S i)
  have hm : MeasurePreserving φ (Measure.pi ν) (Measure.pi μ) := measurePreserving_piCongrLeft μ e
  have hg : ∀ i, Measurable (g i) := fun i => (hf i).comp φ.measurable
  have hTdep : ∀ i, DependsOn (T i) (g i) := by
    intro i x y hxy
    apply hdep i
    intro j hj
    obtain ⟨k, rfl⟩ := e.surjective j
    simp only [φ, MeasurableEquiv.piCongrLeft_apply_apply]
    exact hxy k (by simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hj)
  have hTread : ∀ j, (Finset.univ.filter (fun i => j ∈ T i)).card ≤ 2 := by
    intro j
    simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hread (e j)
  have hnorm (i : I) : L2 (Measure.pi ν) (g i) = L2 (Measure.pi μ) (f i) := by
    apply congrArg (fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ))
    exact hm.lintegral_comp ((hf i).pow_const 2)
  calc
    (∫⁻ x, ∏ i, f i x ∂Measure.pi μ) = ∫⁻ x, ∏ i, g i x ∂Measure.pi ν :=
      (hm.lintegral_comp (Finset.measurable_prod _ (fun i _ => hf i))).symm
    _ ≤ ∏ i, L2 (Measure.pi ν) (g i) := read_two_fin _ ν g hg T hTdep hTread
    _ = ∏ i, L2 (Measure.pi μ) (f i) := Finset.prod_congr rfl (fun i _ => hnorm i)

end

end UnifiedPSD.ReadTwoHolder
