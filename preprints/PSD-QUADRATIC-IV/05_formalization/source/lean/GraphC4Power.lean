import GraphC4Polytope

/-! # Exact reduction of the powered square image to alternating rays -/

open scoped BigOperators

namespace UnifiedPSD.GraphC4Power

open GraphC4 GraphPairCapacity GraphPoweredRetention GraphReciprocal
open GraphAllocation PoissonRankTwo C4Gram

noncomputable section

def alternating_power (ρ t θ : ℝ) : Fin 4 → ℝ :=
  c4Alternating (t * (1 - θ) ^ ρ) (t * θ ^ ρ)

theorem alternating_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ i, 0 ≤ c4Alternating a b i := by
  intro i
  fin_cases i <;> simp [c4Alternating, ha, hb]

theorem alternating_capacity_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Nonempty (FinitePoissonLaw c4State (c4Alternating a b)) ↔
      pairCapacity a a + pairCapacity b b ≥ 2 * a + 2 * b - 1 := by
  have h := c4_poisson_iff_capacity (c4Alternating a b) (alternating_nonneg a b ha hb)
  convert h using 1
  simp [c4Alternating]
  ring_nf

theorem alternating_swap_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Nonempty (FinitePoissonLaw c4State (c4Alternating a b)) ↔
      Nonempty (FinitePoissonLaw c4State (c4Alternating b a)) := by
  rw [alternating_capacity_iff a b ha hb, alternating_capacity_iff b a hb ha]
  ring_nf

theorem alternating_poisson_iff_quadratic (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbhalf : b ≤ 1 / 2) :
    Nonempty (FinitePoissonLaw c4State (c4Alternating a b)) ↔
      a + 2 * b - 2 * b ^ 2 ≤ 1 := by
  rw [alternating_capacity_iff a b ha hb]
  have hbb : pairCapacity b b = 2 * b ^ 2 := by
    unfold pairCapacity
    rw [min_self, min_eq_right (by nlinarith)]
    ring
  rw [hbb]
  by_cases hahalf : a ≤ 1 / 2
  · have haa : pairCapacity a a = 2 * a ^ 2 := by
      unfold pairCapacity
      rw [min_self, min_eq_right (by nlinarith)]
      ring
    rw [haa]
    constructor <;> intro _ <;>
      nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2)]
  · have haa : pairCapacity a a = a := by
      unfold pairCapacity
      rw [min_self, min_eq_left (by nlinarith)]
    rw [haa]
    constructor <;> intro h <;> nlinarith

theorem alternating_power_iff_quadratic (ρ t θ : ℝ)
    (hρ : 1 ≤ ρ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    Nonempty (FinitePoissonLaw c4State (alternating_power ρ t θ)) ↔
      t * (1 - θ) ^ ρ + 2 * t * θ ^ ρ - 2 * t ^ 2 * (θ ^ ρ) ^ 2 ≤ 1 := by
  have hv : θ ^ ρ ≤ 1 / 2 :=
    (Real.rpow_le_self_of_le_one hθ₀ (by linarith) hρ).trans hθ₁
  have htv : t * θ ^ ρ ≤ 1 / 2 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg hθ₀ _) ht₁).trans hv
  have h := alternating_poisson_iff_quadratic
    (t * (1 - θ) ^ ρ) (t * θ ^ ρ)
    (mul_nonneg ht₀ (Real.rpow_nonneg (by linarith) _))
    (mul_nonneg ht₀ (Real.rpow_nonneg hθ₀ _)) htv
  change Nonempty (FinitePoissonLaw c4State (c4Alternating (t * (1 - θ) ^ ρ) (t * θ ^ ρ))) ↔ _
  convert h using 1
  ring_nf

theorem powered_budgets_of_rays (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h01 : x 0 + x 1 ≤ 1) (h12 : x 1 + x 2 ≤ 1)
    (h23 : x 2 + x 3 ≤ 1) (h30 : x 3 + x 0 ≤ 1)
    (ρ t : ℝ) (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (hrays : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2),
      Nonempty (FinitePoissonLaw c4State (alternating_power ρ t θ))) :
    Nonempty (FinitePoissonLaw c4State (fun i => t * (x i) ^ ρ)) := by
  let u := max (x 0) (x 2)
  let v := max (x 1) (x 3)
  have huv : u + v ≤ 1 := opposite_maxima_sum_le_one x h01 h12 h23 h30
  have hu₀ : 0 ≤ u := (hx 0).trans (le_max_left _ _)
  have hv₀ : 0 ≤ v := (hx 1).trans (le_max_left _ _)
  have hy : ∀ i, 0 ≤ t * (x i) ^ ρ := fun i => mul_nonneg ht (Real.rpow_nonneg (hx i) _)
  by_cases hvhalf : v ≤ 1 / 2
  · apply c4_poisson_downward (alternating_power ρ t v) _ (hrays v ⟨hv₀, hvhalf⟩) hy
    intro i
    have h0 : x 0 ≤ 1 - v := (le_max_left _ _).trans (by linarith)
    have h2 : x 2 ≤ 1 - v := (le_max_right _ _).trans (by linarith)
    have h1 : x 1 ≤ v := le_max_left _ _
    have h3 : x 3 ≤ v := le_max_right _ _
    fin_cases i
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx 0) h0 hρ) ht
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx 1) h1 hρ) ht
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx 2) h2 hρ) ht
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx 3) h3 hρ) ht

  · have huhalf : u ≤ 1 / 2 := by linarith
    have hbase := hrays u ⟨hu₀, huhalf⟩
    have hswap := (alternating_swap_iff (t * (1 - u) ^ ρ) (t * u ^ ρ)
      (mul_nonneg ht (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg ht (Real.rpow_nonneg hu₀ _))).mp hbase
    apply c4_poisson_downward (c4Alternating (t * u ^ ρ) (t * (1 - u) ^ ρ)) _ hswap hy
    intro i
    have h0 : x 0 ≤ u := le_max_left _ _
    have h2 : x 2 ≤ u := le_max_right _ _
    have h1 : x 1 ≤ 1 - u := (le_max_left _ _).trans (by linarith)
    have h3 : x 3 ≤ 1 - u := (le_max_right _ _).trans (by linarith)
    fin_cases i
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx 0) h0 hρ) ht
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx 1) h1 hρ) ht
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx 2) h2 hρ) ht
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx 3) h3 hρ) ht


theorem abs_rpow_eq_sq_rpow (x r : ℝ) : |x| ^ r = (x ^ 2) ^ (r / 2) := by
  calc
    |x| ^ r = |x| ^ ((2 : ℝ) * (r / 2)) := by congr 1; ring
    _ = (|x| ^ 2) ^ (r / 2) := Real.rpow_natCast_mul (abs_nonneg x) 2 (r / 2)
    _ = _ := by rw [sq_abs]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem poweredEdge_gram (U : Fin 4 → H)
    (hU : SupportedCorrelation square (Matrix.gram ℝ U)) (r : ℝ) (i : Fin 4) :
    poweredEdge square (Matrix.gram ℝ U) r (edgeLabel i) =
      (c4GramSquares U i) ^ (r / 2) := by
  unfold poweredEdge
  rw [edgeLabel_value _ hU, abs_rpow_eq_sq_rpow]
  fin_cases i <;> simp [Matrix.gram_apply, c4GramSquares]

theorem gram_powered_poisson_iff_seven (U : Fin 4 → H)
    (hU : SupportedCorrelation square (Matrix.gram ℝ U)) (r t : ℝ) :
    PoissonAdmissible square (fun e => t * poweredEdge square (Matrix.gram ℝ U) r e) ↔
      Nonempty (FinitePoissonLaw c4State (fun i => t * (c4GramSquares U i) ^ (r / 2))) := by
  have heq : (fun e => t * poweredEdge square (Matrix.gram ℝ U) r e) =
      (fun e => t * (c4GramSquares U (edgeEquiv.symm e)) ^ (r / 2)) := by
    funext e
    obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
    rw [Equiv.symm_apply_apply]
    congr 1
    exact poweredEdge_gram U hU r i
  rw [heq]
  exact poisson_iff_seven (fun i => t * (c4GramSquares U i) ^ (r / 2))

theorem alternating_gram_realization (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∃ U : Fin 4 → EuclideanSpace ℝ (Fin 2),
      SupportedCorrelation square (Matrix.gram ℝ U) ∧
      c4GramSquares U = c4Alternating (1 - θ) θ := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he : ‖e‖ = 1 := by simp [e]
  have hf : ‖f‖ = 1 := by simp [f]
  have hef : inner ℝ e f = 0 := by simp [e, f, EuclideanSpace.inner_single_left]
  have hc : (Real.sqrt (1 - θ)) ^ 2 = 1 - θ := Real.sq_sqrt (by linarith)
  have hs : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ₀
  let U := c4Rotation e f (Real.sqrt (1 - θ)) (Real.sqrt θ)
  have hunit := c4Rotation_unit e f (Real.sqrt (1 - θ)) (Real.sqrt θ) he hf hef (by rw [hc, hs]; ring)
  obtain ⟨h02, h13⟩ := c4Rotation_nonedges e f (Real.sqrt (1 - θ)) (Real.sqrt θ) he hf hef
  refine ⟨U, gram_supported U hunit h02 h13, ?_⟩
  rw [c4Rotation_squares e f (Real.sqrt (1 - θ)) (Real.sqrt θ) he hf hef, hc, hs]

theorem le_kappa_square_iff_alternating (r t : ℝ) (hr : 2 ≤ r)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ≤ kappa square r ↔
      ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2),
        Nonempty (FinitePoissonLaw c4State (alternating_power (r / 2) t θ)) := by
  rw [le_kappa_iff square r t ht₀ ht₁]
  constructor
  · intro h θ hθ
    obtain ⟨U, hU, he⟩ := alternating_gram_realization θ hθ.1 (by linarith [hθ.2])
    have htest := (gram_powered_poisson_iff_seven U hU r t).mp (h _ hU)
    rw [he] at htest
    have hz : (fun i => t * (c4Alternating (1 - θ) θ i) ^ (r / 2)) =
        alternating_power (r / 2) t θ := by
      funext i
      fin_cases i <;> simp [alternating_power, c4Alternating]
    rwa [hz] at htest
  · intro h R hR
    obtain ⟨U, rfl⟩ := GraphGramCut.exists_gram_realization R hR.1
    have hunit : ∀ i, ‖U i‖ = 1 := by
      intro i
      have hd := hR.2.1 i
      rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hd
      nlinarith [norm_nonneg (U i)]
    have h02 := hR.2.2 0 2 (by decide) (by decide)
    have h13 := hR.2.2 1 3 (by decide) (by decide)
    rw [Matrix.gram_apply] at h02 h13
    obtain ⟨h01, h12, h23, h30⟩ := c4GramSquares_budgets U hunit h02 h13
    apply (gram_powered_poisson_iff_seven U hR r t).mpr
    exact powered_budgets_of_rays (c4GramSquares U) (c4GramSquares_nonneg U)
      h01 h12 h23 h30 (r / 2) t (by linarith) ht₀ h

/-- The necessary and sufficient scalar inequality is derived from the
entire raw powered PSD image, with explicit attaining Gram rays. -/
theorem le_kappa_square_iff_ray (r t : ℝ) (hr : 2 ≤ r) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ≤ kappa square r ↔ ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 2),
      t * (1 - θ) ^ (r / 2) + 2 * t * θ ^ (r / 2) -
        2 * t ^ 2 * (θ ^ (r / 2)) ^ 2 ≤ 1 := by
  rw [le_kappa_square_iff_alternating r t hr ht₀ ht₁]
  apply forall_congr'
  intro θ
  apply forall_congr'
  intro hθ
  exact alternating_power_iff_quadratic (r / 2) t θ (by linarith) ht₀ ht₁ hθ.1 hθ.2

end

end UnifiedPSD.GraphC4Power
