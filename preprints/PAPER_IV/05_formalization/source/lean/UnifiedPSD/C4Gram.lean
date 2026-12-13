import UnifiedPSD.BookPoisson

/-!
# Poisson retention for supported four-cycle Gram representations

Independent thinning is implemented on all seven matching outcomes. It proves
downward closure of the full finite Poisson-law property, including its exact
marginals and every nonnegative test. The four adjacent coordinate budgets
then imply retention by 7/8. Finally Bessel's inequality discharges those four
budgets for unit vectors whose opposite vertices are orthogonal.
-/

open scoped BigOperators

namespace UnifiedPSD.C4Gram

open PoissonRankTwo

noncomputable section

/-- Independent retention of each selected edge, on the seven C4 matchings. -/
def c4ThinWeight (w : Fin 7 → ℝ) (θ : Fin 4 → ℝ) (ω : Fin 7) : ℝ :=
  match ω.val with
  | 0 => w 0 + (1 - θ 0) * w 1 + (1 - θ 1) * w 2 +
      (1 - θ 2) * w 3 + (1 - θ 3) * w 4 +
      (1 - θ 0) * (1 - θ 2) * w 5 + (1 - θ 1) * (1 - θ 3) * w 6
  | 1 => θ 0 * w 1 + θ 0 * (1 - θ 2) * w 5
  | 2 => θ 1 * w 2 + θ 1 * (1 - θ 3) * w 6
  | 3 => θ 2 * w 3 + θ 2 * (1 - θ 0) * w 5
  | 4 => θ 3 * w 4 + θ 3 * (1 - θ 1) * w 6
  | 5 => θ 0 * θ 2 * w 5
  | _ => θ 1 * θ 3 * w 6

theorem c4ThinWeight_nonneg (w : Fin 7 → ℝ) (θ : Fin 4 → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hθ0 : ∀ e, 0 ≤ θ e) (hθ1 : ∀ e, θ e ≤ 1) :
    ∀ ω, 0 ≤ c4ThinWeight w θ ω := by
  have hrem : ∀ e, 0 ≤ 1 - θ e := fun e => sub_nonneg.mpr (hθ1 e)
  intro ω
  fin_cases ω <;> simp only [c4ThinWeight] <;>
    (repeat' first | exact hw _ | exact hθ0 _ | exact hrem _ |
      apply add_nonneg | apply mul_nonneg)

theorem c4ThinWeight_sum (w : Fin 7 → ℝ) (θ : Fin 4 → ℝ) :
    ∑ ω, c4ThinWeight w θ ω = ∑ ω, w ω := by
  norm_num [Fin.sum_univ_succ, c4ThinWeight]
  ring

theorem c4ThinWeight_marginal (w : Fin 7 → ℝ) (θ : Fin 4 → ℝ) (e : Fin 4) :
    (∑ ω, if e ∈ c4State ω then c4ThinWeight w θ ω else 0) =
      θ e * (∑ ω, if e ∈ c4State ω then w ω else 0) := by
  fin_cases e <;> norm_num [Fin.sum_univ_succ, c4ThinWeight, c4State] <;> ring

theorem c4ThinWeight_transform (w : Fin 7 → ℝ) (θ a : Fin 4 → ℝ) :
    (∑ ω, c4ThinWeight w θ ω * ∏ e ∈ c4State ω, (1 + a e)) =
      ∑ ω, w ω * ∏ e ∈ c4State ω, (1 + θ e * a e) := by
  norm_num [Fin.sum_univ_succ, c4ThinWeight, c4State]
  ring

/-- Independent thinning preserves the entire Poisson-law property. -/
def c4ThinnedLaw (z : Fin 4 → ℝ) (law : FinitePoissonLaw c4State z)
    (θ : Fin 4 → ℝ) (hθ0 : ∀ e, 0 ≤ θ e) (hθ1 : ∀ e, θ e ≤ 1) :
    FinitePoissonLaw c4State (fun e => θ e * z e) where
  weight := c4ThinWeight law.weight θ
  nonneg := c4ThinWeight_nonneg law.weight θ law.nonneg hθ0 hθ1
  normalized := by rw [c4ThinWeight_sum, law.normalized]
  marginal := by
    intro e
    rw [c4ThinWeight_marginal, law.marginal]
  poisson := by
    intro a ha
    rw [c4ThinWeight_transform]
    have hp := law.poisson (fun e => θ e * a e)
      (fun e => mul_nonneg (hθ0 e) (ha e))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hp

theorem law_marginal_nonneg (z : Fin 4 → ℝ) (law : FinitePoissonLaw c4State z) :
    ∀ e, 0 ≤ z e := by
  intro e
  rw [← law.marginal e]
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact law.nonneg ω
  · exact le_refl 0

/-- Arbitrary coordinatewise decrease, including coordinates initially zero. -/
theorem c4_poisson_downward (z y : Fin 4 → ℝ)
    (hlaw : Nonempty (FinitePoissonLaw c4State z))
    (hy : ∀ e, 0 ≤ y e) (hyz : ∀ e, y e ≤ z e) :
    Nonempty (FinitePoissonLaw c4State y) := by
  obtain ⟨law⟩ := hlaw
  have hz := law_marginal_nonneg z law
  let θ : Fin 4 → ℝ := fun e => y e / z e
  have hθ0 : ∀ e, 0 ≤ θ e := fun e => div_nonneg (hy e) (hz e)
  have hθ1 : ∀ e, θ e ≤ 1 := by
    intro e
    by_cases he : z e = 0
    · simp [θ, he]
    · have hepos : 0 < z e := lt_of_le_of_ne (hz e) (Ne.symm he)
      exact (div_le_one hepos).mpr (hyz e)
  have hθz : (fun e => θ e * z e) = y := by
    funext e
    by_cases he : z e = 0
    · have hye : y e = 0 := le_antisymm (by simpa [he] using hyz e) (hy e)
      simp [θ, he, hye]
    · dsimp [θ]
      exact div_mul_cancel₀ (y e) he
  have law' := c4ThinnedLaw z law θ hθ0 hθ1
  rw [hθz] at law'
  exact ⟨law'⟩

/-- The larger coordinate from each opposite pair always shares a vertex. -/
theorem opposite_maxima_sum_le_one (z : Fin 4 → ℝ)
    (h01 : z 0 + z 1 ≤ 1) (h12 : z 1 + z 2 ≤ 1)
    (h23 : z 2 + z 3 ≤ 1) (h30 : z 3 + z 0 ≤ 1) :
    max (z 0) (z 2) + max (z 1) (z 3) ≤ 1 := by
  rcases le_total (z 0) (z 2) with h02 | h20
  · rw [max_eq_right h02]
    rcases le_total (z 1) (z 3) with h13 | h31
    · rwa [max_eq_right h13]
    · rw [max_eq_left h31]
      linarith
  · rw [max_eq_left h20]
    rcases le_total (z 1) (z 3) with h13 | h31
    · rw [max_eq_right h13]
      linarith
    · rwa [max_eq_left h31]

/-- The four adjacent matching budgets suffice for uniform retention 7/8.
No Gram representation or PSD feasibility hypothesis is assumed here. -/
theorem c4_budget_seven_eighths_poisson (z : Fin 4 → ℝ)
    (hz : ∀ e, 0 ≤ z e)
    (h01 : z 0 + z 1 ≤ 1) (h12 : z 1 + z 2 ≤ 1)
    (h23 : z 2 + z 3 ≤ 1) (h30 : z 3 + z 0 ≤ 1) :
    Nonempty (FinitePoissonLaw c4State (fun e => (7 / 8) * z e)) := by
  have hu : 0 ≤ max (z 0) (z 2) := (hz 0).trans (le_max_left _ _)
  have hv : 0 ≤ max (z 1) (z 3) := (hz 1).trans (le_max_left _ _)
  have hs := opposite_maxima_sum_le_one z h01 h12 h23 h30
  have hdom := c4_retained_law (max (z 0) (z 2)) (max (z 1) (z 3)) hu hv hs
  apply c4_poisson_downward _ _ hdom
  · intro e
    exact mul_nonneg (by norm_num) (hz e)
  · intro e
    fin_cases e <;> simp only [c4Alternating]
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bessel's inequality for two orthogonal unit vectors. -/
theorem two_orthogonal_square_sum_le_one (u v w : H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) :
    (inner ℝ v u) ^ 2 + (inner ℝ w u) ^ 2 ≤ 1 := by
  let leaves : Fin 2 → H := fun i => if i = 0 then v else w
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm, hvw]
  have hleaves : Orthonormal ℝ leaves := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [leaves, hv, hw, hvw, hwv]
  have hb := BookPoisson.hub_square_sum_le_one u leaves hu hleaves
  simpa [Fin.sum_univ_succ, leaves] using hb

/-- Squared edge correlations in cyclic order 01, 12, 23, 30. -/
def c4GramSquares (v : Fin 4 → H) (e : Fin 4) : ℝ :=
  match e.val with
  | 0 => (inner ℝ (v 0) (v 1)) ^ 2
  | 1 => (inner ℝ (v 1) (v 2)) ^ 2
  | 2 => (inner ℝ (v 2) (v 3)) ^ 2
  | _ => (inner ℝ (v 3) (v 0)) ^ 2

theorem c4GramSquares_nonneg (v : Fin 4 → H) : ∀ e, 0 ≤ c4GramSquares v e := by
  intro e
  fin_cases e <;> simp only [c4GramSquares] <;> exact sq_nonneg _

/-- The support constraints of C4 imply all four adjacent squared budgets. -/
theorem c4GramSquares_budgets (v : Fin 4 → H)
    (hunit : ∀ i, ‖v i‖ = 1)
    (h02 : inner ℝ (v 0) (v 2) = 0) (h13 : inner ℝ (v 1) (v 3) = 0) :
    c4GramSquares v 0 + c4GramSquares v 1 ≤ 1 ∧
    c4GramSquares v 1 + c4GramSquares v 2 ≤ 1 ∧
    c4GramSquares v 2 + c4GramSquares v 3 ≤ 1 ∧
    c4GramSquares v 3 + c4GramSquares v 0 ≤ 1 := by
  have hb1 := two_orthogonal_square_sum_le_one (v 1) (v 0) (v 2)
    (hunit 1) (hunit 0) (hunit 2) h02
  have hb2 := two_orthogonal_square_sum_le_one (v 2) (v 1) (v 3)
    (hunit 2) (hunit 1) (hunit 3) h13
  have hb3 := two_orthogonal_square_sum_le_one (v 3) (v 0) (v 2)
    (hunit 3) (hunit 0) (hunit 2) h02
  have hb0 := two_orthogonal_square_sum_le_one (v 0) (v 1) (v 3)
    (hunit 0) (hunit 1) (hunit 3) h13
  norm_num [c4GramSquares]
  constructor
  · simpa only [real_inner_comm (v 1) (v 2)] using hb1
  constructor
  · simpa only [real_inner_comm (v 2) (v 3)] using hb2
  constructor
  · simpa only [real_inner_comm (v 3) (v 0), add_comm] using hb3
  · simpa only [real_inner_comm (v 0) (v 1), add_comm] using hb0

/-- Actual finite Poisson law for every supported unit Gram representation
on C4, with exact retained marginal (7/8) times each squared correlation. -/
theorem c4_gram_seven_eighths_poisson (v : Fin 4 → H)
    (hunit : ∀ i, ‖v i‖ = 1)
    (h02 : inner ℝ (v 0) (v 2) = 0) (h13 : inner ℝ (v 1) (v 3) = 0) :
    Nonempty (FinitePoissonLaw c4State (fun e => (7 / 8) * c4GramSquares v e)) := by
  obtain ⟨h01, h12, h23, h30⟩ := c4GramSquares_budgets v hunit h02 h13
  exact c4_budget_seven_eighths_poisson _ (c4GramSquares_nonneg v) h01 h12 h23 h30

/-- Two orthogonal bases in the same plane, indexed around a four-cycle. -/
def c4Rotation (e f : H) (c s : ℝ) (i : Fin 4) : H :=
  match i.val with
  | 0 => e
  | 1 => c • e + s • f
  | 2 => f
  | _ => s • e - c • f

theorem c4Rotation_unit (e f : H) (c s : ℝ)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    ∀ i, ‖c4Rotation e f c s i‖ = 1 := by
  have hee : inner ℝ e e = 1 := by simp [he]
  have hff : inner ℝ f f = 1 := by simp [hf]
  have hfe : inner ℝ f e = 0 := by rw [real_inner_comm, hef]
  have h1 : ‖c • e + s • f‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hee, hff, hef, hfe]
    nlinarith
  have h3 : ‖s • e - c • f‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hee, hff, hef, hfe]
    nlinarith
  intro i
  fin_cases i
  · exact he
  · change ‖c • e + s • f‖ = 1
    nlinarith [norm_nonneg (c • e + s • f)]
  · exact hf
  · change ‖s • e - c • f‖ = 1
    nlinarith [norm_nonneg (s • e - c • f)]

theorem c4Rotation_nonedges (e f : H) (c s : ℝ)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) :
    inner ℝ (c4Rotation e f c s 0) (c4Rotation e f c s 2) = 0 ∧
    inner ℝ (c4Rotation e f c s 1) (c4Rotation e f c s 3) = 0 := by
  have hee : inner ℝ e e = 1 := by simp [he]
  have hff : inner ℝ f f = 1 := by simp [hf]
  have hfe : inner ℝ f e = 0 := by rw [real_inner_comm, hef]
  constructor
  · exact hef
  · change inner ℝ (c • e + s • f) (s • e - c • f) = 0
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hee, hff, hef, hfe]
    ring

theorem c4Rotation_squares (e f : H) (c s : ℝ)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) :
    c4GramSquares (c4Rotation e f c s) = c4Alternating (c ^ 2) (s ^ 2) := by
  have hfe : inner ℝ f e = 0 := by rw [real_inner_comm, hef]
  funext i
  fin_cases i <;>
    simp [c4GramSquares, c4Rotation, c4Alternating, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      he, hf, hef, hfe]

/-- The sharp marginal obstruction is realized by actual unit Gram vectors.
The input is any orthonormal pair; no PSD feasibility or rounding conclusion
is assumed. The same fixed planar rotation works for every t > 7/8. -/
theorem c4_sharp_gram_witness (e f : H)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) :
    ∃ v : Fin 4 → H,
      (∀ i, ‖v i‖ = 1) ∧
      inner ℝ (v 0) (v 2) = 0 ∧ inner ℝ (v 1) (v 3) = 0 ∧
      c4GramSquares v = c4Alternating (5 / 7) (2 / 7) ∧
      ∀ t : ℝ, 7 / 8 < t → t ≤ 1 →
        ¬ Nonempty (FinitePoissonLaw c4State (fun i => t * c4GramSquares v i)) := by
  let c : ℝ := Real.sqrt (5 / 7)
  let s : ℝ := Real.sqrt (2 / 7)
  have hc : c ^ 2 = 5 / 7 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = 2 / 7 := Real.sq_sqrt (by norm_num)
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; norm_num
  let v : Fin 4 → H := c4Rotation e f c s
  have hunit := c4Rotation_unit e f c s he hf hef hcs
  obtain ⟨h02, h13⟩ := c4Rotation_nonedges e f c s he hf hef
  have hsq : c4GramSquares v = c4Alternating (5 / 7) (2 / 7) := by
    rw [c4Rotation_squares e f c s he hf hef, hc, hs]
  refine ⟨v, hunit, h02, h13, hsq, ?_⟩
  intro t ht ht1
  have hscale : (fun i => t * c4GramSquares v i) =
      c4Alternating ((5 / 7) * t) ((2 / 7) * t) := by
    rw [hsq]
    funext i
    fin_cases i <;> simp [c4Alternating, mul_comm]
  rw [hscale]
  exact c4_no_law_above_retention t ht ht1

end Gram

end

end UnifiedPSD.C4Gram
