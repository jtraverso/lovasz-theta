import DiagonalCouplingSupport
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Attained two-coordinate maxima for diagonal couplings

Compactness first supplies an actual global maximum. Normalizing arbitrary
test vectors proves that its quadratic gap matrix is PSD. The maximizing
vector has zero gap quadratic form, so the PSD kernel theorem supplies the
coordinate eigenvector equation used by `DiagonalCouplingSupport`.
The final theorem has no eigenvector or support-reduction hypothesis.
-/

open scoped BigOperators
open Matrix

namespace UnifiedPSD.DiagonalCouplingMaximum

open DiagonalCouplingSupport

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def unitVectors : Set (ι → ℝ) := {u | normSq u = 1}

omit [DecidableEq ι] in
theorem normSq_nonneg (u : ι → ℝ) : 0 ≤ normSq u :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (u i))

omit [DecidableEq ι] in
theorem normSq_eq_zero_iff (u : ι → ℝ) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (u j))).mp h i (Finset.mem_univ i)
    change u i = 0
    simpa only [sq_eq_zero_iff] using hi
  · intro h
    simp [normSq, h]

omit [DecidableEq ι] in
theorem normSq_pos_of_ne_zero (u : ι → ℝ) (hu : u ≠ 0) : 0 < normSq u :=
  lt_of_le_of_ne (normSq_nonneg u) (Ne.symm (fun h => hu ((normSq_eq_zero_iff u).mp h)))

omit [DecidableEq ι] in
theorem normSq_normalized (w : ι → ℝ) (hw : 0 < normSq w) :
    normSq (fun i => w i / Real.sqrt (normSq w)) = 1 := by
  calc
    _ = normSq w / (Real.sqrt (normSq w)) ^ 2 := by
      simp only [normSq, div_pow, Finset.sum_div]
    _ = 1 := by rw [Real.sq_sqrt hw.le, div_self (ne_of_gt hw)]

omit [DecidableEq ι] in
theorem quadratic_normalized (b d u w : ι → ℝ) (c : ℝ) (hw : 0 < normSq w) :
    diagonalValue b (fun i => w i / Real.sqrt (normSq w)) +
        c * (coupling d u (fun i => w i / Real.sqrt (normSq w))) ^ 2 =
      (diagonalValue b w + c * (coupling d u w) ^ 2) / normSq w := by
  let s := Real.sqrt (normSq w)
  have hd : diagonalValue b (fun i => w i / s) = diagonalValue b w / s ^ 2 := by
    unfold diagonalValue
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow]
    ring
  have hc : coupling d u (fun i => w i / s) = coupling d u w / s := by
    unfold coupling
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change diagonalValue b (fun i => w i / s) + c * coupling d u (fun i => w i / s) ^ 2 = _
  rw [hd, hc, div_pow]
  have hs : s ^ 2 = normSq w := Real.sq_sqrt hw.le
  rw [hs]
  ring

def gapMatrix (b d u : ι → ℝ) (c μ : ℝ) : Matrix ι ι ℝ :=
  fun i j => (if i = j then μ - b i else 0) - (c * d i * u i) * (d j * u j)

omit [Fintype ι] in
theorem gapMatrix_isHermitian (b d u : ι → ℝ) (c μ : ℝ) :
    (gapMatrix b d u c μ).IsHermitian := by
  change (gapMatrix b d u c μ).conjTranspose = gapMatrix b d u c μ
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, gapMatrix]
  by_cases hij : i = j
  · subst j
    ring
  · simp only [hij, Ne.symm hij, ite_false]
    ring

theorem gapMatrix_mulVec (b d u v : ι → ℝ) (c μ : ℝ) (i : ι) :
    ((gapMatrix b d u c μ) *ᵥ v) i =
      (μ - b i) * v i - c * d i * u i * coupling d u v := by
  simp only [Matrix.mulVec, dotProduct, gapMatrix, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [coupling, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gapMatrix_quadratic (b d u v : ι → ℝ) (c μ : ℝ) :
    v ⬝ᵥ ((gapMatrix b d u c μ) *ᵥ v) =
      μ * normSq v - (diagonalValue b v + c * (coupling d u v) ^ 2) := by
  unfold dotProduct
  simp_rw [gapMatrix_mulVec]
  have he (i : ι) : v i * ((μ - b i) * v i - c * d i * u i * coupling d u v) =
      μ * (v i) ^ 2 - b i * (v i) ^ 2 -
        (c * coupling d u v) * (d i * u i * v i) := by ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change μ * normSq v - diagonalValue b v - (c * coupling d u v) * coupling d u v = _
  ring

/-- The coordinate eigenvector equation is derived from maximality on the
unit sphere using the zero-quadratic-form kernel property of a PSD matrix. -/
theorem stationary_of_quadratic_max (b d u v : ι → ℝ) (c : ℝ)
    (hv : normSq v = 1)
    (hmax : ∀ w : ι → ℝ, normSq w = 1 →
      diagonalValue b w + c * (coupling d u w) ^ 2 ≤
        diagonalValue b v + c * (coupling d u v) ^ 2) :
    ∀ i, (diagonalValue b v + c * (coupling d u v) ^ 2 - b i) * v i =
      c * d i * u i * coupling d u v := by
  let μ := diagonalValue b v + c * (coupling d u v) ^ 2
  have hbound (w : ι → ℝ) : diagonalValue b w + c * (coupling d u w) ^ 2 ≤ μ * normSq w := by
    by_cases hw : w = 0
    · simp [hw, normSq, diagonalValue, coupling]
    · have hwpos := normSq_pos_of_ne_zero w hw
      have hn := normSq_normalized w hwpos
      have hm := hmax _ hn
      rw [quadratic_normalized b d u w c hwpos] at hm
      exact (div_le_iff₀ hwpos).mp hm
  have hPSD : (gapMatrix b d u c μ).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gapMatrix_isHermitian b d u c μ)
    intro w
    have hn : 0 ≤ w ⬝ᵥ ((gapMatrix b d u c μ) *ᵥ w) := by
      rw [gapMatrix_quadratic]
      exact sub_nonneg.mpr (hbound w)
    simpa only [star_trivial] using hn
  have hzero : star v ⬝ᵥ ((gapMatrix b d u c μ) *ᵥ v) = 0 := by
    simp only [star_trivial, gapMatrix_quadratic, hv, mul_one, μ, sub_self]
  have hkernel := hPSD.dotProduct_mulVec_zero_iff.mp hzero
  intro i
  have hi := congrFun hkernel i
  rw [gapMatrix_mulVec] at hi
  change (μ - b i) * v i - c * d i * u i * coupling d u v = 0 at hi
  exact sub_eq_zero.mp hi

omit [DecidableEq ι] in
theorem continuous_normSq : Continuous (normSq : (ι → ℝ) → ℝ) := by
  unfold normSq
  fun_prop

omit [DecidableEq ι] in
theorem isClosed_unitVectors : IsClosed (unitVectors : Set (ι → ℝ)) :=
  isClosed_eq continuous_normSq continuous_const

omit [DecidableEq ι] in
theorem isCompact_unitVectors : IsCompact (unitVectors : Set (ι → ℝ)) := by
  have hb : IsCompact {u : ι → ℝ | ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  apply hb.of_isClosed_subset isClosed_unitVectors
  intro u hu i
  have hs : (u i) ^ 2 ≤ normSq u :=
    Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  change normSq u = 1 at hu
  constructor <;> nlinarith

omit [DecidableEq ι] in
theorem continuous_objective (a b d : ι → ℝ) (c : ℝ) :
    Continuous (fun uv : (ι → ℝ) × (ι → ℝ) => objective a b d c uv.1 uv.2) := by
  unfold objective diagonalValue coupling
  fun_prop

/-- An attained global maximum exists before any support argument. -/
theorem exists_global_maximum [Nonempty ι] (a b d : ι → ℝ) (c : ℝ) :
    ∃ u v : ι → ℝ, normSq u = 1 ∧ normSq v = 1 ∧
      ∀ x y : ι → ℝ, normSq x = 1 → normSq y = 1 →
        objective a b d c x y ≤ objective a b d c u v := by
  let i : ι := Classical.choice inferInstance
  have hn : ((unitVectors : Set (ι → ℝ)) ×ˢ unitVectors).Nonempty :=
    ⟨(coordinate i, coordinate i), normSq_coordinate i, normSq_coordinate i⟩
  obtain ⟨uv, huv, hm⟩ := (isCompact_unitVectors.prod isCompact_unitVectors).exists_isMaxOn hn
    (continuous_objective a b d c).continuousOn
  exact ⟨uv.1, uv.2, huv.1, huv.2,
    fun x y hx hy => hm (show (x, y) ∈ (unitVectors : Set (ι → ℝ)) ×ˢ unitVectors from ⟨hx, hy⟩)⟩

/-- Lemma 3.1 and its full diagonal-coupling extension (Lemma C.1): an
actual global maximum is attained on a common coordinate support of size
at most two. No eigenvalue, LP solution, or reduction theorem is a premise. -/
theorem exists_two_coordinate_maximum [Nonempty ι] (a b d : ι → ℝ) (c : ℝ) :
    ∃ u v : ι → ℝ, normSq u = 1 ∧ normSq v = 1 ∧ (jointSupport u v).card ≤ 2 ∧
      ∀ x y : ι → ℝ, normSq x = 1 → normSq y = 1 →
        objective a b d c x y ≤ objective a b d c u v := by
  obtain ⟨u, v, hu, hv, hmax⟩ := exists_global_maximum a b d c
  have hquadratic : ∀ w : ι → ℝ, normSq w = 1 →
      diagonalValue b w + c * (coupling d u w) ^ 2 ≤
        diagonalValue b v + c * (coupling d u v) ^ 2 := by
    intro w hw
    have h := hmax u w hu hw
    unfold objective at h
    linarith
  have heigen := stationary_of_quadratic_max b d u v c hv hquadratic
  obtain ⟨u', v', hu', hv', hgain, hsupp⟩ := two_supported_of_stationary a b d u v c
    (diagonalValue b v + c * (coupling d u v) ^ 2) hu hv heigen
  exact ⟨u', v', hu', hv', hsupp, fun x y hx hy => (hmax x y hx hy).trans hgain⟩

theorem diagonalValue_eq_matrix (a u : ι → ℝ) :
    diagonalValue a u = u ⬝ᵥ (Matrix.diagonal a *ᵥ u) := by
  unfold diagonalValue dotProduct
  simp_rw [Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coupling_eq_matrix (d u v : ι → ℝ) :
    coupling d u v = u ⬝ᵥ (Matrix.diagonal d *ᵥ v) := by
  unfold coupling dotProduct
  simp_rw [Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
theorem normSq_eq_euclidean_norm_sq (u : ι → ℝ) :
    normSq u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [normSq, Real.norm_eq_abs, sq_abs]

omit [DecidableEq ι] in
theorem normSq_one_iff_euclidean_unit (u : ι → ℝ) :
    normSq u = 1 ↔ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ = 1 := by
  rw [normSq_eq_euclidean_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ ι)]
  · intro h
    rw [h, one_pow]

/-- The same theorem in the matrix quadratic-form and Euclidean-unit
notation of the manuscript, for arbitrary real diagonal D0. -/
theorem exists_two_coordinate_matrix_maximum [Nonempty ι]
    (a b d : ι → ℝ) (c : ℝ) :
    ∃ u v : ι → ℝ,
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ = 1 ∧
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ = 1 ∧
      (jointSupport u v).card ≤ 2 ∧
      ∀ x y : ι → ℝ,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ = 1 →
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ = 1 →
        x ⬝ᵥ (Matrix.diagonal a *ᵥ x) +
          (y ⬝ᵥ (Matrix.diagonal b *ᵥ y) + c * (x ⬝ᵥ (Matrix.diagonal d *ᵥ y)) ^ 2) ≤
        u ⬝ᵥ (Matrix.diagonal a *ᵥ u) +
          (v ⬝ᵥ (Matrix.diagonal b *ᵥ v) + c * (u ⬝ᵥ (Matrix.diagonal d *ᵥ v)) ^ 2) := by
  obtain ⟨u, v, hu, hv, hsupp, hmax⟩ := exists_two_coordinate_maximum a b d c
  refine ⟨u, v, (normSq_one_iff_euclidean_unit u).mp hu,
    (normSq_one_iff_euclidean_unit v).mp hv, hsupp, ?_⟩
  intro x y hx hy
  have hm := hmax x y ((normSq_one_iff_euclidean_unit x).mpr hx)
    ((normSq_one_iff_euclidean_unit y).mpr hy)
  simpa only [objective, diagonalValue_eq_matrix, coupling_eq_matrix] using hm

end

end UnifiedPSD.DiagonalCouplingMaximum
