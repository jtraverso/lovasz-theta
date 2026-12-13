import TriangleElliptope
import Mathlib.Analysis.Convex.Combination

/-! Every order-three correlation matrix is a convex combination of two
planar correlation triples. This includes all singular boundary cases. -/

namespace UnifiedPSD.TrianglePlanarHull
open GraphGramCut TriangleElliptope PlaneUnit

noncomputable section

abbrev Triple := Fin 3 → ℝ

def correlationMatrix (p : Triple) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, p 0, p 1; p 0, 1, p 2; p 1, p 2, 1]

def elliptope : Set Triple := {p | (correlationMatrix p).PosSemidef}

def triple (x y z : Vec) : Triple := ![dot x y, dot x z, dot y z]

def planar : Set Triple :=
  {p | ∃ x y z : Vec, PlaneUnit.Unit x ∧ PlaneUnit.Unit y ∧ PlaneUnit.Unit z ∧ p = triple x y z}

theorem matrix_triple (x y z : Vec) (hx : PlaneUnit.Unit x)
    (hy : PlaneUnit.Unit y) (hz : PlaneUnit.Unit z) :
    correlationMatrix (triple x y z) = Matrix.gram ℝ
      ![planeVector x, planeVector y, planeVector z] := by
  have hxx : dot x x = 1 := by simpa [PlaneUnit.Unit, dot, pow_two] using hx
  have hyy : dot y y = 1 := by simpa [PlaneUnit.Unit, dot, pow_two] using hy
  have hzz : dot z z = 1 := by simpa [PlaneUnit.Unit, dot, pow_two] using hz
  have hnx : ‖planeVector x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, planeVector_inner]; exact hxx
  have hny : ‖planeVector y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, planeVector_inner]; exact hyy
  have hnz : ‖planeVector z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, planeVector_inner]; exact hzz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [correlationMatrix, triple, Matrix.gram_apply, planeVector_inner,
      hnx, hny, hnz, dot_comm]

theorem planar_subset : planar ⊆ elliptope := by
  rintro p ⟨x, y, z, hx, hy, hz, rfl⟩
  change (correlationMatrix (triple x y z)).PosSemidef
  rw [matrix_triple x y z hx hy hz]
  exact Matrix.posSemidef_gram ℝ _

section Inner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem residual_norm (X Y : H) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) :
    ‖Y - (inner ℝ X Y) • X‖ ^ 2 = 1 - (inner ℝ X Y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, hx, hy, real_inner_comm Y X]
  ring

theorem residual_inner (X Y Z : H) (hx : ‖X‖ = 1) :
    inner ℝ (Y - (inner ℝ X Y) • X) (Z - (inner ℝ X Z) • X) =
      inner ℝ Y Z - (inner ℝ X Y) * (inner ℝ X Z) := by
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, hx, real_inner_comm Y X]
  ring

theorem triple_bounds (X Y Z : H) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1) :
    |inner ℝ Y Z - inner ℝ X Y * inner ℝ X Z| ≤
      Real.sqrt (1 - (inner ℝ X Y) ^ 2) * Real.sqrt (1 - (inner ℝ X Z) ^ 2) := by
  have h := abs_real_inner_le_norm (Y - (inner ℝ X Y) • X) (Z - (inner ℝ X Z) • X)
  rw [residual_inner X Y Z hx] at h
  have hnY : Real.sqrt (1 - (inner ℝ X Y) ^ 2) = ‖Y - (inner ℝ X Y) • X‖ := by
    rw [← residual_norm X Y hx hy, Real.sqrt_sq (norm_nonneg _)]
  have hnZ : Real.sqrt (1 - (inner ℝ X Z) ^ 2) = ‖Z - (inner ℝ X Z) • X‖ := by
    rw [← residual_norm X Z hx hz, Real.sqrt_sq (norm_nonneg _)]
  simpa only [hnY, hnZ] using h
end Inner

theorem elliptope_bounds (p : Triple) (hp : p ∈ elliptope) :
    |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧
      |p 2 - p 0 * p 1| ≤ Real.sqrt (1 - (p 0) ^ 2) * Real.sqrt (1 - (p 1) ^ 2) := by
  obtain ⟨U, hU⟩ := exists_gram_realization (correlationMatrix p) hp
  have hn (i : Fin 3) : ‖U i‖ = 1 := by
    have hd : correlationMatrix p i i = 1 := by fin_cases i <;> simp [correlationMatrix]
    rw [hU, Matrix.gram_apply, real_inner_self_eq_norm_sq] at hd
    nlinarith [norm_nonneg (U i)]
  have h01 : inner ℝ (U 0) (U 1) = p 0 := by
    have h := congrArg (fun R => R 0 1) hU
    simpa [correlationMatrix, Matrix.gram_apply] using h.symm
  have h02 : inner ℝ (U 0) (U 2) = p 1 := by
    have h := congrArg (fun R => R 0 2) hU
    simpa [correlationMatrix, Matrix.gram_apply] using h.symm
  have h12 : inner ℝ (U 1) (U 2) = p 2 := by
    have h := congrArg (fun R => R 1 2) hU
    simpa [correlationMatrix, Matrix.gram_apply] using h.symm
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h01, hn, one_mul] using abs_real_inner_le_norm (U 0) (U 1)
  · simpa only [h02, hn, one_mul] using abs_real_inner_le_norm (U 0) (U 2)
  · simpa only [h01, h02, h12] using triple_bounds (U 0) (U 1) (U 2) (hn 0) (hn 1) (hn 2)

/-- An explicit two-point planar decomposition, not just density or closure. -/
theorem exists_planar_mixture (p : Triple) (hp : p ∈ elliptope) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∃ q ∈ planar, ∃ z ∈ planar,
      p = lam • q + (1 - lam) • z := by
  obtain ⟨hr, hs, ht⟩ := elliptope_bounds p hp
  let A := Real.sqrt (1 - (p 0) ^ 2)
  let B := Real.sqrt (1 - (p 1) ^ 2)
  have hA : A ^ 2 = 1 - (p 0) ^ 2 := Real.sq_sqrt (by
    have h := abs_le.mp hr; nlinarith [h.1, h.2])
  have hB : B ^ 2 = 1 - (p 1) ^ 2 := Real.sq_sqrt (by
    have h := abs_le.mp hs; nlinarith [h.1, h.2])
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  let X : Vec := (1, 0)
  let Y : Vec := (p 0, A)
  let Zp : Vec := (p 1, B)
  let Zm : Vec := (p 1, -B)
  have hX : PlaneUnit.Unit X := by norm_num [PlaneUnit.Unit, X]
  have hY : PlaneUnit.Unit Y := by dsimp [PlaneUnit.Unit, Y]; linarith
  have hZp : PlaneUnit.Unit Zp := by dsimp [PlaneUnit.Unit, Zp]; linarith
  have hZm : PlaneUnit.Unit Zm := by dsimp [PlaneUnit.Unit, Zm]; nlinarith
  have hqp : triple X Y Zp ∈ planar := ⟨X, Y, Zp, hX, hY, hZp, rfl⟩
  have hqm : triple X Y Zm ∈ planar := ⟨X, Y, Zm, hX, hY, hZm, rfl⟩
  change |p 2 - p 0 * p 1| ≤ A * B at ht
  by_cases hz : A * B = 0
  · have he : p 2 = p 0 * p 1 := by rw [hz] at ht; exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)
    refine ⟨1, by norm_num, le_rfl, triple X Y Zp, hqp, triple X Y Zm, hqm, ?_⟩
    ext i
    fin_cases i <;> simp [triple, X, Y, Zp, dot, he, hz]
  · have hpos : 0 < A * B := lt_of_le_of_ne (mul_nonneg hA0 hB0) (Ne.symm hz)
    let lam := (p 2 - p 0 * p 1 + A * B) / (2 * (A * B))
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity)
    have hlam1 : lam ≤ 1 := (div_le_one (by positivity : 0 < 2 * (A * B))).mpr
      (by linarith [(abs_le.mp ht).2])
    refine ⟨lam, hlam0, hlam1, triple X Y Zp, hqp, triple X Y Zm, hqm, ?_⟩
    ext i
    fin_cases i <;> simp [triple, X, Y, Zp, Zm, dot]
    · ring
    · ring
    · dsimp [lam]
      field_simp [left_ne_zero_of_mul hz, right_ne_zero_of_mul hz]
      ring

theorem elliptope_subset_planar_hull : elliptope ⊆ convexHull ℝ planar := by
  intro p hp
  obtain ⟨lam, hlam0, hlam1, q, hq, z, hz, he⟩ := exists_planar_mixture p hp
  rw [he]
  exact (convex_convexHull ℝ planar) (subset_convexHull ℝ planar hq)
    (subset_convexHull ℝ planar hz) hlam0 (by linarith) (by ring)

end
end UnifiedPSD.TrianglePlanarHull
