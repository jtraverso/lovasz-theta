import TriangleSupportScalar
import PlaneUnit

/-!
# The rational triangle support oracle with a realized maximizer

The input is three arbitrary rational coefficients. The conclusion includes
an actual planar Gram realization, rational correlations and support value,
and a global inequality for every triple of planar unit vectors.  The zero
coefficient and zero radius cases are included.
-/

namespace UnifiedPSD.TriangleRationalOracle

open PlaneUnit TriangleSupportScalar

noncomputable section

def triangleObjective (a b c : ℝ) (x y z : Vec) : ℝ :=
  a * dot x y + b * dot x z + c * dot y z

theorem linear_inner_le (a b : ℝ) (x y z : Vec)
    (hx : PlaneUnit.Unit x) (hy : PlaneUnit.Unit y) (hz : PlaneUnit.Unit z) :
    a * dot x y + b * dot x z ≤ Real.sqrt (radicand a b (dot y z)) := by
  let w : Vec := (a * y.1 + b * z.1, a * y.2 + b * z.2)
  have hw : w.1 ^ 2 + w.2 ^ 2 = radicand a b (dot y z) := by
    dsimp [PlaneUnit.Unit] at hy hz
    dsimp [w, radicand, dot]
    nlinarith [congrArg (fun q : ℝ => a ^ 2 * q) hy,
      congrArg (fun q : ℝ => b ^ 2 * q) hz]
  have hc := dot_sq_add_cross_sq x w
  rw [hx, one_mul, hw] at hc
  have hr : 0 ≤ radicand a b (dot y z) := by rw [← hw]; positivity
  have hs := Real.sq_sqrt hr
  have hn := Real.sqrt_nonneg (radicand a b (dot y z))
  have he : dot x w = a * dot x y + b * dot x z := by dsimp [dot, w]; ring
  rw [he] at hc
  nlinarith [sq_nonneg (cross x w)]

theorem weighted_dot_le_abs (a : ℝ) (x y : Vec) (hx : PlaneUnit.Unit x) (hy : PlaneUnit.Unit y) :
    a * dot x y ≤ |a| := by
  have hd := abs_le.mpr (dot_mem x y hx hy)
  calc
    a * dot x y ≤ |a * dot x y| := le_abs_self _
    _ = |a| * |dot x y| := abs_mul _ _
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hd (abs_nonneg a)
    _ = |a| := mul_one _

structure RationalWitness (a b c : ℚ) where
  r : ℚ
  s : ℚ
  t : ℚ
  value : ℚ
  x : Vec
  y : Vec
  z : Vec
  x_unit : PlaneUnit.Unit x
  y_unit : PlaneUnit.Unit y
  z_unit : PlaneUnit.Unit z
  xy : dot x y = (r : ℝ)
  xz : dot x z = (s : ℝ)
  yz : dot y z = (t : ℝ)
  attained : triangleObjective a b c x y z = (value : ℝ)
  scalar_maximal : ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
    Real.sqrt (radicand a b τ) + c * τ ≤ (value : ℝ)
  maximal : ∀ X Y Z : Vec, PlaneUnit.Unit X → PlaneUnit.Unit Y → PlaneUnit.Unit Z →
    triangleObjective a b c X Y Z ≤ (value : ℝ)

def signQ (q : ℚ) : ℚ := if 0 ≤ q then 1 else -1

theorem signQ_sq (q : ℚ) : ((signQ q : ℝ)) ^ 2 = 1 := by
  by_cases h : 0 ≤ q <;> simp [signQ, h]

theorem mul_signQ (q : ℚ) : (q : ℝ) * signQ q = |(q : ℝ)| := by
  by_cases h : 0 ≤ q
  · have h' : (0 : ℝ) ≤ q := by exact_mod_cast h
    simp [signQ, h, abs_of_nonneg h']
  · have h' : (q : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
    simp [signQ, h, abs_of_neg h']

def zero_first_witness (b c : ℚ) : RationalWitness 0 b c where
  r := signQ b * signQ c
  s := signQ b
  t := signQ c
  value := |b| + |c|
  x := ((signQ b : ℝ), 0)
  y := ((signQ c : ℝ), 0)
  z := (1, 0)
  x_unit := by simpa [PlaneUnit.Unit] using signQ_sq b
  y_unit := by simpa [PlaneUnit.Unit] using signQ_sq c
  z_unit := by norm_num [PlaneUnit.Unit]
  xy := by simp [dot]
  xz := by simp [dot]
  yz := by simp [dot]
  attained := by simp [triangleObjective, dot, mul_signQ]
  scalar_maximal := by
    intro t ht
    have hc : (c : ℝ) * t ≤ |(c : ℝ)| := by
      calc
        (c : ℝ) * t ≤ |(c : ℝ) * t| := le_abs_self _
        _ = |(c : ℝ)| * |t| := abs_mul _ _
        _ ≤ |(c : ℝ)| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
        _ = |(c : ℝ)| := mul_one _
    simpa [radicand, Real.sqrt_sq_eq_abs] using add_le_add_left hc |(b : ℝ)|
  maximal := by
    intro X Y Z hX hY hZ
    simpa [triangleObjective] using add_le_add
      (weighted_dot_le_abs b X Z hX hZ) (weighted_dot_le_abs c Y Z hY hZ)

def swap_witness {a b c : ℚ} (w : RationalWitness a b c) : RationalWitness b a c where
  r := w.s
  s := w.r
  t := w.t
  value := w.value
  x := w.x
  y := w.z
  z := w.y
  x_unit := w.x_unit
  y_unit := w.z_unit
  z_unit := w.y_unit
  xy := w.xz
  xz := w.xy
  yz := by rw [dot_comm]; exact w.yz
  attained := by simpa [triangleObjective, dot_comm w.z w.y, add_comm] using w.attained
  scalar_maximal := by
    intro t ht
    have hr : radicand (b : ℝ) a t = radicand a b t := by unfold radicand; ring
    rw [hr]
    exact w.scalar_maximal t ht
  maximal := by
    intro X Y Z hX hY hZ
    simpa [triangleObjective, dot_comm Z Y, add_comm] using w.maximal X Z Y hX hZ hY

theorem nonzero_witness (a b c : ℚ) (hab : a * b ≠ 0) :
    Nonempty (RationalWitness a b c) := by
  let ρ := bestRationalRadius a b c
  let τ := bestRationalParameter a b c
  let H := bestRationalValue a b c
  obtain ⟨hρ, hτ, hrad, hH, hm⟩ := rational_scalar_maximum a b c hab
  change (0 : ℝ) ≤ ρ at hρ
  change (τ : ℝ) ∈ Set.Icc (-1) 1 at hτ
  change (ρ : ℝ) ^ 2 = radicand a b τ at hrad
  change (H : ℝ) = (ρ : ℝ) + c * τ at hH
  change ∀ z ∈ Set.Icc (-1 : ℝ) 1,
    Real.sqrt (radicand a b z) + c * z ≤ (H : ℝ) at hm
  let w : ℝ := Real.sqrt (1 - (τ : ℝ) ^ 2)
  have hw0 : 0 ≤ 1 - (τ : ℝ) ^ 2 := by nlinarith [hτ.1, hτ.2]
  have hw : w ^ 2 = 1 - (τ : ℝ) ^ 2 := Real.sq_sqrt hw0
  let Y : Vec := (1, 0)
  let Z : Vec := ((τ : ℝ), w)
  have hY : PlaneUnit.Unit Y := by norm_num [PlaneUnit.Unit, Y]
  have hZ : PlaneUnit.Unit Z := by dsimp [PlaneUnit.Unit, Z]; nlinarith [hw]
  have hYZ : dot Y Z = (τ : ℝ) := by simp [dot, Y, Z]
  have hnorm : ((a : ℝ) + b * τ) ^ 2 + ((b : ℝ) * w) ^ 2 = (ρ : ℝ) ^ 2 := by
    have hbw := congrArg (fun q : ℝ => (b : ℝ) ^ 2 * q) hw
    dsimp [radicand] at hrad
    nlinarith [hbw, hrad]
  have hbound : ∀ X Y Z : Vec, PlaneUnit.Unit X → PlaneUnit.Unit Y → PlaneUnit.Unit Z →
      triangleObjective a b c X Y Z ≤ (H : ℝ) := by
    intro X' Y' Z' hX' hY' hZ'
    have hlin := linear_inner_le a b X' Y' Z' hX' hY' hZ'
    have hmax := hm (dot Y' Z') (dot_mem Y' Z' hY' hZ')
    dsimp [triangleObjective]
    linarith
  by_cases hρ0 : ρ = 0
  · have hρ0' : (ρ : ℝ) = 0 := by exact_mod_cast hρ0
    have hab0 : (a : ℝ) + b * τ = 0 := by
      rw [hρ0'] at hnorm
      nlinarith [sq_nonneg ((b : ℝ) * w)]
    refine ⟨{ r := 1
              s := τ
              t := τ
              value := H
              x := Y
              y := Y
              z := Z
              x_unit := hY
              y_unit := hY
              z_unit := hZ
              xy := by simp [dot, Y]
              xz := hYZ
              yz := hYZ
              attained := ?_
              scalar_maximal := hm
              maximal := hbound }⟩
    dsimp [triangleObjective]
    rw [hYZ]
    have hYY : dot Y Y = 1 := by simp [dot, Y]
    rw [hYY]
    rw [hρ0'] at hH
    linarith
  · have hρ0' : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ0
    let r : ℚ := (a + b * τ) / ρ
    let s : ℚ := (b + a * τ) / ρ
    let X : Vec := (((a : ℝ) + b * τ) / ρ, ((b : ℝ) * w) / ρ)
    have hX : PlaneUnit.Unit X := by
      dsimp [PlaneUnit.Unit, X]
      rw [div_pow, div_pow, ← add_div, hnorm]
      exact div_self (pow_ne_zero 2 hρ0')
    have hXY : dot X Y = (r : ℝ) := by simp [dot, X, Y, r]
    have hXZ : dot X Z = (s : ℝ) := by
      dsimp [dot, X, Z, s]
      push_cast
      field_simp
      nlinarith [congrArg (fun q : ℝ => (b : ℝ) * q) hw]
    refine ⟨{ r := r
              s := s
              t := τ
              value := H
              x := X
              y := Y
              z := Z
              x_unit := hX
              y_unit := hY
              z_unit := hZ
              xy := hXY
              xz := hXZ
              yz := hYZ
              attained := ?_
              scalar_maximal := hm
              maximal := hbound }⟩
    dsimp [triangleObjective]
    rw [hXY, hXZ, hYZ, hH]
    have hval := TriangleScalar.reconstructed_objective
      (a : ℝ) b c ρ τ hρ0' hrad
    simpa [r, s] using hval

/-- Every rational triangle objective has a rational support value and a
planar maximizing triple with all three correlations rational. -/
theorem exists_rational_witness (a b c : ℚ) : Nonempty (RationalWitness a b c) := by
  by_cases ha : a = 0
  · subst a
    exact ⟨zero_first_witness b c⟩
  · by_cases hb : b = 0
    · subst b
      exact ⟨swap_witness (zero_first_witness a c)⟩
    · exact nonzero_witness a b c (mul_ne_zero ha hb)

end

end UnifiedPSD.TriangleRationalOracle
