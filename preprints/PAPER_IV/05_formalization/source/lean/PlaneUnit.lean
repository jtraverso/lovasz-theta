import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Algebraic unit-circle coordinates and half-angle reconstruction -/

namespace UnifiedPSD.PlaneUnit

noncomputable section

abbrev Vec := ℝ × ℝ

def Unit (u : Vec) : Prop := u.1 ^ 2 + u.2 ^ 2 = 1
def dot (u v : Vec) : ℝ := u.1 * v.1 + u.2 * v.2
def cross (u v : Vec) : ℝ := u.1 * v.2 - u.2 * v.1
def rotate (u v : Vec) : Vec := (dot u v, cross u v)
def double (u : Vec) : Vec := (u.1 ^ 2 - u.2 ^ 2, 2 * u.1 * u.2)

theorem dot_comm (u v : Vec) : dot u v = dot v u := by unfold dot; ring

theorem dot_sq_add_cross_sq (u v : Vec) :
    (dot u v) ^ 2 + (cross u v) ^ 2 =
      (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
  unfold dot cross
  ring

theorem dot_mem (u v : Vec) (hu : Unit u) (hv : Unit v) :
    dot u v ∈ Set.Icc (-1) 1 := by
  have h := dot_sq_add_cross_sq u v
  rw [hu, hv] at h
  constructor <;> nlinarith [sq_nonneg (cross u v)]

theorem first_mem (u : Vec) (hu : Unit u) : u.1 ∈ Set.Icc (-1) 1 := by
  dsimp [Unit] at hu
  constructor <;> nlinarith [sq_nonneg u.2]

theorem rotate_unit (u v : Vec) (hu : Unit u) (hv : Unit v) : Unit (rotate u v) := by
  exact (dot_sq_add_cross_sq u v).trans (by rw [hu, hv]; norm_num)

theorem rotate_dot (u v w : Vec) (hu : Unit u) :
    dot (rotate u v) (rotate u w) = dot v w := by
  have h : dot (rotate u v) (rotate u w) = (u.1 ^ 2 + u.2 ^ 2) * dot v w := by
    simp only [rotate, dot, cross]
    ring
  dsimp [Unit] at hu
  simpa only [hu, one_mul] using h

theorem double_unit (u : Vec) (hu : Unit u) : Unit (double u) := by
  dsimp [Unit] at hu
  have h : (u.1 ^ 2 - u.2 ^ 2) ^ 2 + (2 * u.1 * u.2) ^ 2 =
      (u.1 ^ 2 + u.2 ^ 2) ^ 2 := by ring
  simpa only [Unit, double, hu, one_pow] using h

theorem double_dot (u v : Vec) (hu : Unit u) (hv : Unit v) :
    dot (double u) (double v) = 2 * (dot u v) ^ 2 - 1 := by
  dsimp [Unit] at hu hv
  have h : dot (double u) (double v) = 2 * (dot u v) ^ 2 -
      (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
    unfold dot double
    ring
  simpa only [hu, hv, one_mul] using h

/-- An algebraic half-angle exists at every unit-circle point, including
the exceptional point with first coordinate minus one. -/
theorem exists_half (p : Vec) (hp : Unit p) :
    ∃ u : Vec, Unit u ∧ double u = p := by
  have hpm := first_mem p hp
  have hs : 0 ≤ (1 + p.1) / 2 := by linarith [hpm.1]
  let s := Real.sqrt ((1 + p.1) / 2)
  have hsq : s ^ 2 = (1 + p.1) / 2 := Real.sq_sqrt hs
  by_cases hzero : s = 0
  · have hp1 : p.1 = -1 := by rw [hzero] at hsq; norm_num at hsq; linarith
    have hp2 : p.2 = 0 := by dsimp [Unit] at hp; rw [hp1] at hp; nlinarith [sq_nonneg p.2]
    refine ⟨(0, 1), by norm_num [Unit], ?_⟩
    ext <;> simp [double, hp1, hp2]
  · let u : Vec := (s, p.2 / (2 * s))
    have hnorm : Unit u := by
      dsimp [Unit, u]
      apply (mul_right_cancel₀ (show (4 : ℝ) * s ^ 2 ≠ 0 from
        mul_ne_zero (by norm_num) (pow_ne_zero 2 hzero)))
      have hpu := hp
      dsimp [Unit] at hpu
      field_simp
      nlinarith [hpu, hsq]
    refine ⟨u, hnorm, ?_⟩
    ext
    · change s ^ 2 - (p.2 / (2 * s)) ^ 2 = p.1
      have hn := hnorm
      dsimp [Unit, u] at hn
      nlinarith [hn, hsq]
    · change 2 * s * (p.2 / (2 * s)) = p.2
      field_simp

/-- Three unit vectors produce two unit half-angle vectors. Their five
squared entries are affine functions of the three correlations. -/
theorem halfangle_reconstruction (x y z : Vec)
    (hx : Unit x) (hy : Unit y) (hz : Unit z) :
    ∃ u v : Vec, Unit u ∧ Unit v ∧
      u.1 ^ 2 = (1 + dot x y) / 2 ∧ u.2 ^ 2 = (1 - dot x y) / 2 ∧
      v.1 ^ 2 = (1 + dot x z) / 2 ∧ v.2 ^ 2 = (1 - dot x z) / 2 ∧
      (dot u v) ^ 2 = (1 + dot y z) / 2 := by
  obtain ⟨u, hu, hup⟩ := exists_half (rotate x y) (rotate_unit x y hx hy)
  obtain ⟨v, hv, hvp⟩ := exists_half (rotate x z) (rotate_unit x z hx hz)
  have hup1 := congrArg Prod.fst hup
  have hvp1 := congrArg Prod.fst hvp
  change u.1 ^ 2 - u.2 ^ 2 = dot x y at hup1
  change v.1 ^ 2 - v.2 ^ 2 = dot x z at hvp1
  have hdot := double_dot u v hu hv
  rw [hup, hvp, rotate_dot x y z hx] at hdot
  dsimp [Unit] at hu hv
  refine ⟨u, v, hu, hv, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end

end UnifiedPSD.PlaneUnit
