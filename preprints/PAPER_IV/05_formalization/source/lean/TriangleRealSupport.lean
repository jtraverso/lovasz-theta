import BookPairImages

/-! The support function of the full order-three elliptope for arbitrary
real coefficients, with the attained one-variable formula (3.4). -/

namespace UnifiedPSD.TriangleRealSupport
open TrianglePlanarHull BookPairImages PlaneUnit TriangleSupportScalar

noncomputable section

def score (a b c : ℝ) (p : Triple) : ℝ := a * p 0 + b * p 1 + c * p 2
def support (a b c : ℝ) : ℝ := sSup (score a b c '' elliptope)
def scalar (a b c t : ℝ) : ℝ := Real.sqrt (radicand a b t) + c * t

theorem elliptope_nonempty : elliptope.Nonempty := by
  refine ⟨triple (1, 0) (1, 0) (1, 0), planar_subset ?_⟩
  exact ⟨(1, 0), (1, 0), (1, 0), by norm_num [PlaneUnit.Unit],
    by norm_num [PlaneUnit.Unit], by norm_num [PlaneUnit.Unit], rfl⟩

theorem continuous_score (a b c : ℝ) : Continuous (score a b c) := by
  unfold score; fun_prop

theorem support_attained (a b c : ℝ) :
    ∃ p ∈ elliptope, score a b c p = support a b c := by
  obtain ⟨p, hp, hm⟩ := elliptope_compact.exists_isMaxOn elliptope_nonempty
    (continuous_score a b c).continuousOn
  refine ⟨p, hp, ?_⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨p, hp, rfl⟩, by rintro z ⟨q, hq, rfl⟩; exact hm hq⟩

theorem score_le_support (a b c : ℝ) (p : Triple) (hp : p ∈ elliptope) :
    score a b c p ≤ support a b c :=
  le_csSup ((elliptope_compact.image (continuous_score a b c)).bddAbove) ⟨p, hp, rfl⟩

theorem planar_support_attained (a b c : ℝ) :
    ∃ p ∈ planar, score a b c p = support a b c := by
  obtain ⟨p, hp, he⟩ := support_attained a b c
  obtain ⟨lam, hl0, hl1, q, hq, z, hz, hmix⟩ := exists_planar_mixture p hp
  have hqle := score_le_support a b c q (planar_subset hq)
  have hzle := score_le_support a b c z (planar_subset hz)
  have hs : score a b c p = lam * score a b c q + (1 - lam) * score a b c z := by
    rw [hmix]
    simp only [score, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  by_cases hqz : score a b c q ≤ score a b c z
  · refine ⟨z, hz, le_antisymm hzle ?_⟩
    nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hqz)]
  · refine ⟨q, hq, le_antisymm hqle ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr (le_of_not_ge hqz))]

theorem exists_linear_unit (w : Vec) :
    ∃ x : Vec, PlaneUnit.Unit x ∧ dot x w = Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
  let s := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
  have hs : s ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hzero : s = 0
  · have hw1 : w.1 = 0 := by nlinarith [sq_nonneg w.2]
    refine ⟨(1, 0), by norm_num [PlaneUnit.Unit], ?_⟩
    change dot (1, 0) w = s
    simp [dot, hw1, hzero]
  · refine ⟨(w.1 / s, w.2 / s), ?_, ?_⟩
    · dsimp [PlaneUnit.Unit]
      rw [div_pow, div_pow, ← add_div, ← hs]
      exact div_self (pow_ne_zero 2 hzero)
    · change w.1 / s * w.1 + w.2 / s * w.2 = s
      field_simp
      nlinarith

theorem scalar_planar_realization (a b c t : ℝ) (ht : t ∈ Set.Icc (-1) 1) :
    ∃ p ∈ planar, score a b c p = scalar a b c t := by
  let v := Real.sqrt (1 - t ^ 2)
  have hv : v ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  let y : Vec := (1, 0)
  let z : Vec := (t, v)
  let w : Vec := (a + b * t, b * v)
  obtain ⟨x, hx, he⟩ := exists_linear_unit w
  have hy : PlaneUnit.Unit y := by norm_num [PlaneUnit.Unit, y]
  have hz : PlaneUnit.Unit z := by dsimp [PlaneUnit.Unit, z]; nlinarith
  have hw : w.1 ^ 2 + w.2 ^ 2 = radicand a b t := by
    dsimp [w, radicand]
    nlinarith [congrArg (fun q : ℝ => b ^ 2 * q) hv]
  refine ⟨triple x y z, ⟨x, y, z, hx, hy, hz, rfl⟩, ?_⟩
  rw [hw] at he
  have hval : score a b c (triple x y z) = dot x w + c * t := by
    dsimp [score, triple, dot, y, z, w]
    ring
  rw [hval, he]
  rfl

theorem scalar_le_support (a b c t : ℝ) (ht : t ∈ Set.Icc (-1) 1) :
    scalar a b c t ≤ support a b c := by
  obtain ⟨p, hp, he⟩ := scalar_planar_realization a b c t ht
  rw [← he]
  exact score_le_support a b c p (planar_subset hp)

theorem scalar_maximum (a b c : ℝ) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, scalar a b c t = support a b c ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, scalar a b c s ≤ scalar a b c t := by
  obtain ⟨p, ⟨x, y, z, hx, hy, hz, rfl⟩, he⟩ := planar_support_attained a b c
  let t := dot y z
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 := dot_mem y z hy hz
  have hlin := TriangleRationalOracle.linear_inner_le a b x y z hx hy hz
  have hlo := scalar_le_support a b c t ht
  have hval : scalar a b c t = support a b c := by
    dsimp [score, triple] at he
    dsimp [scalar, t] at hlo ⊢
    linarith
  exact ⟨t, ht, hval, fun s hs => hval ▸ scalar_le_support a b c s hs⟩

/-- Equation (3.4), with its maximum attained and no rationality restriction. -/
theorem support_eq_scalar_maximum (a b c : ℝ) :
    support a b c = sSup (scalar a b c '' Set.Icc (-1) 1) := by
  obtain ⟨t, ht, he, hm⟩ := scalar_maximum a b c
  rw [← he]
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨t, ht, rfl⟩, by rintro z ⟨s, hs, rfl⟩; exact hm s hs⟩

end
end UnifiedPSD.TriangleRealSupport
