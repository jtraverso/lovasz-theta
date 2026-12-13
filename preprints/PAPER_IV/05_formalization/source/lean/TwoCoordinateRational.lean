import TriangleRationalOracle

/-! # A rational squared-coordinate maximizer on each pair of coordinates -/

namespace UnifiedPSD.TwoCoordinateRational

open PlaneUnit TriangleRationalOracle

noncomputable section

def twoObjective (a₁ a₂ b₁ b₂ c : ℝ) (u v : Vec) : ℝ :=
  a₁ * u.1 ^ 2 + a₂ * u.2 ^ 2 + b₁ * v.1 ^ 2 + b₂ * v.2 ^ 2 +
    c * (dot u v) ^ 2

theorem objective_double (a₁ a₂ b₁ b₂ c : ℝ) (u v : Vec)
    (hu : PlaneUnit.Unit u) (hv : PlaneUnit.Unit v) :
    twoObjective a₁ a₂ b₁ b₂ c u v =
      (a₁ + a₂ + b₁ + b₂ + c +
        triangleObjective (a₁ - a₂) (b₁ - b₂) c (1, 0) (double u) (double v)) / 2 := by
  unfold triangleObjective
  rw [double_dot u v hu hv]
  simp only [dot, double, one_mul, zero_mul, add_zero]
  dsimp [PlaneUnit.Unit] at hu hv
  unfold twoObjective dot
  have ha := congrArg (fun x : ℝ => (a₁ + a₂) * x) hu
  have hb := congrArg (fun x : ℝ => (b₁ + b₂) * x) hv
  nlinarith [ha, hb]

structure RationalPairWitness (a₁ a₂ b₁ b₂ c : ℚ) where
  u : Vec
  v : Vec
  u_unit : PlaneUnit.Unit u
  v_unit : PlaneUnit.Unit v
  u₁sq : ℚ
  u₂sq : ℚ
  v₁sq : ℚ
  v₂sq : ℚ
  dotsq : ℚ
  value : ℚ
  u₁_value : u.1 ^ 2 = (u₁sq : ℝ)
  u₂_value : u.2 ^ 2 = (u₂sq : ℝ)
  v₁_value : v.1 ^ 2 = (v₁sq : ℝ)
  v₂_value : v.2 ^ 2 = (v₂sq : ℝ)
  dot_value : (dot u v) ^ 2 = (dotsq : ℝ)
  attained : twoObjective a₁ a₂ b₁ b₂ c u v = (value : ℝ)
  maximal : ∀ x y : Vec, PlaneUnit.Unit x → PlaneUnit.Unit y →
    twoObjective a₁ a₂ b₁ b₂ c x y ≤ (value : ℝ)

/-- Arbitrary signed rational coefficients admit a realized planar optimum
with every squared coordinate and the squared coupling rational. -/
theorem exists_rational_pair (a₁ a₂ b₁ b₂ c : ℚ) :
    Nonempty (RationalPairWitness a₁ a₂ b₁ b₂ c) := by
  obtain ⟨w⟩ := exists_rational_witness (a₁ - a₂) (b₁ - b₂) c
  obtain ⟨u, v, hu, hv, hu₁, hu₂, hv₁, hv₂, huv⟩ :=
    halfangle_reconstruction w.x w.y w.z w.x_unit w.y_unit w.z_unit
  rw [w.xy] at hu₁ hu₂
  rw [w.xz] at hv₁ hv₂
  rw [w.yz] at huv
  refine ⟨{ u := u
            v := v
            u_unit := hu
            v_unit := hv
            u₁sq := (1 + w.r) / 2
            u₂sq := (1 - w.r) / 2
            v₁sq := (1 + w.s) / 2
            v₂sq := (1 - w.s) / 2
            dotsq := (1 + w.t) / 2
            value := (a₁ + a₂ + b₁ + b₂ + c + w.value) / 2
            u₁_value := by exact_mod_cast hu₁
            u₂_value := by exact_mod_cast hu₂
            v₁_value := by exact_mod_cast hv₁
            v₂_value := by exact_mod_cast hv₂
            dot_value := by exact_mod_cast huv
            attained := ?_
            maximal := ?_ }⟩
  · have h := w.attained
    unfold triangleObjective at h
    rw [w.xy, w.xz, w.yz] at h
    unfold twoObjective
    rw [hu₁, hu₂, hv₁, hv₂, huv]
    push_cast at h ⊢
    nlinarith [h]
  · intro x y hx hy
    rw [objective_double a₁ a₂ b₁ b₂ c x y hx hy]
    have h := w.maximal (1, 0) (double x) (double y)
      (by norm_num [PlaneUnit.Unit]) (double_unit x hx) (double_unit y hy)
    push_cast at h ⊢
    linarith

end

end UnifiedPSD.TwoCoordinateRational
