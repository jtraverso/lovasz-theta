import RationalOracleRealization
import TwoCoordinateRational

/-! # The computable rational oracle on a coordinate pair

The six rational outputs below are obtained by one call to the triangle
oracle. They are the squared coordinates, squared coupling and value of
a genuine global maximizer. Their reduced numerator and denominator
lengths are bounded explicitly in the binary input length.
-/

namespace UnifiedPSD.PairRationalOracle

open PlaneUnit TriangleRationalOracle TwoCoordinateRational
  RationalHeightBounds RationalOracleBounds RationalOracleRealization

structure PairData where
  u₁sq : ℚ
  u₂sq : ℚ
  v₁sq : ℚ
  v₂sq : ℚ
  dotsq : ℚ
  value : ℚ
  deriving DecidableEq, Repr

/-- A fixed rational program, with one triangle-oracle evaluation. -/
def pairOracle (a₁ a₂ b₁ b₂ c : ℚ) : PairData :=
  let w := triangleOracle (a₁ - a₂) (b₁ - b₂) c
  ⟨(1 + w.r) / 2, (1 - w.r) / 2,
    (1 + w.s) / 2, (1 - w.s) / 2, (1 + w.t) / 2,
    (a₁ + a₂ + b₁ + b₂ + c + w.value) / 2⟩

/-- Every output of the program is realized by the same planar optimizer. -/
theorem pairOracle_realized (a₁ a₂ b₁ b₂ c : ℚ) :
    ∃ w : RationalPairWitness a₁ a₂ b₁ b₂ c,
      w.u₁sq = (pairOracle a₁ a₂ b₁ b₂ c).u₁sq ∧
      w.u₂sq = (pairOracle a₁ a₂ b₁ b₂ c).u₂sq ∧
      w.v₁sq = (pairOracle a₁ a₂ b₁ b₂ c).v₁sq ∧
      w.v₂sq = (pairOracle a₁ a₂ b₁ b₂ c).v₂sq ∧
      w.dotsq = (pairOracle a₁ a₂ b₁ b₂ c).dotsq ∧
      w.value = (pairOracle a₁ a₂ b₁ b₂ c).value := by
  obtain ⟨w, hr, hs, ht, hval⟩ := triangleOracle_realized (a₁ - a₂) (b₁ - b₂) c
  obtain ⟨u, v, hu, hv, hu₁, hu₂, hv₁, hv₂, huv⟩ :=
    halfangle_reconstruction w.x w.y w.z w.x_unit w.y_unit w.z_unit
  rw [w.xy] at hu₁ hu₂
  rw [w.xz] at hv₁ hv₂
  rw [w.yz] at huv
  let witness : RationalPairWitness a₁ a₂ b₁ b₂ c := {
    u := u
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
    attained := by
      have h := w.attained
      unfold triangleObjective at h
      rw [w.xy, w.xz, w.yz] at h
      unfold twoObjective
      rw [hu₁, hu₂, hv₁, hv₂, huv]
      push_cast at h ⊢
      nlinarith [h]
    maximal := by
      intro x y hx hy
      rw [objective_double a₁ a₂ b₁ b₂ c x y hx hy]
      have h := w.maximal (1, 0) (double x) (double y)
        (by norm_num [PlaneUnit.Unit]) (double_unit x hx) (double_unit y hy)
      push_cast at h ⊢
      linarith }
  exact ⟨witness, by simp [witness, pairOracle, hr],
    by simp [witness, pairOracle, hr], by simp [witness, pairOracle, hs],
    by simp [witness, pairOracle, hs], by simp [witness, pairOracle, ht],
    by simp [witness, pairOracle, hval]⟩

theorem pairOracle_bits (a₁ a₂ b₁ b₂ c : ℚ) (L : ℕ)
    (ha₁ : BitsBound a₁ L) (ha₂ : BitsBound a₂ L)
    (hb₁ : BitsBound b₁ L) (hb₂ : BitsBound b₂ L) (hc : BitsBound c L) :
    ∀ q ∈ [(pairOracle a₁ a₂ b₁ b₂ c).u₁sq,
      (pairOracle a₁ a₂ b₁ b₂ c).u₂sq,
      (pairOracle a₁ a₂ b₁ b₂ c).v₁sq,
      (pairOracle a₁ a₂ b₁ b₂ c).v₂sq,
      (pairOracle a₁ a₂ b₁ b₂ c).dotsq,
      (pairOracle a₁ a₂ b₁ b₂ c).value], BitsBound q (64 * (L + 1)) := by
  have hα : BitsBound (a₁ - a₂) (2 * L + 1) := by
    convert ha₁.sub ha₂ using 1; omega
  have hβ : BitsBound (b₁ - b₂) (2 * L + 1) := by
    convert hb₁.sub hb₂ using 1; omega
  obtain ⟨hr, hs, ht, hval⟩ := triangleOracle_bits (a₁ - a₂) (b₁ - b₂) c
    (2 * L + 1) hα hβ (hc.mono (by omega))
  have hsum := (((ha₁.add ha₂).add hb₁).add hb₂).add hc
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((bits_one.add hr).div bits_two).mono (by omega)
  · exact ((bits_one.sub hr).div bits_two).mono (by omega)
  · exact ((bits_one.add hs).div bits_two).mono (by omega)
  · exact ((bits_one.sub hs).div bits_two).mono (by omega)
  · exact ((bits_one.add ht).div bits_two).mono (by omega)
  · exact ((hsum.add hval).div bits_two).mono (by omega)

theorem pairOracle_binary_lengths (a₁ a₂ b₁ b₂ c : ℚ) (L : ℕ)
    (ha₁ : BitsBound a₁ L) (ha₂ : BitsBound a₂ L)
    (hb₁ : BitsBound b₁ L) (hb₂ : BitsBound b₂ L) (hc : BitsBound c L) :
    ∀ q ∈ [(pairOracle a₁ a₂ b₁ b₂ c).u₁sq,
      (pairOracle a₁ a₂ b₁ b₂ c).u₂sq,
      (pairOracle a₁ a₂ b₁ b₂ c).v₁sq,
      (pairOracle a₁ a₂ b₁ b₂ c).v₂sq,
      (pairOracle a₁ a₂ b₁ b₂ c).dotsq,
      (pairOracle a₁ a₂ b₁ b₂ c).value],
      q.num.natAbs.size ≤ 64 * (L + 1) + 1 ∧ q.den.size ≤ 64 * (L + 1) + 1 := by
  intro q hq
  exact binary_length_le (pairOracle_bits a₁ a₂ b₁ b₂ c L ha₁ ha₂ hb₁ hb₂ hc q hq)

end UnifiedPSD.PairRationalOracle
