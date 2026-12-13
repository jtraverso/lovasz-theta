import RationalHeightBounds
import TriangleRationalOracle

/-! # Explicit arithmetic bounds for the rational triangle oracle

The evaluator below contains only rational operations, order tests and
choices between their results. Its outputs agree with the scalar oracle
already connected to the triangle support problem.
-/

namespace UnifiedPSD.RationalOracleBounds

open RationalHeightBounds TriangleSupportScalar TriangleRationalOracle

structure OracleData where
  r : ℚ
  s : ℚ
  t : ℚ
  value : ℚ
  deriving DecidableEq, Repr

/-- The rational data of the planar optimizer, evaluated by a fixed program. -/
def triangleOracle (a b c : ℚ) : OracleData :=
  if a = 0 then
    ⟨signQ b * signQ c, signQ b, signQ c, |b| + |c|⟩
  else if b = 0 then
    ⟨signQ a, signQ a * signQ c, signQ c, |a| + |c|⟩
  else
    let ρ := bestRationalRadius a b c
    let τ := bestRationalParameter a b c
    let H := bestRationalValue a b c
    if ρ = 0 then ⟨1, τ, τ, H⟩
    else ⟨(a + b * τ) / ρ, (b + a * τ) / ρ, τ, H⟩

theorem radius_bits (a b c : ℚ) (L : ℕ)
    (ha : BitsBound a L) (hb : BitsBound b L) (hc : BitsBound c L) :
    BitsBound (bestRationalRadius a b c) (3 * L + 2) := by
  have hq : BitsBound (c / (2 * a * b)) (3 * L + 1) := by
    convert hc.div ((bits_two.mul ha).mul hb) using 1; omega
  have hl : BitsBound (abs (|a| - |b|)) (2 * L + 1) := by
    convert (ha.abs.sub hb.abs).abs using 1; omega
  have hu : BitsBound (|a| + |b|) (2 * L + 1) := by
    convert ha.abs.add hb.abs using 1; omega
  have hs : BitsBound (-1 / (2 * (c / (2 * a * b)))) (3 * L + 2) := by
    convert bits_one.neg.div (bits_two.mul hq) using 1; omega
  dsimp only [bestRationalRadius]
  split_ifs
  · exact hu.mono (by omega)
  · exact (hu.mono (by omega)).min ((hl.mono (by omega)).max hs)

theorem parameter_bits (a b c : ℚ) (L : ℕ)
    (ha : BitsBound a L) (hb : BitsBound b L) (hc : BitsBound c L) :
    BitsBound (bestRationalParameter a b c) (12 * L + 7) := by
  have hρ := radius_bits a b c L ha hb hc
  unfold bestRationalParameter
  convert ((hρ.sq.sub ha.sq).sub hb.sq).div ((bits_two.mul ha).mul hb) using 1
  omega

theorem value_bits (a b c : ℚ) (L : ℕ)
    (ha : BitsBound a L) (hb : BitsBound b L) (hc : BitsBound c L) :
    BitsBound (bestRationalValue a b c) (16 * L + 10) := by
  have hρ := radius_bits a b c L ha hb hc
  have hτ := parameter_bits a b c L ha hb hc
  unfold bestRationalValue
  convert hρ.add (hc.mul hτ) using 1
  omega

theorem signQ_bits (q : ℚ) : BitsBound (signQ q) 0 := by
  unfold signQ
  split_ifs
  · exact bits_one
  · exact bits_one.neg

theorem triangleOracle_bits (a b c : ℚ) (L : ℕ)
    (ha : BitsBound a L) (hb : BitsBound b L) (hc : BitsBound c L) :
    BitsBound (triangleOracle a b c).r (17 * L + 10) ∧
    BitsBound (triangleOracle a b c).s (17 * L + 10) ∧
    BitsBound (triangleOracle a b c).t (17 * L + 10) ∧
    BitsBound (triangleOracle a b c).value (17 * L + 10) := by
  have hρ := radius_bits a b c L ha hb hc
  have hτ := parameter_bits a b c L ha hb hc
  have hH := value_bits a b c L ha hb hc
  dsimp only [triangleOracle]
  split_ifs
  · exact ⟨((signQ_bits b).mul (signQ_bits c)).mono (by omega),
      (signQ_bits b).mono (by omega), (signQ_bits c).mono (by omega),
      (hb.abs.add hc.abs).mono (by omega)⟩
  · exact ⟨(signQ_bits a).mono (by omega),
      ((signQ_bits a).mul (signQ_bits c)).mono (by omega),
      (signQ_bits c).mono (by omega), (ha.abs.add hc.abs).mono (by omega)⟩
  · exact ⟨bits_one.mono (by omega), hτ.mono (by omega), hτ.mono (by omega), hH.mono (by omega)⟩
  · refine ⟨?_, ?_, hτ.mono (by omega), hH.mono (by omega)⟩
    · convert (ha.add (hb.mul hτ)).div hρ using 1; omega
    · convert (hb.add (ha.mul hτ)).div hρ using 1; omega

/-- The value returned by the explicit rational evaluator is the global
triangle support value, including zero coefficients. -/
theorem triangleOracle_value_correct (a b c : ℚ) :
    ∃ w : RationalWitness a b c, w.value = (triangleOracle a b c).value := by
  by_cases ha : a = 0
  · subst a
    exact ⟨zero_first_witness b c, by simp [triangleOracle, zero_first_witness]⟩
  · by_cases hb : b = 0
    · subst b
      exact ⟨swap_witness (zero_first_witness a c), by simp [triangleOracle, ha, swap_witness, zero_first_witness]⟩
    · obtain ⟨w⟩ := nonzero_witness a b c (mul_ne_zero ha hb)
      have hv : (w.value : ℝ) = bestRationalValue a b c := by
        obtain ⟨_, hτ, hrad, hval, hmax⟩ := rational_scalar_maximum a b c (mul_ne_zero ha hb)
        have h₁ := w.scalar_maximal (bestRationalParameter a b c) hτ
        have hρ := (rational_scalar_maximum a b c (mul_ne_zero ha hb)).1
        have hs : Real.sqrt (radicand a b (bestRationalParameter a b c)) = bestRationalRadius a b c := by
          rw [← hrad, Real.sqrt_sq hρ]
        rw [hs, ← hval] at h₁
        have h₂ : (w.value : ℝ) ≤ bestRationalValue a b c := by
          have hlin := linear_inner_le a b w.x w.y w.z w.x_unit w.y_unit w.z_unit
          have hm := hmax (PlaneUnit.dot w.y w.z) (PlaneUnit.dot_mem _ _ w.y_unit w.z_unit)
          rw [← w.attained]
          unfold triangleObjective
          linarith
        exact le_antisymm h₂ h₁
      refine ⟨w, ?_⟩
      have hv' : w.value = bestRationalValue a b c := by exact_mod_cast hv
      by_cases hρ : bestRationalRadius a b c = 0 <;> simp [triangleOracle, ha, hb, hv', hρ]

/-- Both reduced numerator and denominator have linear binary length. -/
theorem triangleOracle_binary_lengths (a b c : ℚ) (L : ℕ)
    (ha : BitsBound a L) (hb : BitsBound b L) (hc : BitsBound c L) :
    ∀ q ∈ [(triangleOracle a b c).r, (triangleOracle a b c).s,
      (triangleOracle a b c).t, (triangleOracle a b c).value],
      q.num.natAbs.size ≤ 17 * L + 11 ∧ q.den.size ≤ 17 * L + 11 := by
  obtain ⟨hr, hs, ht, hH⟩ := triangleOracle_bits a b c L ha hb hc
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · simpa [Nat.add_assoc] using binary_length_le hr
  · simpa [Nat.add_assoc] using binary_length_le hs
  · simpa [Nat.add_assoc] using binary_length_le ht
  · simpa [Nat.add_assoc] using binary_length_le hH

end UnifiedPSD.RationalOracleBounds
