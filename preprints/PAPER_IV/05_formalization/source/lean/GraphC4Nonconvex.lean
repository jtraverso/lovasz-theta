import GraphC4Power

/-! # The actual nonconvex marginal-set example of Section 2 -/

namespace UnifiedPSD.GraphC4Nonconvex

open GraphC4 GraphC4Power GraphPairCapacity PoissonRankTwo

noncomputable section

def alternatingMarginal (a b : ℝ) : square.edgeSet → ℝ :=
  fun e => c4Alternating a b (edgeEquiv.symm e)

theorem first_perfect_admissible : PoissonAdmissible square (alternatingMarginal 1 0) := by
  apply (poisson_iff_seven _).mpr
  exact (alternating_capacity_iff 1 0 (by norm_num) (by norm_num)).mpr (by norm_num [pairCapacity])

theorem second_perfect_admissible : PoissonAdmissible square (alternatingMarginal 0 1) := by
  apply (poisson_iff_seven _).mpr
  exact (alternating_capacity_iff 0 1 (by norm_num) (by norm_num)).mpr (by norm_num [pairCapacity])

theorem mixture_not_admissible :
    ¬ PoissonAdmissible square (alternatingMarginal (3 / 4) (1 / 4)) := by
  intro h
  have hh := (alternating_capacity_iff (3 / 4) (1 / 4) (by norm_num) (by norm_num)).mp
    ((poisson_iff_seven _).mp h)
  norm_num [pairCapacity] at hh

theorem mixture_identity :
    (3 / 4 : ℝ) • alternatingMarginal 1 0 + (1 / 4 : ℝ) • alternatingMarginal 0 1 =
      alternatingMarginal (3 / 4) (1 / 4) := by
  funext e
  obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
  simp only [alternatingMarginal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Equiv.symm_apply_apply]
  fin_cases i <;> norm_num [c4Alternating]

/-- Example 2.4, with the laws ranging over all matchings of C4. -/
theorem poissonAdmissible_not_convex :
    ¬ Convex ℝ {z : square.edgeSet → ℝ | PoissonAdmissible square z} := by
  intro h
  have hm := h first_perfect_admissible second_perfect_admissible
    (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num)
  rw [mixture_identity] at hm
  exact mixture_not_admissible hm

end

end UnifiedPSD.GraphC4Nonconvex
