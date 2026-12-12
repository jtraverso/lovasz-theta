import GraphTriangle
import GraphPoweredRetention
import Mathlib.Data.ENNReal.Real

/-!
# Finite full-retention thresholds

The threshold is the infimum in the extended nonnegative reals of the
actual full-retention exponents. Empty sets therefore have threshold infinity.
The triangle obstruction and the matrix-derived reciprocal law prove the
finite-threshold equivalence, with an attained endpoint in [2,4].
-/

namespace UnifiedPSD.GraphFullThreshold

open scoped ENNReal

open GraphAllocation GraphPairCapacity GraphReciprocal GraphTriangle
open GraphPoweredRetention GraphRetention

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem triangle_kappa_le_third {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) (r : ℝ) :
    kappa G r ≤ 1 / 3 := by
  apply triangle_retention_obstruction G hab hbc hca r (kappa G r)
  exact (mem_powered_retentionFactors_iff G r (kappa G r)).mp
    (kappa_mem G r) |>.2.2

theorem fullRetentionExponents_nonempty_iff :
    (fullRetentionExponents G).Nonempty ↔ G.CliqueFree 3 := by
  constructor
  · rintro ⟨r, hr⟩ T hT
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := G.is3Clique_iff.mp hT
    have hcap := triangle_kappa_le_third G hab hbc hac.symm r
    rw [hr.2] at hcap
    norm_num at hcap
  · exact triangleFree_fullRetentionExponents_nonempty G

theorem fullRetentionExponents_empty_of_triangle (hG : ¬ G.CliqueFree 3) :
    fullRetentionExponents G = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact hG ((fullRetentionExponents_nonempty_iff G).mp ⟨r, hr⟩)

/-- The infimum convention in (5.1), including the empty-set value. -/
def fullRetentionThreshold : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' fullRetentionExponents G)

theorem threshold_eq_of_isLeast {r₀ : ℝ}
    (h : IsLeast (fullRetentionExponents G) r₀) :
    fullRetentionThreshold G = ENNReal.ofReal r₀ := by
  apply le_antisymm
  · exact sInf_le ⟨r₀, h.1, rfl⟩
  · apply le_sInf
    rintro _ ⟨r, hr, rfl⟩
    exact ENNReal.ofReal_le_ofReal (h.2 hr)

theorem threshold_eq_top_of_triangle (hG : ¬ G.CliqueFree 3) :
    fullRetentionThreshold G = ⊤ := by
  simp [fullRetentionThreshold, fullRetentionExponents_empty_of_triangle G hG]

theorem threshold_eq_ofReal_inf (hG : G.CliqueFree 3) :
    fullRetentionThreshold G = ENNReal.ofReal (sInf (fullRetentionExponents G)) :=
  threshold_eq_of_isLeast G (isLeast_fullRetentionExponents G
    (triangleFree_fullRetentionExponents_nonempty G hG))

/-- The finiteness assertion of Proposition 5.1, for the actual extended infimum. -/
theorem threshold_finite_iff : fullRetentionThreshold G < ⊤ ↔ G.CliqueFree 3 := by
  constructor
  · intro h
    by_contra hG
    rw [threshold_eq_top_of_triangle G hG] at h
    exact (lt_irrefl _ h)
  · intro hG
    rw [threshold_eq_ofReal_inf G hG]
    exact ENNReal.ofReal_lt_top

/-- The two bounds and attainment are proved together for the same threshold. -/
theorem triangleFree_threshold_attained (hG : G.CliqueFree 3) :
    ∃ r₀ ∈ Set.Icc (2 : ℝ) 4,
      fullRetentionThreshold G = ENNReal.ofReal r₀ ∧
      fullRetentionExponents G = Set.Ici r₀ ∧
      kappa G r₀ = 1 := by
  obtain ⟨r₀, hr₀, hleast⟩ := triangleFree_exists_least_fullRetention G hG
  refine ⟨r₀, hr₀, threshold_eq_of_isLeast G hleast, ?_, hleast.1.2⟩
  ext r
  exact ⟨fun hr => hleast.2 hr, fun hr => fullRetentionExponents_mono G hleast.1 hr⟩

theorem triangleFree_threshold_bounds (hG : G.CliqueFree 3) :
    (2 : ℝ≥0∞) ≤ fullRetentionThreshold G ∧ fullRetentionThreshold G ≤ 4 := by
  obtain ⟨r₀, hr₀, heq, _, _⟩ := triangleFree_threshold_attained G hG
  rw [heq]
  constructor
  · simpa using ENNReal.ofReal_le_ofReal hr₀.1
  · simpa using ENNReal.ofReal_le_ofReal hr₀.2

end

end UnifiedPSD.GraphFullThreshold
