import GraphRetention
import GraphReciprocal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Monotone

/-!
# Retention of the actual powered sparse PSD image

This module connects the finite-law retention constant to arbitrary
supported correlation matrices. It proves endpoint attainment, the exact
interval of factors, exponent monotonicity, and the closed upper interval
of full-retention exponents. The value on triangle-free graphs is one for
every exponent at least four by the matrix-derived reciprocal law.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphPoweredRetention

open GraphAllocation GraphPairCapacity GraphPoissonTopology GraphPoissonThinning
open GraphRetention GraphReciprocal

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def poweredEdge (R : Matrix V V ℝ) (r : ℝ) (e : G.edgeSet) : ℝ :=
  |R (edgeLeft G e) (edgeRight G e)| ^ r

/-- The raw powered image, before any convexification. -/
def poweredImage (r : ℝ) : Set (G.edgeSet → ℝ) :=
  {x | ∃ R : Matrix V V ℝ, SupportedCorrelation G R ∧ poweredEdge G R r = x}

def kappa (r : ℝ) : ℝ := retentionConstant G (poweredImage G r)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem poweredEdge_nonneg (R : Matrix V V ℝ) (r : ℝ) (e : G.edgeSet) :
    0 ≤ poweredEdge G R r e := Real.rpow_nonneg (abs_nonneg _) _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem poweredImage_nonneg (r : ℝ) :
    ∀ x ∈ poweredImage G r, ∀ e, 0 ≤ x e := by
  rintro x ⟨R, hR, rfl⟩ e
  exact poweredEdge_nonneg G R r e

omit [DecidableRel G.Adj] in
theorem poweredEdge_le_one (R : Matrix V V ℝ) (hR : SupportedCorrelation G R)
    {r : ℝ} (hr : 0 ≤ r) (e : G.edgeSet) : poweredEdge G R r e ≤ 1 :=
  Real.rpow_le_one (abs_nonneg _)
    (supported_entry_abs_le_one G R hR (edgeLeft G e) (edgeRight G e)) hr

omit [DecidableRel G.Adj] in
theorem poweredEdge_antitone (R : Matrix V V ℝ) (hR : SupportedCorrelation G R)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (e : G.edgeSet) :
    poweredEdge G R s e ≤ poweredEdge G R r e :=
  Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
    (supported_entry_abs_le_one G R hR (edgeLeft G e) (edgeRight G e)) hr hrs

theorem kappa_nonneg (r : ℝ) : 0 ≤ kappa G r :=
  retentionConstant_nonneg G (poweredImage G r)

theorem kappa_le_one (r : ℝ) : kappa G r ≤ 1 :=
  retentionConstant_le_one G (poweredImage G r)

/-- Every graph has an attained endpoint for its raw powered PSD image. -/
theorem kappa_mem (r : ℝ) :
    kappa G r ∈ retentionFactors G (poweredImage G r) :=
  retentionConstant_mem G (poweredImage G r)

theorem powered_retentionFactors_eq_Icc (r : ℝ) :
    retentionFactors G (poweredImage G r) = Set.Icc 0 (kappa G r) :=
  retentionFactors_eq_Icc G (poweredImage G r) (poweredImage_nonneg G r)

theorem mem_powered_retentionFactors_iff (r t : ℝ) :
    t ∈ retentionFactors G (poweredImage G r) ↔
      0 ≤ t ∧ t ≤ 1 ∧ ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
        PoissonAdmissible G (fun e => t * poweredEdge G R r e) := by
  constructor
  · intro ht
    exact ⟨ht.1, ht.2.1, fun R hR => ht.2.2 _ ⟨R, hR, rfl⟩⟩
  · rintro ⟨ht₀, ht₁, ht⟩
    refine ⟨ht₀, ht₁, ?_⟩
    rintro x ⟨R, hR, rfl⟩
    exact ht R hR

/-- The inequality `t ≤ κ` is equivalent to a law for every supported
matrix, with the original interval restriction on retention factors. -/
theorem le_kappa_iff (r t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ≤ kappa G r ↔ ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      PoissonAdmissible G (fun e => t * poweredEdge G R r e) := by
  constructor
  · intro ht
    have hm : t ∈ retentionFactors G (poweredImage G r) := by
      rw [powered_retentionFactors_eq_Icc]
      exact ⟨ht₀, ht⟩
    exact (mem_powered_retentionFactors_iff G r t).mp hm |>.2.2
  · intro ht
    exact le_retentionConstant_of_mem G (poweredImage G r)
      ((mem_powered_retentionFactors_iff G r t).mpr ⟨ht₀, ht₁, ht⟩)

theorem kappa_eq_one_iff (r : ℝ) :
    kappa G r = 1 ↔ ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      PoissonAdmissible G (poweredEdge G R r) := by
  rw [kappa, retentionConstant_eq_one_iff, mem_powered_retentionFactors_iff]
  simp only [zero_le_one, le_refl, true_and, one_mul]

theorem kappa_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    kappa G r ≤ kappa G s := by
  apply retentionConstant_mono_of_dominated G (poweredImage G r) (poweredImage G s)
  rintro x ⟨R, hR, rfl⟩
  exact ⟨poweredEdge G R r, ⟨R, hR, rfl⟩,
    poweredEdge_nonneg G R s, poweredEdge_antitone G R hR hr hrs⟩

theorem triangleFree_kappa_eq_one (hG : G.CliqueFree 3) {r : ℝ} (hr : 4 ≤ r) :
    kappa G r = 1 := by
  apply (kappa_eq_one_iff G r).mpr
  intro R hR
  exact triangleFree_full_retention G hG R hR r hr

theorem edgeless_kappa_eq_one (hG : G.edgeSet = ∅) (r : ℝ) : kappa G r = 1 := by
  apply (kappa_eq_one_iff G r).mpr
  intro R hR
  have he : poweredEdge G R r = fun _ => 0 := by
    funext e
    have hh := e.property
    simp [hG] at hh
  rw [he]
  exact poissonAdmissible_zero G

/-- Exponents are restricted to the range of the graph block theorem. -/
def fullRetentionExponents : Set ℝ := {r | 2 ≤ r ∧ kappa G r = 1}

theorem mem_fullRetentionExponents_iff (r : ℝ) :
    r ∈ fullRetentionExponents G ↔ 2 ≤ r ∧
      ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
        PoissonAdmissible G (poweredEdge G R r) := by
  change (2 ≤ r ∧ kappa G r = 1) ↔ _
  rw [kappa_eq_one_iff]

theorem fullRetentionExponents_mono {r s : ℝ}
    (hr : r ∈ fullRetentionExponents G) (hrs : r ≤ s) :
    s ∈ fullRetentionExponents G := by
  refine ⟨hr.1.trans hrs, le_antisymm (kappa_le_one G s) ?_⟩
  rw [← hr.2]
  exact kappa_mono G (by linarith [hr.1]) hrs

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Clamping exponents below two provides a globally continuous extension,
including matrix entries equal to zero. -/
theorem continuous_clamped_poweredEdge (R : Matrix V V ℝ) :
    Continuous (fun r : ℝ => poweredEdge G R (max r 2)) := by
  apply continuous_pi
  intro e
  by_cases hz : |R (edgeLeft G e) (edgeRight G e)| = 0
  · have he : (fun r : ℝ => poweredEdge G R (max r 2) e) = fun _ => 0 := by
      funext r
      dsimp [poweredEdge]
      rw [hz, Real.zero_rpow (by have h := le_max_right r (2 : ℝ); linarith)]
    rw [he]
    exact continuous_const
  · exact (Real.continuous_const_rpow hz).comp (continuous_id.max continuous_const)

/-- Full-retention exponents form a closed set in the actual matrix model. -/
theorem isClosed_fullRetentionExponents : IsClosed (fullRetentionExponents G) := by
  have htest : IsClosed {r : ℝ | ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      PoissonAdmissible G (poweredEdge G R (max r 2))} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro R
    apply isClosed_iInter
    intro _
    exact (isClosed_poissonAdmissible G).preimage (continuous_clamped_poweredEdge G R)
  have he : fullRetentionExponents G = Set.Ici 2 ∩
      {r : ℝ | ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
        PoissonAdmissible G (poweredEdge G R (max r 2))} := by
    ext r
    rw [mem_fullRetentionExponents_iff]
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, hp⟩
      exact ⟨hr, by simpa only [max_eq_left hr] using hp⟩
    · rintro ⟨hr, hp⟩
      exact ⟨hr, by simpa only [max_eq_left hr] using hp⟩
  rw [he]
  exact isClosed_Ici.inter htest

theorem fullRetentionExponents_bddBelow : BddBelow (fullRetentionExponents G) :=
  ⟨2, fun _ h => h.1⟩

/-- Any finite threshold is a genuine least full-retention exponent. -/
theorem isLeast_fullRetentionExponents
    (hne : (fullRetentionExponents G).Nonempty) :
    IsLeast (fullRetentionExponents G) (sInf (fullRetentionExponents G)) :=
  (isClosed_fullRetentionExponents G).isLeast_csInf hne
    (fullRetentionExponents_bddBelow G)

/-- Whenever the full-retention set is nonempty, it is exactly a closed
upper interval whose lower endpoint is its infimum. -/
theorem fullRetentionExponents_eq_Ici
    (hne : (fullRetentionExponents G).Nonempty) :
    fullRetentionExponents G = Set.Ici (sInf (fullRetentionExponents G)) := by
  have hl := isLeast_fullRetentionExponents G hne
  ext r
  exact ⟨fun hr => hl.2 hr, fun hr => fullRetentionExponents_mono G hl.1 hr⟩

theorem triangleFree_fullRetentionExponents_nonempty (hG : G.CliqueFree 3) :
    (fullRetentionExponents G).Nonempty :=
  ⟨4, by norm_num, triangleFree_kappa_eq_one G hG le_rfl⟩

/-- The attained finite threshold lies in [2,4] on triangle-free graphs. -/
theorem triangleFree_exists_least_fullRetention (hG : G.CliqueFree 3) :
    ∃ r₀ ∈ Set.Icc (2 : ℝ) 4, IsLeast (fullRetentionExponents G) r₀ := by
  have hl := isLeast_fullRetentionExponents G (triangleFree_fullRetentionExponents_nonempty G hG)
  refine ⟨_, ⟨hl.1.1, ?_⟩, hl⟩
  exact hl.2 ⟨by norm_num, triangleFree_kappa_eq_one G hG le_rfl⟩

end

end UnifiedPSD.GraphPoweredRetention
