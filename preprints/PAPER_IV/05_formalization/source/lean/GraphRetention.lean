import GraphPoissonTopology
import GraphPoissonThinning

/-!
# Attained retention factors for actual finite graph matching laws

Retention is defined from Poisson admissibility on all actual graph
matchings. Compactness supplies the endpoint; independent thinning supplies
the entire initial interval. Neither endpoint membership nor an interval
description is assumed in the definition.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphRetention

open PoissonRankTwo GraphPairCapacity GraphPoissonTopology GraphPoissonThinning

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def emptyMatching : MatchingState G :=
  ⟨∅, by intro e he; simp at he⟩

/-- The empty matching gives a concrete normalized zero-marginal law. -/
def zeroLaw : FinitePoissonLaw (fun s : MatchingState G => s.val)
    (fun _ => 0) where
  weight := fun s => if s = emptyMatching G then 1 else 0
  nonneg := by intro s; split <;> norm_num
  normalized := by simp
  marginal := by
    intro e
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s = emptyMatching G
    · subst s
      simp [emptyMatching]
    · simp [hs]
  poisson := by
    intro a ha
    have hs : (∑ s : MatchingState G,
        (if s = emptyMatching G then (1 : ℝ) else 0) *
          ∏ e ∈ s.val, (1 + a e)) = 1 := by
      rw [Finset.sum_eq_single (emptyMatching G)]
      · rw [ite_eq_left rfl]
        change (1 : ℝ) * (∏ e ∈ (∅ : Finset G.edgeSet), (1 + a e)) = 1
        simp
      · intro s hs hne
        simp [hne]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    simpa only [zero_mul, Finset.sum_const_zero, Real.exp_zero] using hs.le

theorem poissonAdmissible_zero : PoissonAdmissible G (fun _ => 0) :=
  ⟨zeroLaw G⟩

def retentionFactors (Q : Set (G.edgeSet → ℝ)) : Set ℝ :=
  {t | 0 ≤ t ∧ t ≤ 1 ∧ ∀ x ∈ Q, PoissonAdmissible G (fun e => t * x e)}

def retentionConstant (Q : Set (G.edgeSet → ℝ)) : ℝ :=
  sSup (retentionFactors G Q)

theorem zero_mem_retentionFactors (Q : Set (G.edgeSet → ℝ)) :
    0 ∈ retentionFactors G Q := by
  refine ⟨le_rfl, by norm_num, ?_⟩
  intro x hx
  simpa only [zero_mul] using poissonAdmissible_zero G

theorem retentionFactors_nonempty (Q : Set (G.edgeSet → ℝ)) :
    (retentionFactors G Q).Nonempty := ⟨0, zero_mem_retentionFactors G Q⟩

theorem retentionFactors_subset_Icc (Q : Set (G.edgeSet → ℝ)) :
    retentionFactors G Q ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1, h.2.1⟩

theorem retentionFactors_bddAbove (Q : Set (G.edgeSet → ℝ)) :
    BddAbove (retentionFactors G Q) := ⟨1, fun _ h => h.2.1⟩

/-- Closedness follows from the actual compact graph-law marginal set. -/
theorem isClosed_retentionFactors (Q : Set (G.edgeSet → ℝ)) :
    IsClosed (retentionFactors G Q) := by
  have htest : IsClosed {t : ℝ | ∀ x ∈ Q,
      PoissonAdmissible G (fun e => t * x e)} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro _
    apply (isClosed_poissonAdmissible G).preimage
    apply continuous_pi
    intro e
    exact continuous_id.mul continuous_const
  exact isClosed_Ici.inter (isClosed_Iic.inter htest)

theorem isCompact_retentionFactors (Q : Set (G.edgeSet → ℝ)) :
    IsCompact (retentionFactors G Q) :=
  isCompact_Icc.of_isClosed_subset (isClosed_retentionFactors G Q)
    (retentionFactors_subset_Icc G Q)

/-- The supremum is attained for every image family, before using thinning. -/
theorem retentionConstant_mem (Q : Set (G.edgeSet → ℝ)) :
    retentionConstant G Q ∈ retentionFactors G Q :=
  (isCompact_retentionFactors G Q).sSup_mem (retentionFactors_nonempty G Q)

theorem retentionConstant_nonneg (Q : Set (G.edgeSet → ℝ)) :
    0 ≤ retentionConstant G Q := (retentionConstant_mem G Q).1

theorem retentionConstant_le_one (Q : Set (G.edgeSet → ℝ)) :
    retentionConstant G Q ≤ 1 := (retentionConstant_mem G Q).2.1

theorem le_retentionConstant_of_mem (Q : Set (G.edgeSet → ℝ)) {t : ℝ}
    (ht : t ∈ retentionFactors G Q) : t ≤ retentionConstant G Q :=
  le_csSup (retentionFactors_bddAbove G Q) ht

theorem retentionFactors_downward (Q : Set (G.edgeSet → ℝ))
    (hQ : ∀ x ∈ Q, ∀ e, 0 ≤ x e) {s t : ℝ}
    (ht : t ∈ retentionFactors G Q) (hs : 0 ≤ s) (hst : s ≤ t) :
    s ∈ retentionFactors G Q := by
  refine ⟨hs, hst.trans ht.2.1, ?_⟩
  intro x hx
  exact poissonAdmissible_downward G (ht.2.2 x hx)
    (fun e => mul_nonneg hs (hQ x hx e))
    (fun e => mul_le_mul_of_nonneg_right hst (hQ x hx e))

/-- The exact interval of admissible factors, with its endpoint included. -/
theorem retentionFactors_eq_Icc (Q : Set (G.edgeSet → ℝ))
    (hQ : ∀ x ∈ Q, ∀ e, 0 ≤ x e) :
    retentionFactors G Q = Set.Icc 0 (retentionConstant G Q) := by
  ext t
  constructor
  · intro ht
    exact ⟨ht.1, le_retentionConstant_of_mem G Q ht⟩
  · intro ht
    exact retentionFactors_downward G Q hQ (retentionConstant_mem G Q) ht.1 ht.2

theorem mem_retentionFactors_iff (Q : Set (G.edgeSet → ℝ))
    (hQ : ∀ x ∈ Q, ∀ e, 0 ≤ x e) {t : ℝ} :
    t ∈ retentionFactors G Q ↔ 0 ≤ t ∧ t ≤ retentionConstant G Q := by
  rw [retentionFactors_eq_Icc G Q hQ]
  rfl

theorem retentionConstant_eq_one_iff (Q : Set (G.edgeSet → ℝ)) :
    retentionConstant G Q = 1 ↔ 1 ∈ retentionFactors G Q := by
  constructor
  · intro h
    simpa only [h] using retentionConstant_mem G Q
  · intro h
    exact le_antisymm (retentionConstant_le_one G Q)
      (le_retentionConstant_of_mem G Q h)

/-- A smaller nonnegative target family inherits every retention factor. -/
theorem retentionFactors_mono_of_dominated (Q Q' : Set (G.edgeSet → ℝ))
    (hdom : ∀ x ∈ Q', ∃ y ∈ Q, (∀ e, 0 ≤ x e) ∧ ∀ e, x e ≤ y e) :
    retentionFactors G Q ⊆ retentionFactors G Q' := by
  intro t ht
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro x hx
  obtain ⟨y, hy, hx₀, hxy⟩ := hdom x hx
  exact poissonAdmissible_downward G (ht.2.2 y hy)
    (fun e => mul_nonneg ht.1 (hx₀ e))
    (fun e => mul_le_mul_of_nonneg_left (hxy e) ht.1)

theorem retentionConstant_mono_of_dominated (Q Q' : Set (G.edgeSet → ℝ))
    (hdom : ∀ x ∈ Q', ∃ y ∈ Q, (∀ e, 0 ≤ x e) ∧ ∀ e, x e ≤ y e) :
    retentionConstant G Q ≤ retentionConstant G Q' :=
  le_retentionConstant_of_mem G Q'
    (retentionFactors_mono_of_dominated G Q Q' hdom (retentionConstant_mem G Q))

end

end UnifiedPSD.GraphRetention
