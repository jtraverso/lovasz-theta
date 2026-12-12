import GraphBlockLocality
import Mathlib.Topology.Order.Compact

/-!
# Rational support values on the actual sparse PSD image

The support value is the supremum of the signed quadratic edge objective
over all supported correlation matrices. Compactness proves that it is an
attained maximum; universal rationality quantifies over every rational edge
weight, without assuming a supplied oracle or chosen PSD decomposition.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphRationality

open GraphAllocation GraphPoissonAllocation GraphReciprocal

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def correlationSet : Set (Matrix V V ℝ) := {R | SupportedCorrelation G R}

def objective (w : G.edgeSet → ℝ) (R : Matrix V V ℝ) : ℝ :=
  ∑ e, w e * (R (GraphPoissonAllocation.edgeLeft G e)
    (GraphPoissonAllocation.edgeRight G e)) ^ 2

def phi (w : G.edgeSet → ℝ) : ℝ := sSup (objective G w '' correlationSet G)

def UniversallyRational : Prop :=
  ∀ w : G.edgeSet → ℚ, ∃ q : ℚ, phi G (fun e => (w e : ℝ)) = (q : ℝ)

omit [Fintype V] [DecidableRel G.Adj] in
theorem identity_supported : SupportedCorrelation G (1 : Matrix V V ℝ) := by
  refine ⟨Matrix.PosSemidef.one, ?_, ?_⟩
  · intro v
    simp
  · intro u v huv _
    simp [huv]

omit [Fintype V] [DecidableRel G.Adj] in
theorem correlationSet_nonempty : (correlationSet G).Nonempty :=
  ⟨1, identity_supported G⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem isClosed_correlationSet : IsClosed (correlationSet G) := by
  have hd : IsClosed {R : Matrix V V ℝ | ∀ v, R v v = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun v => isClosed_eq (by fun_prop) continuous_const)
  have hz : IsClosed {R : Matrix V V ℝ |
      ∀ u v, u ≠ v → ¬ G.Adj u v → R u v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun u => isClosed_iInter (fun v =>
      isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
        isClosed_eq (by fun_prop) continuous_const))))
  exact Matrix.posSemidef_is_closed.inter (hd.inter hz)

omit [DecidableRel G.Adj] in
theorem isCompact_correlationSet : IsCompact (correlationSet G) := by
  have hb : IsCompact {R : Matrix V V ℝ | ∀ u v, R u v ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  apply hb.of_isClosed_subset (isClosed_correlationSet G)
  intro R hR u v
  exact abs_le.mp (supported_entry_abs_le_one G R hR u v)

omit [DecidableEq V] in
theorem continuous_objective (w : G.edgeSet → ℝ) : Continuous (objective G w) := by
  unfold objective
  fun_prop

theorem exists_maximizer (w : G.edgeSet → ℝ) :
    ∃ R : Matrix V V ℝ, SupportedCorrelation G R ∧
      ∀ T : Matrix V V ℝ, SupportedCorrelation G T → objective G w T ≤ objective G w R := by
  exact (isCompact_correlationSet G).exists_isMaxOn (correlationSet_nonempty G)
    (continuous_objective G w).continuousOn

omit [DecidableEq V] in
theorem phi_eq_of_maximizer (w : G.edgeSet → ℝ) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R)
    (hmax : ∀ T : Matrix V V ℝ, SupportedCorrelation G T →
      objective G w T ≤ objective G w R) : phi G w = objective G w R := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨R, hR, rfl⟩, ?_⟩
  rintro x ⟨T, hT, rfl⟩
  exact hmax T hT

theorem phi_attained (w : G.edgeSet → ℝ) :
    ∃ R : Matrix V V ℝ, SupportedCorrelation G R ∧ objective G w R = phi G w := by
  obtain ⟨R, hR, hm⟩ := exists_maximizer G w
  exact ⟨R, hR, (phi_eq_of_maximizer G w R hR hm).symm⟩

theorem objective_le_phi (w : G.edgeSet → ℝ) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) : objective G w R ≤ phi G w := by
  obtain ⟨T, hT, hm⟩ := exists_maximizer G w
  rw [phi_eq_of_maximizer G w T hT hm]
  exact hm R hR

theorem universallyRational_iff_attained : UniversallyRational G ↔
    ∀ w : G.edgeSet → ℚ, ∃ q : ℚ, ∃ R : Matrix V V ℝ,
      SupportedCorrelation G R ∧ objective G (fun e => (w e : ℝ)) R = (q : ℝ) ∧
      ∀ T : Matrix V V ℝ, SupportedCorrelation G T →
        objective G (fun e => (w e : ℝ)) T ≤ (q : ℝ) := by
  constructor
  · intro h w
    obtain ⟨q, hq⟩ := h w
    obtain ⟨R, hR, hm⟩ := phi_attained G (fun e => (w e : ℝ))
    exact ⟨q, R, hR, hm.trans hq, fun T hT => hq ▸ objective_le_phi G _ T hT⟩
  · intro h w
    obtain ⟨q, R, hR, he, hm⟩ := h w
    refine ⟨q, ?_⟩
    rw [phi_eq_of_maximizer G _ R hR (by simpa only [he] using hm), he]

end

end UnifiedPSD.GraphRationality
