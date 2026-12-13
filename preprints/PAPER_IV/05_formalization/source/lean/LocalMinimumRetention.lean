import LocalMinimumNonnegative
import LocalClockDegree
import GraphPoweredRetention

/-! # Instance retention and the uniform half factor from local minima -/

open scoped BigOperators

namespace UnifiedPSD.LocalMinimumRetention

open GraphPairCapacity GraphLocalClockState LocalClockRates LocalClockDegree
open LocalMinimumNonnegative ActivityCompression GraphPoweredRetention GraphPoissonAllocation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def maximumRaceRate (x : G.edgeSet → ℝ) : ℝ :=
  if h : (positiveSupport x).Nonempty then (positiveSupport x).sup' h (raceRate G x) else 0

def instanceRetention (x : G.edgeSet → ℝ) : ℝ :=
  if (positiveSupport x).Nonempty then min 1 (maximumRaceRate G x)⁻¹ else 1

omit [DecidableEq V] in
theorem positiveSupport_nonempty_iff (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (positiveSupport x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro ⟨e, he⟩ hzero
    have hpos : 0 < x e := (Finset.mem_filter.mp he).2
    simp [hzero] at hpos
  · intro hne
    by_contra h
    apply hne
    funext e
    have hn : ¬ 0 < x e := fun he => h ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    exact le_antisymm (le_of_not_gt hn) (hx e)

theorem raceRate_le_maximum (x : G.edgeSet → ℝ) (e : G.edgeSet) (he : 0 < x e) :
    raceRate G x e ≤ maximumRaceRate G x := by
  have hem : e ∈ positiveSupport x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hs : (positiveSupport x).Nonempty := ⟨e, hem⟩
  rw [maximumRaceRate, dite_eq_left hs]
  exact Finset.le_sup' _ hem

theorem maximumRaceRate_pos (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : (positiveSupport x).Nonempty) : 0 < maximumRaceRate G x := by
  obtain ⟨e, he⟩ := hs
  have hepos := (Finset.mem_filter.mp he).2
  exact (raceRate_pos_of_rate_pos G x hx e hepos).trans_le (raceRate_le_maximum G x e hepos)

theorem instanceRetention_nonneg (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    0 ≤ instanceRetention G x := by
  unfold instanceRetention
  split_ifs with h
  · exact le_min zero_le_one (inv_nonneg.mpr (maximumRaceRate_pos G x hx h).le)
  · exact zero_le_one

theorem instanceRetention_le_one (x : G.edgeSet → ℝ) : instanceRetention G x ≤ 1 := by
  unfold instanceRetention
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem instanceRetention_zero : instanceRetention G 0 = 1 := by
  simp [instanceRetention, positiveSupport]

theorem instanceRetention_formula (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) (hne : x ≠ 0) :
    instanceRetention G x = min 1 (maximumRaceRate G x)⁻¹ := by
  simp [instanceRetention, (positiveSupport_nonempty_iff G x hx).mpr hne]

theorem instanceRetention_mul_rate_le_one (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (e : G.edgeSet) (he : 0 < x e) : instanceRetention G x * raceRate G x e ≤ 1 := by
  have hs : (positiveSupport x).Nonempty := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  have hmax := maximumRaceRate_pos G x hx hs
  have hr := raceRate_pos_of_rate_pos G x hx e he
  have ht : instanceRetention G x ≤ (maximumRaceRate G x)⁻¹ := by
    rw [instanceRetention, ite_eq_left hs]
    exact min_le_right _ _
  calc
    _ ≤ (maximumRaceRate G x)⁻¹ * raceRate G x e := mul_le_mul_of_nonneg_right ht hr.le
    _ ≤ (maximumRaceRate G x)⁻¹ * maximumRaceRate G x :=
      mul_le_mul_of_nonneg_left (raceRate_le_maximum G x e he) (inv_nonneg.mpr hmax.le)
    _ = 1 := inv_mul_cancel₀ hmax.ne'

theorem instanceRetention_mul_le_marginal (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (e : G.edgeSet) : instanceRetention G x * x e ≤ raceMarginal G x e := by
  by_cases he : x e = 0
  · simp [raceMarginal, he]
  · have hpos : 0 < x e := lt_of_le_of_ne (hx e) (Ne.symm he)
    apply (le_div_iff₀ (raceRate_pos_of_rate_pos G x hx e hpos)).mpr
    have hh := mul_le_mul_of_nonneg_right (instanceRetention_mul_rate_le_one G x hx e hpos) (hx e)
    nlinarith

theorem poissonAdmissible_instanceRetention (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) :
    PoissonAdmissible G (fun e => instanceRetention G x * x e) :=
  poissonAdmissible_below_marginals G x _ hx
    (fun e => mul_nonneg (instanceRetention_nonneg G x hx) (hx e))
    (instanceRetention_mul_le_marginal G x hx)

theorem maximumRaceRate_le_two (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hb : ∀ v, weightedDegree G x v ≤ 1) : maximumRaceRate G x ≤ 2 := by
  unfold maximumRaceRate
  split_ifs with h
  · apply Finset.sup'_le h
    intro e _
    linarith [raceRate_le_two_sub G x hb e, hx e]
  · norm_num

theorem instanceRetention_ge_half (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hb : ∀ v, weightedDegree G x v ≤ 1) : 1 / 2 ≤ instanceRetention G x := by
  unfold instanceRetention
  split_ifs with h
  · apply le_min (by norm_num)
    have hh := one_div_le_one_div_of_le (maximumRaceRate_pos G x hx h)
      (maximumRaceRate_le_two G x hx hb)
    simpa only [one_div] using hh
  · norm_num

theorem poissonAdmissible_half_of_degree_budget (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hb : ∀ v, weightedDegree G x v ≤ 1) :
    PoissonAdmissible G (fun e => (1 / 2) * x e) :=
  GraphPoissonThinning.poissonAdmissible_downward G (poissonAdmissible_instanceRetention G x hx)
    (fun e => mul_nonneg (by norm_num) (hx e))
    (fun e => mul_le_mul_of_nonneg_right (instanceRetention_ge_half G x hx hb) (hx e))

theorem powered_weightedDegree_budget (hG : G.CliqueFree 3) (R : Matrix V V ℝ)
    (hR : GraphAllocation.SupportedCorrelation G R) (r : ℝ) (hr : 2 ≤ r) (v : V) :
    weightedDegree G (poweredEdge G R r) v ≤ 1 := by
  have hb := GraphReciprocal.supported_neighbor_proposal_budget G hG R hR (2 * r) (by linarith) v
  have he : 2 * r / 2 = r := by ring
  rw [he] at hb
  have hs := GraphReciprocal.sum_incident_edge_value G R hR r v
  have hd : weightedDegree G (poweredEdge G R r) v =
      ∑ e : G.edgeSet, ReciprocalProposals.edgeProposal (GraphReciprocal.edgeLeft G)
        (GraphReciprocal.edgeRight G) (poweredEdge G R r) v e := by
    apply Finset.sum_congr rfl
    intro e _
    simp only [ReciprocalProposals.edgeProposal, GraphReciprocal.edge_toFinset,
      Finset.mem_insert, Finset.mem_singleton]
  rw [hd]
  exact hs.trans_le hb

/-- Proposition 5.2: every finite triangle-free graph admits the uniform
one-half retention factor for every real exponent r at least two. -/
theorem half_le_kappa_triangleFree (hG : G.CliqueFree 3) (r : ℝ) (hr : 2 ≤ r) :
    1 / 2 ≤ kappa G r := by
  apply (le_kappa_iff G r (1 / 2) (by norm_num) (by norm_num)).mpr
  intro R hR
  exact poissonAdmissible_half_of_degree_budget G (poweredEdge G R r)
    (fun e => Real.rpow_nonneg (abs_nonneg _) _)
    (powered_weightedDegree_budget G hG R hR r hr)

end

end UnifiedPSD.LocalMinimumRetention
