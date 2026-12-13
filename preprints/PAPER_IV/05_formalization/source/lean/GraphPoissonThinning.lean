import GraphPairCapacity

/-!
# Independent thinning of finite Poisson laws and actual graph matchings

The conditional subset calculation is the finite-product argument used in
the author's published Poisson companion (`Poisson/Transport.lean`). It is
reproved here in the Paper IV namespace and connected to `FinitePoissonLaw`
and the canonical matching state space of a simple graph.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphPoissonThinning

open PoissonRankTwo GeneralPairCapacity GraphPairCapacity

noncomputable section

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

def retentionWeight (q : E → ℝ) (S T : Finset E) : ℝ :=
  (∏ e ∈ T, q e) * ∏ e ∈ S \ T, (1 - q e)

omit [Fintype E] in
theorem retentionWeight_nonneg (q : E → ℝ) (hq₀ : ∀ e, 0 ≤ q e)
    (hq₁ : ∀ e, q e ≤ 1) (S T : Finset E) : 0 ≤ retentionWeight q S T :=
  mul_nonneg (Finset.prod_nonneg fun e _ => hq₀ e)
    (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hq₁ e))

omit [Fintype E] in
theorem retention_transform (S : Finset E) (q a : E → ℝ) :
    (∑ T ∈ S.powerset, retentionWeight q S T * ∏ e ∈ T, (1 + a e)) =
    ∏ e ∈ S, (1 + q e * a e) := by
  calc
    _ = ∑ T ∈ S.powerset,
        (∏ e ∈ T, q e * (1 + a e)) * ∏ e ∈ S \ T, (1 - q e) := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_mul_distrib]
      unfold retentionWeight
      ring
    _ = ∏ e ∈ S, (q e * (1 + a e) + (1 - q e)) :=
      (Finset.prod_add (fun e => q e * (1 + a e)) (fun e => 1 - q e) S).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e _
      ring

omit [Fintype E] in
theorem retention_normalized (S : Finset E) (q : E → ℝ) :
    (∑ T ∈ S.powerset, retentionWeight q S T) = 1 := by
  simpa using retention_transform S q (fun _ => 0)

omit [Fintype E] in
theorem marker_product (S : Finset E) (e : E) (c : E → ℝ) :
    (∏ x ∈ S, (1 + c x * (if x = e then 1 else 0))) =
    1 + (if e ∈ S then c e else 0) := by
  calc
    _ = ∏ x ∈ S, (if x = e then (1 + c x) else 1) := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases h : x = e <;> simp [h]
    _ = _ := by
      rw [Finset.prod_ite_eq']
      by_cases h : e ∈ S <;> simp [h]

omit [Fintype E] in
theorem retention_marginal (S : Finset E) (q : E → ℝ) (e : E) :
    (∑ T ∈ S.powerset, retentionWeight q S T * (if e ∈ T then (1 : ℝ) else 0)) =
    if e ∈ S then q e else 0 := by
  have marker (T : Finset E) :
      (∏ x ∈ T, (1 + (if x = e then (1 : ℝ) else 0))) =
        1 + (if e ∈ T then (1 : ℝ) else 0) := by
    simpa using marker_product T e (fun _ => 1)
  have h := retention_transform S q (fun x => if x = e then 1 else 0)
  simp_rw [marker] at h
  rw [marker_product S e q] at h
  simp_rw [mul_add, mul_one] at h
  rw [Finset.sum_add_distrib, retention_normalized] at h
  linarith

theorem sum_over_subsets (S : Finset E) (f : Finset E → ℝ) :
    (∑ T : Finset E, if T ⊆ S then f T else 0) = ∑ T ∈ S.powerset, f T := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext T
    simp
  · intro _ _
    rfl

def thinnedState (states : Ω → Finset E) (ω : Ω × Finset E) : Finset E :=
  if ω.2 ⊆ states ω.1 then ω.2 else ∅

def thinnedWeight (states : Ω → Finset E) (w : Ω → ℝ) (q : E → ℝ)
    (ω : Ω × Finset E) : ℝ :=
  if ω.2 ⊆ states ω.1 then w ω.1 * retentionWeight q (states ω.1) ω.2 else 0

omit [Fintype E] [Fintype Ω] in
theorem thinnedState_subset (states : Ω → Finset E) (ω : Ω × Finset E) :
    thinnedState states ω ⊆ states ω.1 := by
  unfold thinnedState
  split
  · assumption
  · exact Finset.empty_subset _

theorem thinnedWeight_expectation (states : Ω → Finset E) (w : Ω → ℝ)
    (q : E → ℝ) (test : Finset E → ℝ) :
    (∑ ω, thinnedWeight states w q ω * test (thinnedState states ω)) =
      ∑ i, w i * ∑ T ∈ (states i).powerset, retentionWeight q (states i) T * test T := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ T : Finset E, if T ⊆ states i then
        w i * (retentionWeight q (states i) T * test T) else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : T ⊆ states i <;> simp [thinnedWeight, thinnedState, h, mul_assoc]
    _ = _ := by
      rw [sum_over_subsets, Finset.mul_sum]

def thinnedLaw (states : Ω → Finset E) (z q : E → ℝ)
    (law : FinitePoissonLaw states z) (hq₀ : ∀ e, 0 ≤ q e) (hq₁ : ∀ e, q e ≤ 1) :
    FinitePoissonLaw (thinnedState states) (fun e => z e * q e) where
  weight := thinnedWeight states law.weight q
  nonneg := by
    intro ω
    unfold thinnedWeight
    split
    · exact mul_nonneg (law.nonneg ω.1)
        (retentionWeight_nonneg q hq₀ hq₁ (states ω.1) ω.2)
    · exact le_refl 0
  normalized := by
    have h := thinnedWeight_expectation states law.weight q (fun _ => 1)
    simpa only [mul_one, retention_normalized, law.normalized] using h
  marginal := by
    intro e
    have h := thinnedWeight_expectation states law.weight q
      (fun T => if e ∈ T then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h]
    have hr : ∀ i, (∑ T ∈ (states i).powerset,
        if e ∈ T then retentionWeight q (states i) T else 0) =
        if e ∈ states i then q e else 0 := by
      intro i
      simpa only [mul_ite, mul_one, mul_zero] using retention_marginal (states i) q e
    simp_rw [hr]
    calc
      _ = (∑ i, if e ∈ states i then law.weight i else 0) * q e := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : e ∈ states i <;> simp [hi]
      _ = _ := by rw [law.marginal]
  poisson := by
    intro a ha
    rw [thinnedWeight_expectation states law.weight q
      (fun T => ∏ e ∈ T, (1 + a e))]
    simp_rw [retention_transform]
    simpa only [mul_assoc] using law.poisson (fun e => q e * a e)
      (fun e => mul_nonneg (hq₀ e) (ha e))

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Independent edge thinning is implemented as an actual law on all the
graph's matchings, including every zero-probability boundary. -/
def graphThinnedLaw (z q : G.edgeSet → ℝ)
    (law : FinitePoissonLaw (fun s : MatchingState G => s.val) z)
    (hq₀ : ∀ e, 0 ≤ q e) (hq₁ : ∀ e, q e ≤ 1) :
    FinitePoissonLaw (fun s : MatchingState G => s.val) (fun e => z e * q e) := by
  let states : MatchingState G → Finset G.edgeSet := fun s => s.val
  let f : MatchingState G × Finset G.edgeSet → MatchingState G := fun ω =>
    ⟨thinnedState states ω, ω.1.property.mono (thinnedState_subset states ω)⟩
  exact pushforwardLaw (thinnedState states) (fun s : MatchingState G => s.val)
    f (fun _ => rfl) _ (thinnedLaw states z q law hq₀ hq₁)

theorem poissonAdmissible_downward {z y : G.edgeSet → ℝ}
    (hz : PoissonAdmissible G z) (hy₀ : ∀ e, 0 ≤ y e) (hyz : ∀ e, y e ≤ z e) :
    PoissonAdmissible G y := by
  obtain ⟨law⟩ := hz
  let q : G.edgeSet → ℝ := fun e => y e / z e
  have hz₀ : ∀ e, 0 ≤ z e := fun e => (hy₀ e).trans (hyz e)
  have hq₀ : ∀ e, 0 ≤ q e := fun e => div_nonneg (hy₀ e) (hz₀ e)
  have hq₁ : ∀ e, q e ≤ 1 := by
    intro e
    by_cases he : z e = 0
    · simp [q, he]
    · exact (div_le_one₀ (lt_of_le_of_ne (hz₀ e) (Ne.symm he))).mpr (hyz e)
  have hprod : ∀ e, z e * q e = y e := by
    intro e
    by_cases he : z e = 0
    · have hy : y e = 0 := le_antisymm (by simpa [he] using hyz e) (hy₀ e)
      simp [he, hy]
    · dsimp [q]
      field_simp
  have hout := graphThinnedLaw G z q law hq₀ hq₁
  change Nonempty (FinitePoissonLaw (fun s : MatchingState G => s.val) y)
  simpa only [hprod] using (show Nonempty (FinitePoissonLaw
    (fun s : MatchingState G => s.val) (fun e => z e * q e)) from ⟨hout⟩)

end

end UnifiedPSD.GraphPoissonThinning
