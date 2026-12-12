module
public import Mathlib

/-! Finite product laws for independently retaining each element of a sampled set.
    The outer sample can follow any finite distribution. -/

@[expose] public section

namespace PoissonRoute
open scoped BigOperators

section Retention
variable {E Ω : Type*} [DecidableEq E]

/-- Probability of retaining exactly T, conditional on S, when T is a subset of S. -/
noncomputable def retentionWeight (q : E → ℝ) (S T : Finset E) : ℝ :=
  (∏ e ∈ T, q e) * ∏ e ∈ S \ T, (1 - q e)

theorem retentionWeight_nonneg (q : E → ℝ) (hq₀ : ∀ e, 0 ≤ q e)
    (hq₁ : ∀ e, q e ≤ 1) (S T : Finset E) : 0 ≤ retentionWeight q S T :=
  mul_nonneg (Finset.prod_nonneg fun e _ => hq₀ e)
    (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hq₁ e))

/-- The conditional generating product after thinning, as an explicit sum
    over all realizable retained subsets. -/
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

theorem retention_normalized (S : Finset E) (q : E → ℝ) :
    (∑ T ∈ S.powerset, retentionWeight q S T) = 1 := by
  simpa using retention_transform S q (fun _ => 0)

private theorem marker_product (S : Finset E) (e : E) (c : E → ℝ) :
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

/-- The conditional marginal on e is q(e) times the indicator e ∈ S. -/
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

/-- The explicit thinned mixture has the prescribed marginal q(e) times
    the marginal of its input law. -/
theorem thinned_marginal [Fintype Ω] (S : Ω → Finset E) (weight : Ω → ℝ)
    (q : E → ℝ) (e : E) :
    (∑ i, weight i * ∑ T ∈ (S i).powerset,
      retentionWeight q (S i) T * (if e ∈ T then (1 : ℝ) else 0)) =
    q e * ∑ i, weight i * (if e ∈ S i then (1 : ℝ) else 0) := by
  simp_rw [retention_marginal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e ∈ S i <;> simp [h, mul_comm]

/-- Independent thinning carries a vector Poisson comparison to the exact
    thinned means. The sums on the left specify the law without invoking
    any abstract sampling/existence hypothesis. -/
theorem thinned_poisson_bound [Fintype E] [Fintype Ω]
    (S : Ω → Finset E) (weight : Ω → ℝ) (p q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e)
    (bound : ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
       (∑ i, weight i * ∏ e ∈ S i, (1 + a e)) ≤ Real.exp (∑ e, p e * a e))
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    (∑ i, weight i * ∑ T ∈ (S i).powerset,
       retentionWeight q (S i) T * ∏ e ∈ T, (1 + a e)) ≤
    Real.exp (∑ e, (p e * q e) * a e) := by
  simp_rw [retention_transform]
  simpa only [mul_assoc] using
    bound (fun e => q e * a e) (fun e => mul_nonneg (hq e) (ha e))

/-- For any positive input marginals p, z≤p is attainable by probabilities z/p. -/
theorem retention_probability (p z : ℝ) (hp : 0 < p) (hz₀ : 0 ≤ z) (hz₁ : z ≤ p) :
    0 ≤ z / p ∧ z / p ≤ 1 ∧ p * (z / p) = z := by
  refine ⟨div_nonneg hz₀ hp.le, (div_le_one hp).2 hz₁, ?_⟩
  field_simp [ne_of_gt hp]

omit [DecidableEq E] in
/-- A law attaining every coordinate cap attains the largest possible total mass. -/
theorem attained_caps_maximize_mass [Fintype E] (b z : E → ℝ) (h : ∀ e, z e ≤ b e) :
    (∑ e, z e) ≤ ∑ e, b e := Finset.sum_le_sum fun e _ => h e

/-- The whole mixture is normalized if the base law is normalized. -/
theorem thinned_normalized [Fintype Ω] (S : Ω → Finset E) (weight : Ω → ℝ)
    (q : E → ℝ) (hw : ∑ i, weight i = 1) :
    (∑ i, weight i * ∑ T ∈ (S i).powerset, retentionWeight q (S i) T) = 1 := by
  simp_rw [retention_normalized, mul_one]
  exact hw

/-- For each retained set its cardinal is the sum of its inclusion indicators.
    Summation over the explicit mixture gives the expected total retained mass. -/
theorem thinned_expected_card [Fintype E] [Fintype Ω]
    (S : Ω → Finset E) (weight : Ω → ℝ) (q : E → ℝ) :
    (∑ i, weight i * ∑ T ∈ (S i).powerset,
       retentionWeight q (S i) T * (T.card : ℝ)) =
    ∑ e, q e * ∑ i, weight i * (if e ∈ S i then (1 : ℝ) else 0) := by
  classical
  have key (T : Finset E) :
      (T.card : ℝ) = ∑ e, (if e ∈ T then (1 : ℝ) else 0) := by
    simp
  have localSum (i : Ω) :
      (∑ T ∈ (S i).powerset, retentionWeight q (S i) T * (T.card : ℝ)) =
      ∑ e, ∑ T ∈ (S i).powerset,
        retentionWeight q (S i) T * (if e ∈ T then (1 : ℝ) else 0) := by
    simp_rw [key, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [localSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simpa only [Finset.mul_sum] using thinned_marginal S weight q e

end Retention

section Relabel
variable {G X : Type*} [Group G] [MulAction G X]

/-- Translation identifies the fiber over a relabeling with the point stabilizer. -/
def relabelFiberEquivStabilizer (seed : X) (g : G) :
    {k : G // k • seed = g • seed} ≃ MulAction.stabilizer G seed where
  toFun k := ⟨g⁻¹ * (k : G), by
    change (g⁻¹ * (k : G)) • seed = seed
    simp [mul_smul, k.property]⟩
  invFun k := ⟨g * (k : G), by
    rw [mul_smul, show (k : G) • seed = seed from k.property]⟩
  left_inv k := by
    apply Subtype.ext
    simp
  right_inv k := by
    apply Subtype.ext
    simp

/-- The exact uniform probability of any specified outcome in the orbit of
    the seed. No hypothesis about the fiber sizes is used. -/
theorem uniform_relabel_probability [Finite G] (seed : X) (y : X)
    (hy : y ∈ MulAction.orbit G seed) :
    (Nat.card {k : G // k • seed = y} : ℝ) / (Nat.card G : ℝ) =
      1 / (Nat.card (MulAction.orbit G seed) : ℝ) := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
  have hf := Nat.card_congr (relabelFiberEquivStabilizer seed g)
  have hc :
      Nat.card (MulAction.orbit G seed) * Nat.card {k : G // k • seed = g • seed} =
        Nat.card G := by
    rw [hf]
    simpa only [Nat.card_prod] using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G seed)
  have hprod :
      (Nat.card (MulAction.orbit G seed) : ℝ) *
        (Nat.card {k : G // k • seed = g • seed} : ℝ) = (Nat.card G : ℝ) := by
    exact_mod_cast hc
  have hg : (0 : ℝ) < (Nat.card G : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := G))
  have ho : (Nat.card (MulAction.orbit G seed) : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    linarith
  apply (div_eq_div_iff (ne_of_gt hg) ho).2
  linarith [mul_comm (Nat.card (MulAction.orbit G seed) : ℝ)
    (Nat.card {k : G // k • seed = g • seed} : ℝ)]

end Relabel

section NearPerfect
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A product of R disjoint transpositions on 2R+1 points represents a
    near-perfect matching, fixing its unique unmatched vertex. -/
theorem nearPerfect_relabel_orbit (R : ℕ) (σ τ : Equiv.Perm V)
    (hσ : σ.cycleType = Multiset.replicate R 2) :
    τ ∈ MulAction.orbit (ConjAct (Equiv.Perm V)) σ ↔
      τ.cycleType = Multiset.replicate R 2 := by
  rw [ConjAct.mem_orbit_conjAct, Equiv.Perm.isConj_iff_cycleType_eq, hσ]

/-- Centralizer of a near-perfect matching (permutation representation). -/
theorem nearPerfect_centralizer_card (R : ℕ) (hV : Fintype.card V = 2 * R + 1)
    (σ : Equiv.Perm V) (hσ : σ.cycleType = Multiset.replicate R 2) :
    Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm V))) =
      2^R * R.factorial := by
  have hsum : (Multiset.replicate R (2 : ℕ)).sum = R * 2 := by
    simp [Multiset.sum_replicate]
  have hrem : Fintype.card V - (Multiset.replicate R (2 : ℕ)).sum = 1 := by
    rw [hV, hsum]
    omega
  rw [Equiv.Perm.nat_card_centralizer, hσ, hrem]
  by_cases hz : R = 0
  · simp [hz]
  · simp [hz]

/-- Every concrete matching of the same cycle type has exactly 2^R R! labelings. -/
theorem nearPerfect_relabel_fiber_card (R : ℕ) (hV : Fintype.card V = 2 * R + 1)
    (σ τ : Equiv.Perm V) (hσ : σ.cycleType = Multiset.replicate R 2)
    (hτ : τ.cycleType = Multiset.replicate R 2) :
    Nat.card {k : ConjAct (Equiv.Perm V) // k • σ = τ} = 2^R * R.factorial := by
  have hm := (nearPerfect_relabel_orbit R σ τ hσ).2 hτ
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hm
  calc
    _ = Nat.card (MulAction.stabilizer (ConjAct (Equiv.Perm V)) σ) :=
      Nat.card_congr (relabelFiberEquivStabilizer σ g)
    _ = Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm V))) :=
      (Subgroup.nat_card_centralizer_nat_card_stabilizer σ).symm
    _ = _ := nearPerfect_centralizer_card R hV σ hσ

end NearPerfect

section CyclicRound
variable {V : Type*} [AddCommGroup V]

/-- Complete the exposed vertex of the round-robin matching by a fixed point. -/
def cyclicRoundPerm (i : V) : Equiv.Perm V where
  toFun x := i + i - x
  invFun x := i + i - x
  left_inv x := sub_sub_cancel (i + i) x
  right_inv x := sub_sub_cancel (i + i) x

/-- Away from i this is the equation of the cyclic factor in DummyLaw.lean. -/
theorem cyclicRound_edge_iff (i a b : V) :
    cyclicRoundPerm i a = b ↔ 2 • i = a + b := by
  change i + i - a = b ↔ 2 • i = a + b
  rw [sub_eq_iff_eq_add, two_nsmul, add_comm a b]

theorem cyclicRoundPerm_fix_iff (h2 : Function.Injective (fun x : V => 2 • x))
    (i x : V) : cyclicRoundPerm i x = x ↔ x = i := by
  change i + i - x = x ↔ x = i
  constructor
  · intro h
    apply h2
    simpa only [two_nsmul] using (sub_eq_iff_eq_add.mp h).symm
  · rintro rfl
    abel

theorem cyclicRoundPerm_square (i : V) : (cyclicRoundPerm i)^2 = 1 := by
  ext x
  change i + i - (i + i - x) = x
  exact sub_sub_cancel (i + i) x

theorem cyclicRoundPerm_cycleType [Fintype V] [DecidableEq V] (R : ℕ)
    (hV : Fintype.card V = 2 * R + 1)
    (h2 : Function.Injective (fun x : V => 2 • x)) (i : V) :
    (cyclicRoundPerm i).cycleType = Multiset.replicate R 2 := by
  let σ := cyclicRoundPerm i
  have hs : σ.support = Finset.univ.erase i := by
    ext x
    simp [σ, Equiv.Perm.mem_support, cyclicRoundPerm_fix_iff h2]
  have hcard : σ.support.card = 2 * R := by
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hV]
    omega
  have ht := Equiv.Perm.cycleType_of_pow_prime_eq_one (cyclicRoundPerm_square i)
  change σ.cycleType = Multiset.replicate σ.cycleType.card 2 at ht
  have hsum := congrArg Multiset.sum ht
  rw [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsum
  have hsum' := σ.sum_cycleType
  have heq : σ.cycleType.card = R := by omega
  exact ht.trans (by rw [heq])

theorem cyclicRoundPerm_fiber_card [Fintype V] [DecidableEq V] (R : ℕ)
    (hV : Fintype.card V = 2 * R + 1)
    (h2 : Function.Injective (fun x : V => 2 • x)) (i : V)
    (τ : Equiv.Perm V) (hτ : τ.cycleType = Multiset.replicate R 2) :
    Nat.card {k : ConjAct (Equiv.Perm V) // k • cyclicRoundPerm i = τ} =
      2^R * R.factorial :=
  nearPerfect_relabel_fiber_card R hV (cyclicRoundPerm i) τ
    (cyclicRoundPerm_cycleType R hV h2 i) hτ

end CyclicRound

/-- The concrete odd cyclic group needs no assumption about doubling. -/
theorem zmod_round_fiber_card (R : ℕ) (i : ZMod (2*R+1))
    (τ : Equiv.Perm (ZMod (2*R+1))) (hτ : τ.cycleType = Multiset.replicate R 2) :
    Nat.card {k : ConjAct (Equiv.Perm (ZMod (2*R+1))) //
      k • cyclicRoundPerm i = τ} = 2^R * R.factorial := by
  have hodd : Odd (2*R+1) := ⟨R, by omega⟩
  have hcop := Nat.coprime_two_left.mpr hodd
  have hu : IsUnit (2 : ZMod (2*R+1)) := (ZMod.isUnit_iff_coprime 2 (2*R+1)).mpr hcop
  have hmul : Function.Bijective (fun a : ZMod (2*R+1) => (2 : ZMod (2*R+1))*a) :=
    IsUnit.isUnit_iff_mulLeft_bijective.mp hu
  apply cyclicRoundPerm_fiber_card R (ZMod.card _) _ i τ hτ
  simpa only [two_nsmul,two_mul] using hmul.1

end PoissonRoute
