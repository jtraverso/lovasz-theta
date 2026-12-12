import PairCapacityCuts
import BinaryPairCuts

/-!
# The exact positive-part dual of the pair-packing LP

Symmetrization of the doubled capacitated network gives strong duality.
No linear-programming duality theorem is assumed.  A minimizing cut supplies
a dual vector with coordinates zero, one half, or one, and weak duality
proves that both constructed endpoints are optimal.
-/

open scoped BigOperators

namespace UnifiedPSD.PairPackingDual

open GeneralPairCapacity BipartiteCapacity

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

structure Packing (z : E → ℝ) (c : E → E → ℝ) where
  q : E → E → ℝ
  symmetric : ∀ i j, q i j = q j i
  nonneg : ∀ i j, 0 ≤ q i j
  cap : ∀ i j, q i j ≤ c i j
  row : ∀ i, (∑ j, q i j) ≤ z i

def mass {z : E → ℝ} {c : E → E → ℝ} (P : Packing z c) : ℝ :=
  (∑ i, ∑ j, P.q i j) / 2

def dualValue (z : E → ℝ) (c : E → E → ℝ) (u : E → ℝ) : ℝ :=
  (∑ i, z i * u i) + (∑ i, ∑ j, c i j * max 0 (1 - u i - u j)) / 2

def cube : Set (E → ℝ) := {u | ∀ i, 0 ≤ u i ∧ u i ≤ 1}

omit [DecidableEq E] in
theorem weak_duality (z : E → ℝ) (c : E → E → ℝ) (P : Packing z c)
    (u : E → ℝ) (hu : ∀ i, 0 ≤ u i) : mass P ≤ dualValue z c u := by
  have hedge (i j : E) : P.q i j ≤
      P.q i j * u i + P.q i j * u j + c i j * max 0 (1 - u i - u j) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (1 - u i - u j)) (P.nonneg i j)
    have h₂ := mul_le_mul_of_nonneg_right (P.cap i j) (le_max_left 0 (1 - u i - u j))
    nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hedge i j))
  simp only [Finset.sum_add_distrib, ordered_sum_left, ordered_sum_right P.q P.symmetric] at hs
  have hr : (∑ i, rowMass P.q i * u i) ≤ ∑ i, z i * u i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (P.row i) (hu i))
  unfold mass dualValue
  linarith

def cutCost (z : E → ℝ) (c : E → E → ℝ) (A B : Finset E) : ℝ :=
  (∑ i ∈ Aᶜ, z i) + (∑ j ∈ B, z j) + ∑ i ∈ A, ∑ j ∈ Bᶜ, c i j

def cutDual (A B : Finset E) (i : E) : ℝ :=
  ((if i ∈ A then 0 else 1) + (if i ∈ B then 1 else 0)) / 2

omit [Fintype E] in
theorem cutDual_mem_cube (A B : Finset E) : cutDual A B ∈ cube := by
  intro i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> norm_num [cutDual, ha, hb]

omit [Fintype E] in
theorem cutDual_half_integral (A B : Finset E) (i : E) :
    cutDual A B i = 0 ∨ cutDual A B i = 1 / 2 ∨ cutDual A B i = 1 := by
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> norm_num [cutDual, ha, hb]

omit [Fintype E] in
private theorem cutDual_pair (A B : Finset E) (i j : E) :
    2 * max 0 (1 - cutDual A B i - cutDual A B j) ≤
      (if i ∈ A ∧ j ∉ B then 1 else 0) + (if j ∈ A ∧ i ∉ B then 1 else 0) := by
  by_cases hai : i ∈ A <;> by_cases hbi : i ∈ B <;>
    by_cases haj : j ∈ A <;> by_cases hbj : j ∈ B <;>
      norm_num [cutDual, hai, hbi, haj, hbj]

theorem cutDual_bound (z : E → ℝ) (c : E → E → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (A B : Finset E) :
    dualValue z c (cutDual A B) ≤ cutCost z c A B / 2 := by
  have hcompl (S : Finset E) : Sᶜ = Finset.univ.filter (fun i => i ∉ S) := by
    ext i
    simp
  have hlin : (∑ i, z i * cutDual A B i) =
      ((∑ i ∈ Aᶜ, z i) + (∑ i ∈ B, z i)) / 2 := by
    simp only [cutDual, mul_div, mul_add, mul_ite, mul_zero, mul_one]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    congr 1
    simp [hcompl A, Finset.sum_filter]
  have hquad := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (cutDual_pair A B i j) (hc i j)))
  have hfirst : (∑ i, ∑ j, c i j * (if i ∈ A ∧ j ∉ B then 1 else 0)) =
      ∑ i ∈ A, ∑ j ∈ Bᶜ, c i j := by
    simp [mul_ite, ite_and, hcompl B, Finset.sum_filter]
  have hsecond : (∑ i, ∑ j, c i j * (if j ∈ A ∧ i ∉ B then 1 else 0)) =
      ∑ i ∈ A, ∑ j ∈ Bᶜ, c i j := by
    rw [Finset.sum_comm]
    simp_rw [hs]
    exact hfirst
  have hmul : (∑ i, ∑ j, c i j * (2 * max 0 (1 - cutDual A B i - cutDual A B j))) =
      2 * ∑ i, ∑ j, c i j * max 0 (1 - cutDual A B i - cutDual A B j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [mul_add, Finset.sum_add_distrib, hfirst, hsecond, hmul] at hquad
  unfold dualValue cutCost
  rw [hlin]
  linarith

/-- Symmetric capacities turn any doubled feasible matrix into a genuine
pair packing without changing its total mass. -/
def symmetrize (z : E → ℝ) (c : E → E → ℝ)
    (hs : ∀ i j, c i j = c j i) (q : E → E → ℝ)
    (hq0 : ∀ i j, 0 ≤ q i j) (hqc : ∀ i j, q i j ≤ c i j)
    (hrow : ∀ i, (∑ j, q i j) ≤ z i) (hcol : ∀ j, (∑ i, q i j) ≤ z j) : Packing z c where
  q i j := (q i j + q j i) / 2
  symmetric := by intro i j; ring
  nonneg := by
    intro i j
    exact div_nonneg (add_nonneg (hq0 i j) (hq0 j i)) (by norm_num)
  cap := by intro i j; have h1 := hqc i j; have h2 := hqc j i; rw [← hs i j] at h2; linarith
  row := by
    intro i
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith [hrow i, hcol i]

omit [DecidableEq E] in
theorem symmetrize_mass (z : E → ℝ) (c : E → E → ℝ)
    (hs : ∀ i j, c i j = c j i) (q : E → E → ℝ)
    (hq0 : ∀ i j, 0 ≤ q i j) (hqc : ∀ i j, q i j ≤ c i j)
    (hrow : ∀ i, (∑ j, q i j) ≤ z i) (hcol : ∀ j, (∑ i, q i j) ≤ z j) :
    mass (symmetrize z c hs q hq0 hqc hrow hcol) = (∑ i, ∑ j, q i j) / 2 := by
  unfold mass symmetrize
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => q j i)]
  ring

/-- A minimizing doubled-network cut supplies both attained optima, with
a half-integral dual vector. -/
theorem exists_optimal_primal_dual (z : E → ℝ) (c : E → E → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hc : ∀ i j, 0 ≤ c i j)
    (hs : ∀ i j, c i j = c j i) :
    ∃ P : Packing z c, ∃ u ∈ cube,
      (∀ i, u i = 0 ∨ u i = 1 / 2 ∨ u i = 1) ∧
      mass P = dualValue z c u ∧
      (∀ Q : Packing z c, mass Q ≤ mass P) ∧
      ∀ v ∈ cube, dualValue z c u ≤ dualValue z c v := by
  obtain ⟨AB, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Finset E × Finset E))
    (fun AB => cutCost z c AB.1 AB.2) Finset.univ_nonempty
  let A := AB.1
  let B := AB.2
  obtain ⟨q, hq0, hqc, hrow, hcol, hmass⟩ := exists_matrix_of_cuts z z c hz hz hc
    (cutCost z c A B) (fun C D => hmin (C, D) (Finset.mem_univ _))
  let P := symmetrize z c hs q hq0 hqc hrow hcol
  have hmass' : cutCost z c A B / 2 ≤ mass P := by
    dsimp [P]
    rw [symmetrize_mass]
    linarith
  have hu := cutDual_mem_cube A B
  have hdu := cutDual_bound z c hc hs A B
  have hweak := weak_duality z c P (cutDual A B) (fun i => (hu i).1)
  have he : mass P = dualValue z c (cutDual A B) :=
    le_antisymm hweak (hdu.trans hmass')
  refine ⟨P, cutDual A B, hu, cutDual_half_integral A B, he, ?_, ?_⟩
  · intro Q
    rw [he]
    exact weak_duality z c Q _ (fun i => (hu i).1)
  · intro v hv
    rw [← he]
    exact weak_duality z c P v (fun i => (hv i).1)

def primalMaximum (z : E → ℝ) (c : E → E → ℝ) : ℝ :=
  sSup (Set.range (fun P : Packing z c => mass P))

def dualMinimum (z : E → ℝ) (c : E → E → ℝ) : ℝ :=
  sInf (dualValue z c '' cube)

/-- Strong LP duality in the exact positive-part form of (D.1), with both
extrema attained. -/
theorem strong_duality (z : E → ℝ) (c : E → E → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hc : ∀ i j, 0 ≤ c i j)
    (hs : ∀ i j, c i j = c j i) :
    primalMaximum z c = dualMinimum z c ∧
      (∃ P : Packing z c, primalMaximum z c = mass P) ∧
      ∃ u ∈ cube, dualMinimum z c = dualValue z c u := by
  obtain ⟨P, u, hu, _, he, hP, hU⟩ := exists_optimal_primal_dual z c hz hc hs
  have hp : primalMaximum z c = mass P := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨P, rfl⟩, ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact hP Q
  have hd : dualMinimum z c = dualValue z c u := by
    apply IsLeast.csInf_eq
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hU v hv
  exact ⟨hp.trans (he.trans hd.symm), ⟨P, hp⟩, ⟨u, hu, hd⟩⟩

variable (C : E → E → Prop) [DecidableRel C]

/-- The pair-capacity LP of Appendix D, before the normalization lower bound
is imposed, has exactly the printed cube dual. Ordered pairs occur twice. -/
theorem pair_capacity_duality (hs : ∀ i j, C i j → C j i)
    (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) :
    primalMaximum z (PairCapacityCuts.pairCap C z) =
      sInf ((fun u : E → ℝ => (∑ i, z i * u i) +
        (∑ i, ∑ j, (if C i j then z i * z j * max 0 (1 - u i - u j) else 0))) '' cube) := by
  have h := (strong_duality z (PairCapacityCuts.pairCap C z) hz
    (PairCapacityCuts.pairCap_nonneg C z hz) (PairCapacityCuts.pairCap_symm C hs z)).1
  rw [h]
  unfold dualMinimum
  congr 1
  apply Set.image_congr
  intro u _
  unfold dualValue PairCapacityCuts.pairCap
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

omit [DecidableEq E] in
/-- The original pair-mass feasibility condition is exactly a packing whose
total mass meets the normalization lower bound. -/
theorem feasible_pairMasses_iff_packing (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) :
    Nonempty (FeasiblePairMasses C z) ↔
      ∃ P : Packing z (PairCapacityCuts.pairCap C z), (∑ i, z i) - 1 ≤ mass P := by
  constructor
  · rintro ⟨m⟩
    let P : Packing z (PairCapacityCuts.pairCap C z) := {
      q := m.q
      symmetric := m.symmetric
      nonneg := m.nonneg
      cap := by
        intro i j
        by_cases hij : C i j
        · simpa only [PairCapacityCuts.pairCap, hij, ite_true] using m.cap i j
        · simp only [PairCapacityCuts.pairCap, hij, ite_false, m.supported i j hij, le_refl]
      row := m.incidence
    }
    refine ⟨P, ?_⟩
    exact m.total
  · rintro ⟨P, hm⟩
    refine ⟨{
      q := P.q
      symmetric := P.symmetric
      supported := ?_
      nonneg := P.nonneg
      cap := ?_
      incidence := P.row
      total := ?_
    }⟩
    · intro i j hij
      have hc := P.cap i j
      simp only [PairCapacityCuts.pairCap, hij, ite_false] at hc
      exact le_antisymm hc (P.nonneg i j)
    · intro i j
      have hc := P.cap i j
      by_cases hij : C i j
      · simpa only [PairCapacityCuts.pairCap, hij, ite_true] using hc
      · simp only [PairCapacityCuts.pairCap, hij, ite_false] at hc
        exact hc.trans (mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j))
    · unfold mass at hm
      unfold totalOrderedMass
      linarith

/-- Every point of the cube is a valid dual test, and those tests together
are sufficient to construct the original pair masses. -/
theorem pairMasses_iff_dual_tests (hs : ∀ i j, C i j → C j i)
    (z : E → ℝ) (hz : ∀ i, 0 ≤ z i) :
    Nonempty (FeasiblePairMasses C z) ↔
      ∀ u ∈ cube, (∑ i, z i) - 1 ≤ dualValue z (PairCapacityCuts.pairCap C z) u := by
  rw [feasible_pairMasses_iff_packing C z hz]
  constructor
  · rintro ⟨P, hp⟩ u hu
    exact hp.trans (weak_duality z _ P u (fun i => (hu i).1))
  · intro ht
    obtain ⟨P, u, hu, _, he, _⟩ := exists_optimal_primal_dual z (PairCapacityCuts.pairCap C z)
      hz (PairCapacityCuts.pairCap_nonneg C z hz) (PairCapacityCuts.pairCap_symm C hs z)
    exact ⟨P, (ht u hu).trans_eq he.symm⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Appendix D.1 on the graph's actual edge and matching spaces. -/
theorem graph_poisson_iff_dual_tests (hnu : GraphPairCapacity.matchingNumber G ≤ 2)
    (z : G.edgeSet → ℝ) (hz : ∀ e, 0 ≤ z e) :
    GraphPairCapacity.PoissonAdmissible G z ↔
      ∀ u ∈ cube, (∑ e, z e) - 1 ≤
        dualValue z (PairCapacityCuts.pairCap (GraphPairCapacity.EdgeCompatible G) z) u := by
  rw [GraphPairCapacity.graph_poisson_iff_pair_capacities G hnu z hz]
  exact pairMasses_iff_dual_tests (GraphPairCapacity.EdgeCompatible G)
    (fun _ _ h => GraphPairCapacity.edgeCompatible_symm G h) z hz

end

end UnifiedPSD.PairPackingDual
