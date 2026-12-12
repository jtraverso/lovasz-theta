import RationalOrderedFlow
import RationalPairLaws
import Mathlib.Data.Sum.Order
import Mathlib.Order.WithBot

/-! # Computed rational rank-two probability tables

The numerical table is obtained from the actual rational maximum-flow
program on the double-cover network. Feasibility is used only to prove
the computed table's meaning. Ordered pair samples carry half masses.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalComputedPairLaws

open GeneralPairCapacity PairCapacityCuts BipartiteCapacity
  Contrib.MaxFlowMinCut PoissonRankTwo GraphPairCapacity

variable {E F : Type*} [Fintype E] [LinearOrder E] [Fintype F] [LinearOrder F]

local instance nodeOrder : LinearOrder (Node (E := E) (F := F)) :=
  inferInstanceAs (LinearOrder (WithBot (WithBot (E ⊕ₗ F))))

def capacity (x : E → ℚ) (y : F → ℚ) (c : E → F → ℚ) :
    Node (E := E) (F := F) → Node (E := E) (F := F) → ℚ
  | none, some (some (.inl i)) => x i
  | some (some (.inl i)), some (some (.inr j)) => c i j
  | some (some (.inr j)), some none => y j
  | _, _ => 0

def matrix (x : E → ℚ) (y : F → ℚ) (c : E → F → ℚ) : E → F → ℚ :=
  let f := RationalOrderedFlow.flow (capacity x y c) none (some none)
  fun i j => f (some (some (.inl i))) (some (some (.inr j)))

theorem matrix_correct (x : E → ℚ) (y : F → ℚ) (c : E → F → ℚ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hc : ∀ i j, 0 ≤ c i j) (m : ℝ)
    (hcut : ∀ A : Finset E, ∀ B : Finset F,
      m ≤ (∑ i ∈ Aᶜ, (x i : ℝ)) + (∑ j ∈ B, (y j : ℝ)) +
        ∑ i ∈ A, ∑ j ∈ Bᶜ, (c i j : ℝ)) :
    (∀ i j, 0 ≤ matrix x y c i j) ∧ (∀ i j, matrix x y c i j ≤ c i j) ∧
      (∀ i, (∑ j, matrix x y c i j) ≤ x i) ∧
      (∀ j, (∑ i, matrix x y c i j) ≤ y j) ∧
      m ≤ ∑ i, ∑ j, (matrix x y c i j : ℝ) := by
  let xr : E → ℝ := fun i => x i
  let yr : F → ℝ := fun j => y j
  let cr : E → F → ℝ := fun i j => c i j
  have hxR : ∀ i, 0 ≤ xr i := fun i => by dsimp [xr]; exact_mod_cast hx i
  have hyR : ∀ j, 0 ≤ yr j := fun j => by dsimp [yr]; exact_mod_cast hy j
  have hcR : ∀ i j, 0 ≤ cr i j := fun i j => by dsimp [cr]; exact_mod_cast hc i j
  let Net := network xr yr cr hxR hyR hcR
  have hcap : ∀ u v, Net.cap u v = (capacity x y c u v : ℝ) := by
    rintro (_ | _ | (_ | _)) (_ | _ | (_ | _)) <;>
      simp [Net, network, BipartiteCapacity.capacity, capacity, xr, yr, cr]
  obtain ⟨P, hp, hmax⟩ := RationalOrderedFlow.flow_realizes Net (capacity x y c) hcap
  have hmP : m ≤ P.value := by
    obtain ⟨Q, C, hQC⟩ := maxflow_eq_mincut Net
    have hmC : m ≤ C.capacity := by
      rw [cut_capacity xr yr cr hxR hyR hcR]
      let A : Finset E := Finset.univ.filter (fun i => some (some (.inl i)) ∈ C.S)
      let B : Finset F := Finset.univ.filter (fun j => some (some (.inr j)) ∈ C.S)
      simpa only [A, B, Finset.compl_filter, Finset.sum_filter, ite_not] using hcut A B
    exact (hQC ▸ hmC).trans (hmax Q)
  have heq : ∀ i j, (matrix x y c i j : ℝ) =
      P.f (some (some (.inl i))) (some (some (.inr j))) := fun i j => (hp _ _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h := P.capacitated (some (some (.inr j))) (some (some (.inl i)))
    change P.f _ _ ≤ 0 at h
    have hs := P.skew (some (some (.inl i))) (some (some (.inr j)))
    have hr : (0 : ℝ) ≤ matrix x y c i j := by rw [heq]; linarith
    exact_mod_cast hr
  · intro i j
    have h := P.capacitated (some (some (.inl i))) (some (some (.inr j)))
    change P.f _ _ ≤ (c i j : ℝ) at h
    rw [← heq] at h
    exact_mod_cast h
  · intro i
    have h : (∑ j, (matrix x y c i j : ℝ)) ≤ (x i : ℝ) := by
      simp_rw [heq]
      rw [flow_row_sum xr yr cr hxR hyR hcR P]
      exact P.capacitated _ _
    exact_mod_cast h
  · intro j
    have h : (∑ i, (matrix x y c i j : ℝ)) ≤ (y j : ℝ) := by
      simp_rw [heq]
      rw [flow_col_sum xr yr cr hxR hyR hcR P]
      exact P.capacitated _ _
    exact_mod_cast h
  · simpa only [heq, flow_total xr yr cr hxR hyR hcR P] using hmP

variable (C : E → E → Prop) [DecidableRel C]

def pairCapacity (z : E → ℚ) : E → E → ℚ :=
  fun i j => if C i j then 2 * z i * z j else 0

def pairMass (z : E → ℚ) : E → E → ℚ :=
  let q := matrix z z (pairCapacity C z)
  fun i j => (q i j + q j i) / 2

theorem pairMass_feasible (hs : ∀ i j, C i j → C j i)
    (z : E → ℚ) (hz : ∀ i, 0 ≤ z i)
    (hm : Nonempty (FeasiblePairMasses C (fun i => (z i : ℝ)))) :
    ∃ m : FeasiblePairMasses C (fun i => (z i : ℝ)),
      ∀ i j, m.q i j = (pairMass C z i j : ℝ) := by
  let cap := pairCapacity C z
  have hcap0 : ∀ i j, 0 ≤ cap i j := by
    intro i j
    dsimp [cap, pairCapacity]
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j)
    · exact le_rfl
  have hcapcast : ∀ i j, (cap i j : ℝ) = pairCap C (fun i => (z i : ℝ)) i j := by
    intro i j
    unfold cap pairCapacity pairCap
    split_ifs <;> push_cast <;> rfl
  have ht := cutTests_of_pairMasses C _ hm.some
  obtain ⟨hq0, hqc, hrow, hcol, htot⟩ := matrix_correct z z cap hz hz hcap0
    (2 * ((∑ i, (z i : ℝ)) - 1)) (by simpa only [hcapcast, CutTests] using ht)
  let q := matrix z z cap
  let m : FeasiblePairMasses C (fun i => (z i : ℝ)) := {
    q := fun i j => ((q i j + q j i) / 2 : ℚ)
    symmetric := by intros; congr 1; ring
    supported := by
      intro i j hij
      have hji : ¬ C j i := fun h => hij (hs j i h)
      have h1 := hqc i j
      have h2 := hqc j i
      simp only [cap, pairCapacity, hij, hji, ite_false] at h1 h2
      have e1 : q i j = 0 := le_antisymm h1 (hq0 i j)
      have e2 : q j i = 0 := le_antisymm h2 (hq0 j i)
      simp only [e1, e2, add_zero, zero_div, Rat.cast_zero]
    nonneg := by
      intro i j
      exact_mod_cast (div_nonneg (add_nonneg (hq0 i j) (hq0 j i)) (by norm_num) :
        (0 : ℚ) ≤ (q i j + q j i) / 2)
    cap := by
      intro i j
      have h1 : q i j ≤ 2 * z i * z j := (hqc i j).trans (by
        dsimp [cap, pairCapacity]; split_ifs; exact le_rfl
        exact mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j))
      have h2 : q j i ≤ 2 * z i * z j := (hqc j i).trans (by
        dsimp [cap, pairCapacity]; split_ifs
        · nlinarith
        · exact mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j))
      have h : (q i j + q j i) / 2 ≤ 2 * z i * z j := by linarith
      exact_mod_cast h
    incidence := by
      intro i
      unfold rowMass
      have h : (∑ j, (q i j + q j i) / 2) ≤ z i := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        linarith [hrow i, hcol i]
      change (∑ j, (((q i j + q j i) / 2 : ℚ) : ℝ)) ≤ (z i : ℝ)
      exact_mod_cast h
    total := by
      unfold totalOrderedMass
      push_cast
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      have hcomm : (∑ i, ∑ j, (q j i : ℝ)) = ∑ i, ∑ j, (q i j : ℝ) := Finset.sum_comm
      rw [hcomm]
      linarith }
  exact ⟨m, fun _ _ => rfl⟩

def weight (z : E → ℚ) : Option (E ⊕ (E × E)) → ℚ :=
  let q := pairMass C z
  fun s => match s with
    | none => 1 - (∑ i, z i) + (∑ i, ∑ j, q i j) / 2
    | some (.inl i) => z i - ∑ j, q i j
    | some (.inr ij) => q ij.1 ij.2 / 2

theorem weight_cast (z : E → ℚ) (q : E → E → ℝ)
    (hq : ∀ i j, q i j = (pairMass C z i j : ℝ))
    (ω : Option (E ⊕ (E × E))) :
    pairWeight (fun i => (z i : ℝ)) q ω = (weight C z ω : ℝ) := by
  cases ω with
  | none => simp only [weight, pairWeight, totalOrderedMass, hq]; push_cast; rfl
  | some a =>
    cases a with
    | inl i => simp only [weight, pairWeight, rowMass, hq]; push_cast; rfl
    | inr ij => simp only [weight, pairWeight, hq]; push_cast; rfl

/-- One computed rational table gives a law with the prescribed marginals
and all Poisson tests. The algorithm is independent of the feasibility
witness and does not select a maximum flow noncomputably. -/
theorem computed_pair_law (hs : ∀ i j, C i j → C j i)
    (htri : ∀ i j k, C i j → C j k → C k i → False)
    (z : E → ℚ) (hz : ∀ i, 0 ≤ z i)
    (hm : Nonempty (FeasiblePairMasses C (fun i => (z i : ℝ)))) :
    ∃ law : FinitePoissonLaw (pairState C) (fun i => (z i : ℝ)),
      ∀ ω, law.weight ω = (weight C z ω : ℝ) := by
  obtain ⟨m, hmq⟩ := pairMass_feasible C hs z hz hm
  have hzR : ∀ i, (0 : ℝ) ≤ z i := fun i => by exact_mod_cast hz i
  refine ⟨lawOfPairMasses C hs htri (fun i => (z i : ℝ)) hzR m, ?_⟩
  intro ω
  exact weight_cast C z m.q hmq ω

end UnifiedPSD.RationalComputedPairLaws
