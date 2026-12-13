import PairCapacityCuts
import PairCapacityTransport
import GraphPairCapacity
import RationalFlow

/-! # Rational laws for rational rank-two marginals

The rational-capacity network has a rational maximum flow. Symmetrization and
the explicit empty/singleton/pair weights then give a rational law, including
degenerate faces of the feasibility polytope.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalPairLaws

open GeneralPairCapacity PairCapacityCuts BipartiteCapacity RationalFlow
open Contrib.MaxFlowMinCut PoissonRankTwo GraphPairCapacity

noncomputable section

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def rationalCapacity (x : E → ℚ) (y : F → ℚ) (c : E → F → ℚ) :
    Node (E := E) (F := F) → Node (E := E) (F := F) → ℚ
  | none, some (some (.inl i)) => x i
  | some (some (.inl i)), some (some (.inr j)) => c i j
  | some (some (.inr j)), some none => y j
  | _, _ => 0

theorem exists_rational_matrix_of_cuts (x : E → ℚ) (y : F → ℚ) (c : E → F → ℚ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hc : ∀ i j, 0 ≤ c i j) (m : ℝ)
    (hcut : ∀ A : Finset E, ∀ B : Finset F,
      m ≤ (∑ i ∈ Aᶜ, (x i : ℝ)) + (∑ j ∈ B, (y j : ℝ)) +
        ∑ i ∈ A, ∑ j ∈ Bᶜ, (c i j : ℝ)) :
    ∃ q : E → F → ℚ, (∀ i j, 0 ≤ q i j) ∧ (∀ i j, q i j ≤ c i j) ∧
      (∀ i, (∑ j, q i j) ≤ x i) ∧ (∀ j, (∑ i, q i j) ≤ y j) ∧
      m ≤ ∑ i, ∑ j, (q i j : ℝ) := by
  let xr : E → ℝ := fun i => x i
  let yr : F → ℝ := fun j => y j
  let cr : E → F → ℝ := fun i j => c i j
  have hxR : ∀ i, 0 ≤ xr i := fun i => by dsimp [xr]; exact_mod_cast hx i
  have hyR : ∀ j, 0 ≤ yr j := fun j => by dsimp [yr]; exact_mod_cast hy j
  have hcR : ∀ i j, 0 ≤ cr i j := fun i j => by dsimp [cr]; exact_mod_cast hc i j
  let Net := network xr yr cr hxR hyR hcR
  have hcap : ∀ u v, Net.cap u v = (rationalCapacity x y c u v : ℝ) := by
    rintro (_ | _ | (_ | _)) (_ | _ | (_ | _)) <;>
      simp [Net, network, capacity, rationalCapacity, xr, yr, cr]
  obtain ⟨P, p, hp, hmax⟩ := exists_rational_maxflow Net (rationalCapacity x y c) hcap
  have hmP : m ≤ P.value := by
    obtain ⟨Q, C, hQC⟩ := maxflow_eq_mincut Net
    have hmC : m ≤ C.capacity := by
      rw [cut_capacity xr yr cr hxR hyR hcR]
      let A : Finset E := Finset.univ.filter (fun i => some (some (.inl i)) ∈ C.S)
      let B : Finset F := Finset.univ.filter (fun j => some (some (.inr j)) ∈ C.S)
      simpa only [A, B, Finset.compl_filter, Finset.sum_filter, ite_not] using hcut A B
    exact (hQC ▸ hmC).trans (hmax Q)
  let q : E → F → ℚ := fun i j => p (some (some (.inl i))) (some (some (.inr j)))
  have heq : ∀ i j, (q i j : ℝ) = P.f (some (some (.inl i))) (some (some (.inr j))) :=
    fun i j => (hp _ _).symm
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h := P.capacitated (some (some (.inr j))) (some (some (.inl i)))
    change P.f _ _ ≤ 0 at h
    have hs := P.skew (some (some (.inl i))) (some (some (.inr j)))
    have hr : (0 : ℝ) ≤ q i j := by rw [heq]; linarith
    exact_mod_cast hr
  · intro i j
    have h := P.capacitated (some (some (.inl i))) (some (some (.inr j)))
    change P.f _ _ ≤ (c i j : ℝ) at h
    rw [← heq] at h
    exact_mod_cast h
  · intro i
    have h : (∑ j, (q i j : ℝ)) ≤ (x i : ℝ) := by
      simp_rw [heq]
      rw [flow_row_sum xr yr cr hxR hyR hcR P]
      exact P.capacitated _ _
    exact_mod_cast h
  · intro j
    have h : (∑ i, (q i j : ℝ)) ≤ (y j : ℝ) := by
      simp_rw [heq]
      rw [flow_col_sum xr yr cr hxR hyR hcR P]
      exact P.capacitated _ _
    exact_mod_cast h
  · simpa only [heq, flow_total xr yr cr hxR hyR hcR P] using hmP

variable (C : E → E → Prop) [DecidableRel C]

/-- Rational feasible pair masses exist whenever rational marginals admit real
feasible masses. No density argument is used at boundary points. -/
theorem rational_pair_masses (hs : ∀ i j, C i j → C j i)
    (z : E → ℚ) (hz : ∀ i, 0 ≤ z i)
    (hm : Nonempty (FeasiblePairMasses C (fun i => (z i : ℝ)))) :
    ∃ m : FeasiblePairMasses C (fun i => (z i : ℝ)),
      ∀ i j, ∃ q : ℚ, m.q i j = (q : ℝ) := by
  let cap : E → E → ℚ := fun i j => if C i j then 2 * z i * z j else 0
  have hcap0 : ∀ i j, 0 ≤ cap i j := by
    intro i j
    dsimp [cap]
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j)
    · exact le_rfl
  have hcapcast : ∀ i j, (cap i j : ℝ) = pairCap C (fun i => (z i : ℝ)) i j := by
    intro i j
    unfold cap pairCap
    split_ifs <;> push_cast <;> rfl
  have ht := cutTests_of_pairMasses C _ hm.some
  obtain ⟨q, hq0, hqc, hrow, hcol, htot⟩ := exists_rational_matrix_of_cuts z z cap hz hz hcap0
    (2 * ((∑ i, (z i : ℝ)) - 1)) (by simpa only [hcapcast, CutTests] using ht)
  let m : FeasiblePairMasses C (fun i => (z i : ℝ)) :=
    { q := fun i j => ((q i j + q j i) / 2 : ℚ)
      symmetric := by intros; congr 1; ring
      supported := by
        intro i j hij
        have hji : ¬ C j i := fun h => hij (hs j i h)
        have h1 := hqc i j
        have h2 := hqc j i
        simp only [cap, hij, hji, ite_false] at h1 h2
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
          dsimp [cap]; split_ifs; exact le_rfl
          exact mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j))
        have h2 : q j i ≤ 2 * z i * z j := (hqc j i).trans (by
          dsimp [cap]; split_ifs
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
  exact ⟨m, fun i j => ⟨(q i j + q j i) / 2, rfl⟩⟩

omit [DecidableEq E] in
theorem rational_pairWeight (z : E → ℚ) (q : E → E → ℝ)
    (hq : ∀ i j, ∃ t : ℚ, q i j = (t : ℝ))
    (ω : Option (E ⊕ (E × E))) :
    ∃ t : ℚ, pairWeight (fun i => (z i : ℝ)) q ω = (t : ℝ) := by
  choose p hp using hq
  cases ω with
  | none =>
    refine ⟨1 - (∑ i, z i) + (∑ i, ∑ j, p i j) / 2, ?_⟩
    simp only [pairWeight, totalOrderedMass, hp]
    push_cast
    rfl
  | some a =>
    cases a with
    | inl i =>
      refine ⟨z i - ∑ j, p i j, ?_⟩
      simp only [pairWeight, rowMass, hp]
      push_cast
      rfl
    | inr ij =>
      refine ⟨p ij.1 ij.2 / 2, ?_⟩
      simp only [pairWeight, hp]
      push_cast
      rfl

/-- The canonical rank-two law can be chosen with rational probabilities. -/
theorem exists_rational_pair_law (hs : ∀ i j, C i j → C j i)
    (htri : ∀ i j k, C i j → C j k → C k i → False)
    (z : E → ℚ) (hz : ∀ i, 0 ≤ z i)
    (hm : Nonempty (FeasiblePairMasses C (fun i => (z i : ℝ)))) :
    ∃ law : FinitePoissonLaw (pairState C) (fun i => (z i : ℝ)),
      ∀ ω, ∃ t : ℚ, law.weight ω = (t : ℝ) := by
  obtain ⟨m, hmq⟩ := rational_pair_masses C hs z hz hm
  have hzR : ∀ i, (0 : ℝ) ≤ z i := fun i => by exact_mod_cast hz i
  refine ⟨lawOfPairMasses C hs htri (fun i => (z i : ℝ)) hzR m, ?_⟩
  exact rational_pairWeight z m.q hmq

omit [Fintype E] [DecidableEq E] in
theorem rational_pushforwardWeight {Ω Ω' : Type*} [Fintype Ω] [DecidableEq Ω']
    (f : Ω → Ω') (w : Ω → ℝ) (hw : ∀ ω, ∃ t : ℚ, w ω = (t : ℝ)) (ω' : Ω') :
    ∃ t : ℚ, pushforwardWeight f w ω' = (t : ℝ) := by
  choose p hp using hw
  refine ⟨∑ ω, if f ω = ω' then p ω else 0, ?_⟩
  simp only [pushforwardWeight, hp]
  push_cast
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Corollary 4.4(1): any admissible rational vector on a graph of matching
number at most two has a law on its actual matchings with rational masses. -/
theorem graph_exists_rational_law (hnu : matchingNumber G ≤ 2)
    (z : G.edgeSet → ℚ) (hz : ∀ i, 0 ≤ z i)
    (hadm : PoissonAdmissible G (fun i => (z i : ℝ))) :
    ∃ law : FinitePoissonLaw (fun s : MatchingState G => s.val) (fun i => (z i : ℝ)),
      ∀ s, ∃ t : ℚ, law.weight s = (t : ℝ) := by
  have hzR : ∀ i, (0 : ℝ) ≤ z i := fun i => by exact_mod_cast hz i
  have hm := (graph_poisson_iff_pair_capacities G hnu (fun i => (z i : ℝ)) hzR).mp hadm
  obtain ⟨law, hrat⟩ := exists_rational_pair_law (EdgeCompatible G)
    (fun _ _ h => edgeCompatible_symm G h) (no_compatible_triangle G hnu) z hz hm
  let f : Option (G.edgeSet ⊕ (G.edgeSet × G.edgeSet)) → MatchingState G :=
    fun ω => ⟨pairState (EdgeCompatible G) ω, pairState_pairwise (EdgeCompatible G)
      (fun _ _ h => edgeCompatible_symm G h) ω⟩
  have hf : ∀ ω, (f ω).val = pairState (EdgeCompatible G) ω := fun _ => rfl
  refine ⟨pushforwardLaw (pairState (EdgeCompatible G))
    (fun s : MatchingState G => s.val) f hf (fun i => (z i : ℝ)) law, ?_⟩
  exact rational_pushforwardWeight f law.weight hrat

end

end UnifiedPSD.RationalPairLaws
