import OAI.Computability.MatchingCount.UnitMincut
import Mathlib.Data.Nat.Size

/-!
# Exact capacity scaling for the unit-augmentation flow core

The imported unit-augmentation algorithm uses a number of augmentations
proportional to capacity in unary. This module instead recurses on capacity
bits and proves a bound of n^2 unit augmentations per bit, starting from the
doubled optimum at the preceding bit. No min-cut oracle is assumed.
The operation bound is separate from a binary-machine implementation.
-/

open scoped BigOperators
namespace UnifiedPSD.BinaryCapacityScaling

open OAI.BinaryMatching OAI.BinaryMatching.UnitFlow OAI.BinaryMatching.ResidualSearch

variable {n : ℕ}

def warm (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n)) :
    ℕ → UnitFlow.Matrix (Fin n)
  | 0 => b
  | k + 1 => UnitMincut.augment c a z (warm c a z b k)

theorem warm_feasible (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (b : UnitFlow.Matrix (Fin n)) (hb : Feasible c a z b) (k : ℕ) :
    Feasible c a z (warm c a z b k) := by
  induction k with
  | zero => exact hb
  | succ k ih => exact UnitMincut.augment_preserves c a z _ ih

theorem warm_none_or_value (c : Fin n → Fin n → ℕ) (a z : Fin n) (haz : a ≠ z)
    (b : UnitFlow.Matrix (Fin n)) (k : ℕ) :
    search (UnitMincut.residual c (warm c a z b k)) a n z = none ∨
      divergence (warm c a z b k) a = divergence b a + k := by
  induction k with
  | zero => exact Or.inr (by simp [warm])
  | succ k ih =>
    cases he : search (UnitMincut.residual c (warm c a z b k)) a n z with
    | none =>
      left
      rwa [warm, UnitMincut.augment_of_none c a z _ he]
    | some p =>
      have hv := ih.resolve_left (by simp [he])
      right
      rw [warm, UnitMincut.augment_of_some c a z _ p he]
      obtain ⟨hhead, hlast, _, _⟩ :=
        search_path (UnitMincut.residual c (warm c a z b k)) a z p he
      rw [augment_value haz _ p hhead hlast, hv]
      push_cast
      ring

/-- A proved cut-gap bound certifies termination of the actual warm-start
iteration. The cut need not be a minimum cut at the current capacity. -/
theorem warm_no_path_of_cut_gap (c : Fin n → Fin n → ℕ) (a z : Fin n) (haz : a ≠ z)
    (b : UnitFlow.Matrix (Fin n)) (hb : Feasible c a z b)
    (S : Finset (Fin n)) (ha : a ∈ S) (hz : z ∉ S) (K : ℕ)
    (hgap : (cutCapacity c S : ℤ) ≤ divergence b a + K) :
    search (UnitMincut.residual c (warm c a z b K)) a n z = none := by
  rcases warm_none_or_value c a z haz b K with h | h
  · exact h
  · cases he : search (UnitMincut.residual c (warm c a z b K)) a n z with
    | none => rfl
    | some p =>
      have hbound := weak_duality (warm_feasible c a z b hb (K + 1)) S ha hz
      rw [warm, UnitMincut.augment_of_some c a z _ p he] at hbound
      obtain ⟨hhead, hlast, _, _⟩ :=
        search_path (UnitMincut.residual c (warm c a z b K)) a z p he
      rw [augment_value haz _ p hhead hlast, h] at hbound
      omega

def terminalCut (c : Fin n → Fin n → ℕ) (a : Fin n) (b : UnitFlow.Matrix (Fin n)) :
    Finset (Fin n) := reached (search (UnitMincut.residual c b) a n)

theorem terminalCut_certificate (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (b : UnitFlow.Matrix (Fin n)) (hb : Feasible c a z b)
    (hn : search (UnitMincut.residual c b) a n z = none) :
    a ∈ terminalCut c a b ∧ z ∉ terminalCut c a b ∧
      (cutCapacity c (terminalCut c a b) : ℤ) = divergence b a := by
  obtain ⟨ha, hz, hclosed⟩ := search_no_path (UnitMincut.residual c b) a z hn
  refine ⟨ha, hz, ?_⟩
  rw [← source_cut hb (terminalCut c a b) ha hz]
  simp only [cutCapacity, cutFlow, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  symm
  apply le_antisymm (hb.capacity i j)
  by_contra hnot
  exact (Finset.mem_compl.mp hj) (hclosed i hi j (lt_of_not_ge hnot))

def half (c : Fin n → Fin n → ℕ) : Fin n → Fin n → ℕ := fun i j => c i j / 2

def doubleFlow (b : UnitFlow.Matrix (Fin n)) : UnitFlow.Matrix (Fin n) :=
  fun i j => 2 * b i j

@[simp] theorem divergence_double (b : UnitFlow.Matrix (Fin n)) (a : Fin n) :
    divergence (doubleFlow b) a = 2 * divergence b a := by
  simp [divergence, doubleFlow, Finset.mul_sum]

theorem double_feasible (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (b : UnitFlow.Matrix (Fin n)) (hb : Feasible (half c) a z b) :
    Feasible c a z (doubleFlow b) := by
  constructor
  · intro i j
    simp only [doubleFlow, hb.antisymm i j]
    ring
  · intro i j
    have h := hb.capacity i j
    have hnat : 2 * (c i j / 2) ≤ c i j := by omega
    have hint : (2 : ℤ) * (half c i j : ℤ) ≤ (c i j : ℤ) := by
      exact_mod_cast hnat
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℤ) ≤ 2)).trans hint
  · intro i hia hiz
    rw [divergence_double, hb.conservation i hia hiz, mul_zero]

theorem cut_capacity_refine (c : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    cutCapacity c S ≤ 2 * cutCapacity (half c) S + n * n := by
  calc
    cutCapacity c S ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, (2 * (half c i j) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      dsimp [half]
      omega
    _ = 2 * cutCapacity (half c) S + S.card * Sᶜ.card := by
      simp [cutCapacity, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * cutCapacity (half c) S + n * n := by
      gcongr
      · simpa using Finset.card_le_univ S
      · simpa using Finset.card_le_univ Sᶜ

/-- Refining one binary digit needs at most n^2 successful unit
augmentations. The warm start is the explicitly doubled previous flow. -/
theorem refine_correct (c : Fin n → Fin n → ℕ) (a z : Fin n) (haz : a ≠ z)
    (b : UnitFlow.Matrix (Fin n)) (hb : Feasible (half c) a z b)
    (hn : search (UnitMincut.residual (half c) b) a n z = none) :
    Feasible c a z (warm c a z (doubleFlow b) (n * n)) ∧
      search (UnitMincut.residual c (warm c a z (doubleFlow b) (n * n))) a n z = none := by
  have hb0 := double_feasible c a z b hb
  refine ⟨warm_feasible c a z _ hb0 _, ?_⟩
  obtain ⟨ha, hz, hval⟩ := terminalCut_certificate (half c) a z b hb hn
  apply warm_no_path_of_cut_gap c a z haz _ hb0 (terminalCut (half c) a b) ha hz
  have hbound : (cutCapacity c (terminalCut (half c) a b) : ℤ) ≤
      2 * (cutCapacity (half c) (terminalCut (half c) a b) : ℤ) + (n * n : ℕ) := by
    exact_mod_cast cut_capacity_refine c (terminalCut (half c) a b)
  simpa only [hval, divergence_double] using hbound

def flow : ℕ → (Fin n → Fin n → ℕ) → Fin n → Fin n → UnitFlow.Matrix (Fin n)
  | 0, _, _, _ => fun _ _ => 0
  | k + 1, c, a, z => warm c a z (doubleFlow (flow k (half c) a z)) (n * n)

theorem flow_correct (k : ℕ) (c : Fin n → Fin n → ℕ) (a z : Fin n) (haz : a ≠ z)
    (hcap : ∀ i j, c i j < 2 ^ k) :
    Feasible c a z (flow k c a z) ∧
      search (UnitMincut.residual c (flow k c a z)) a n z = none := by
  induction k generalizing c with
  | zero =>
    have hc : c = fun _ _ => 0 := by
      funext i j
      have h := hcap i j
      simp only [pow_zero] at h
      omega
    subst c
    refine ⟨feasible_zero _ a z, ?_⟩
    exact warm_no_path_of_cut_gap (fun _ _ : Fin n => 0) a z haz
      (fun _ _ => 0) (feasible_zero _ a z) {a} (by simp)
      (by simpa using haz.symm) 0 (by simp [cutCapacity, divergence])
  | succ k ih =>
    have hhalf : ∀ i j, half c i j < 2 ^ k := by
      intro i j
      apply (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr
      simpa only [pow_succ] using hcap i j
    obtain ⟨hb, hn⟩ := ih (half c) hhalf
    exact refine_correct c a z haz _ hb hn

def capacityBits (c : Fin n → Fin n → ℕ) : ℕ :=
  Finset.univ.sup (fun p : Fin n × Fin n => (c p.1 p.2).size)

theorem capacity_lt (c : Fin n → Fin n → ℕ) (i j : Fin n) :
    c i j < 2 ^ capacityBits c := by
  apply Nat.size_le.mp
  exact Finset.le_sup (f := fun p : Fin n × Fin n => (c p.1 p.2).size) (Finset.mem_univ (i, j))

def maxFlow (c : Fin n → Fin n → ℕ) (a z : Fin n) : UnitFlow.Matrix (Fin n) :=
  flow (capacityBits c) c a z

def minCut (c : Fin n → Fin n → ℕ) (a z : Fin n) : Finset (Fin n) :=
  terminalCut c a (maxFlow c a z)

theorem maxFlow_correct (c : Fin n → Fin n → ℕ) (a z : Fin n) (haz : a ≠ z) :
    Feasible c a z (maxFlow c a z) ∧
      search (UnitMincut.residual c (maxFlow c a z)) a n z = none :=
  flow_correct _ c a z haz (capacity_lt c)

theorem minCut_correct (c : Fin n → Fin n → ℕ) (a z : Fin n) (haz : a ≠ z) :
    a ∈ minCut c a z ∧ z ∉ minCut c a z ∧
      (cutCapacity c (minCut c a z) : ℤ) = divergence (maxFlow c a z) a ∧
      ∀ S : Finset (Fin n), a ∈ S → z ∉ S → cutCapacity c (minCut c a z) ≤ cutCapacity c S := by
  obtain ⟨hb, hn⟩ := maxFlow_correct c a z haz
  obtain ⟨ha, hz, heq⟩ := terminalCut_certificate c a z _ hb hn
  refine ⟨ha, hz, heq, ?_⟩
  intro S hSa hSz
  have h := weak_duality hb S hSa hSz
  rw [← heq] at h
  exact_mod_cast h

/-- Instrumented execution: the counter travels with the actual returned
flow. Each warm-start step calls the unit augmenter once. -/
def countedFlow : ℕ → (Fin n → Fin n → ℕ) → Fin n → Fin n →
    UnitFlow.Matrix (Fin n) × ℕ
  | 0, _, _, _ => (fun _ _ => 0, 0)
  | k + 1, c, a, z =>
    let child := countedFlow k (half c) a z
    (warm c a z (doubleFlow child.1) (n * n), child.2 + n * n)

theorem countedFlow_fst (k : ℕ) (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    (countedFlow k c a z).1 = flow k c a z := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp only [countedFlow, flow, ih]

/-- Exact augmenter-call count for the instrumented execution. This is
not yet a theorem about an encoded binary Turing machine. -/
theorem countedFlow_calls (k : ℕ) (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    (countedFlow k c a z).2 = k * n * n := by
  induction k generalizing c with
  | zero => simp [countedFlow]
  | succ k ih => simp only [countedFlow, ih]; ring

end UnifiedPSD.BinaryCapacityScaling
