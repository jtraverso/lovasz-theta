import OptionalMatchingValue
import WeightedMatchingRecovery
import Mathlib.Data.Prod.Lex

/-! An executable optimum optional matching, for arbitrary signed integer
weights. The numerical value program is supplied by `OptionalMatchingValue`,
not as an assumed oracle. Reconstruction uses at most two value calls per
input edge; each such call uses the proved logarithmic number of threshold
decisions. These query bounds do not assert a bound on total binary time. -/

open scoped BigOperators
namespace UnifiedPSD.OptionalMatchingAlgorithm

open OAI.BinaryMatching SortedMatchingDoubling

variable {n : ℕ}

/-- Lexicographic order makes the reconstruction's choice of an edge
executable, without arbitrary choice or enumeration of matchings. -/
@[instance_reducible] def edgeOrder (n : ℕ) : LinearOrder (Pair n) :=
  LinearOrder.lift' (fun e : Pair n => toLex e.val) (by
    intro a b hab
    exact Subtype.ext (congrArg ofLex hab))

local instance : LinearOrder (Pair n) := edgeOrder n

def Compatible (e f : Pair n) : Prop :=
  e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
    e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2

instance : DecidableRel (@Compatible n) := fun e f =>
  inferInstanceAs (Decidable (e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
    e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2))

theorem compatible_symm (e f : Pair n) (hef : Compatible e f) : Compatible f e :=
  ⟨hef.1.symm, hef.2.2.1.symm, hef.2.1.symm, hef.2.2.2.symm⟩

theorem matching_iff_pairwise (M : Finset (Pair n)) :
    IsMatching M ↔ (M : Set (Pair n)).Pairwise Compatible := by
  constructor
  · intro hM e he f hf hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact hne (hM e.val.1 e he (Or.inl rfl) f hf (Or.inl h.symm))
    · intro h
      exact hne (hM e.val.1 e he (Or.inl rfl) f hf (Or.inr h.symm))
    · intro h
      exact hne (hM e.val.2 e he (Or.inr rfl) f hf (Or.inl h.symm))
    · intro h
      exact hne (hM e.val.2 e he (Or.inr rfl) f hf (Or.inr h.symm))
  · intro hp v e he hev f hf hfv
    by_contra hne
    have hc := hp he hf hne
    rcases hev with he1 | he2 <;> rcases hfv with hf1 | hf2
    · exact hc.1 (he1.trans hf1.symm)
    · exact hc.2.1 (he1.trans hf2.symm)
    · exact hc.2.2.1 (he2.trans hf1.symm)
    · exact hc.2.2.2 (he2.trans hf2.symm)

theorem feasible_iff (A M : Finset (Pair n)) :
    WeightedMatchingRecovery.Feasible Compatible A M ↔ M ⊆ A ∧ IsMatching M := by
  exact and_congr Iff.rfl (matching_iff_pairwise M).symm

/-- A concrete implementation of the rational-valued interface used by
the generic reconstruction theorem. The weights here remain integer inputs. -/
def rationalValue (w : Pair n → ℤ) (A : Finset (Pair n)) : ℚ :=
  OptionalMatchingValue.value A w

theorem rationalValue_correct (w : Pair n → ℤ) :
    WeightedMatchingRecovery.ValueOracle Compatible (fun e => (w e : ℚ))
      (rationalValue w) := by
  intro A
  obtain ⟨hatt, hub⟩ := OptionalMatchingValue.value_correct A w
  constructor
  · obtain ⟨M, hMA, hM, hscore⟩ := hatt
    refine ⟨M, (feasible_iff A M).mpr ⟨hMA, hM⟩, ?_⟩
    change (∑ e ∈ M, (w e : ℚ)) = (OptionalMatchingValue.value A w : ℚ)
    exact_mod_cast hscore
  · intro M hM
    obtain ⟨hMA, hmatch⟩ := (feasible_iff A M).mp hM
    have hb := hub M hMA hmatch
    change (∑ e ∈ M, (w e : ℚ)) ≤ (OptionalMatchingValue.value A w : ℚ)
    exact_mod_cast hb

/-- The output consists of actual selected edges and the number of value
queries used for reconstruction. No oracle is a program argument. -/
def recover (A : Finset (Pair n)) (w : Pair n → ℤ) : Finset (Pair n) × ℕ :=
  WeightedMatchingRecovery.recover Compatible (rationalValue w) A

theorem recover_correct (A : Finset (Pair n)) (w : Pair n → ℤ) :
    (recover A w).1 ⊆ A ∧ IsMatching (recover A w).1 ∧
      (∑ e ∈ (recover A w).1, w e) = (OptionalMatchingValue.value A w : ℤ) ∧
      (recover A w).2 ≤ 2 * A.card := by
  have hc := WeightedMatchingRecovery.recover_correct Compatible compatible_symm
    (fun e => (w e : ℚ)) (rationalValue w) (rationalValue_correct w) A
  have hf := (feasible_iff A (recover A w).1).mp hc.1
  refine ⟨hf.1, hf.2, ?_, hc.2.2⟩
  have hs : (∑ e ∈ (recover A w).1, (w e : ℚ)) =
      (OptionalMatchingValue.value A w : ℚ) := hc.2.1
  exact_mod_cast hs

/-- Complete optimality for every finite edge set and signed integer
weight function, including the empty graph and zero optimum. -/
theorem recover_optimal (A : Finset (Pair n)) (w : Pair n → ℤ) :
    (recover A w).1 ⊆ A ∧ IsMatching (recover A w).1 ∧
      (∀ M, M ⊆ A → IsMatching M →
        (∑ e ∈ M, w e) ≤ ∑ e ∈ (recover A w).1, w e) ∧
      (recover A w).2 ≤ 2 * A.card := by
  obtain ⟨hsub, hmatch, hscore, hqueries⟩ := recover_correct A w
  refine ⟨hsub, hmatch, ?_, hqueries⟩
  intro M hMA hM
  rw [hscore]
  exact (OptionalMatchingValue.value_correct A w).2 M hMA hM

theorem recover_empty (w : Pair n → ℤ) : recover ∅ w = (∅, 0) := by
  rw [recover, WeightedMatchingRecovery.recover]
  simp

theorem recover_small (hn : n < 2) (A : Finset (Pair n)) (w : Pair n → ℤ) :
    recover A w = (∅, 0) := by
  rw [OptionalMatchingValue.edgeSet_eq_empty_of_small hn A, recover_empty]

/-- Every subproblem has no larger decision-query bound than the
original edge set. It is useful when composing the two query bounds. -/
theorem subproblem_queries (A B : Finset (Pair n)) (w : Pair n → ℤ) (hBA : B ⊆ A) :
    (OptionalMatchingValue.valueWithCount B w).2 ≤
      Nat.clog 2 (OptionalMatchingValue.weightMass A w + 1) := by
  exact (OptionalMatchingValue.value_queries B w).trans
    (Nat.clog_mono_right 2 (Nat.add_le_add_right
      (OptionalMatchingValue.weightMass_mono w hBA) 1))

end UnifiedPSD.OptionalMatchingAlgorithm
