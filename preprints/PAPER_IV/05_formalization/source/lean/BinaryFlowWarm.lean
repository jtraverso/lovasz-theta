import BinaryFlowAugment
import MaterializedFlowStorage

/-! # Verified binary warm-start augmentation loop

The loop performs exactly `n^2` complete augmentations. Its binary storage
budget is discharged from feasibility of every partial flow, whose two signed
bounds follow from antisymmetry and capacity. Feasibility is a mathematical
invariant of actual scaling states, not a supplied running-time certificate.
-/

namespace UnifiedPSD.BinaryFlowWarm

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryResidualTable (Word)
open MaterializedOddMincut (mass)
open scoped BigOperators

attribute [local irreducible] BoundedIteration.run BinaryFlowAugment.advance

variable {n : ℕ}

def input (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n)) : Word :=
  BinaryFlowAugment.input (fun i j => (c i j : ℚ)) (fun i j => (b i j : ℚ)) a z

noncomputable def nword (x : Word) : Word :=
  BinaryResidualIteration.listRuler (BinaryFlowAugment.capacity x)
noncomputable def nword_computes : PolyComputes nword :=
  BinaryFlowAugment.capacity_computes.comp BinaryResidualIteration.listRuler_computes
noncomputable def ruler (x : Word) : Word := RepeatedAppend.copies (nword x).length (nword x)
noncomputable def ruler_computes : PolyComputes ruler := UnaryResources.copy_computes nword_computes nword_computes

theorem ruler_input (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n)) :
    ruler (input c a z b) = List.replicate (n * n) true := by
  simp only [ruler, nword, input, BinaryFlowAugment.capacity_input, RationalMatrix.encode,
    BinaryResidualIteration.listRuler_encode, List.length_ofFn, List.length_replicate,
    UnaryResources.copies_replicate]

theorem iterate_input (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n)) (k : ℕ) :
    BinaryFlowAugment.advance^[k] (input c a z b) =
      input c a z (BinaryCapacityScaling.warm c a z b k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [input, BinaryFlowAugment.advance_input, BinaryFlowAugment.augmented_cast,
        BinaryCapacityScaling.warm]

theorem input_capacity_height (c : Fin n → Fin n → ℕ) (a z : Fin n)
    (b : UnitFlow.Matrix (Fin n)) (i j : Fin n) : c i j ≤ 2 ^ (input c a z b).length := by
  have hinput : (RationalMatrix.encode (fun i j => (c i j : ℚ))).length ≤ (input c a z b).length := by
    simp only [input, BinaryFlowAugment.input, pairBits_length]
    omega
  have h := (RationalMatrix.input_height (fun i j => (c i j : ℚ)) i j).1
  have hc : c i j ≤ 2 ^ (RationalMatrix.encode (fun i j => (c i j : ℚ))).length := by simpa using h
  exact hc.trans (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hinput)

theorem input_dimension (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n)) :
    n ≤ (input c a z b).length := by
  have h := RationalMatrix.dimension_bound (fun i j => (c i j : ℚ))
  simp only [input, BinaryFlowAugment.input, pairBits_length]
  omega

theorem input_mass_bound (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n)) :
    mass c ≤ 2 ^ (2 * n + (input c a z b).length) := by
  let L := (input c a z b).length
  have hsum : mass c ≤ n * n * 2 ^ L := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 ^ L :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => input_capacity_height c a z b i j))
      _ = _ := by simp; ring
  have hn : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  calc
    _ ≤ n * n * 2 ^ L := hsum
    _ ≤ 2 ^ n * 2 ^ n * 2 ^ L := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

noncomputable def storagePoly : Polynomial ℕ := 100 * (Polynomial.X + 1) ^ 3

theorem iterate_length_bound (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n))
    (hb : UnitFlow.Feasible c a z b) (k : ℕ) :
    (BinaryFlowAugment.advance^[k] (input c a z b)).length ≤ storagePoly.eval (input c a z b).length := by
  let L := (input c a z b).length
  have hn : n ≤ L := input_dimension c a z b
  have hm : mass c ≤ 2 ^ (2 * n + L) := input_mass_bound c a z b
  have hflow : ∀ i j, OAI.MetricKMedianRecovery.RationalHeight.Height
      (BinaryCapacityScaling.warm c a z b k i j : ℚ) (2 * n + L) := by
    intro i j
    constructor
    · simpa only [Rat.num_intCast] using (MaterializedFlowStorage.warm_entry_abs c a z b hb k i j).trans hm
    · simpa only [Rat.den_intCast] using (Nat.one_le_two_pow (n := 2 * n + L))
  have henc := RationalMatrix.encode_height (fun i j => (BinaryCapacityScaling.warm c a z b k i j : ℚ)) hflow
  have hprefix : 2 * (BinaryResidualTable.vertexCode a).length +
      2 * (BinaryResidualTable.vertexCode z).length +
      2 * (RationalMatrix.encode (fun i j => (c i j : ℚ))).length + 3 ≤ L := by
    dsimp only [L, input, BinaryFlowAugment.input]
    simp only [pairBits_length]
    omega
  have hmono : n * (2 * (n * (6 * (2 * n + L) + 14)) + 2) ≤
      L * (2 * (L * (6 * (2 * L + L) + 14)) + 2) := by gcongr
  simp only [storagePoly, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 100 * (L + 1) ^ 3
  rw [iterate_input]
  simp only [input, BinaryFlowAugment.input, pairBits_length]
  nlinarith [henc.trans hmono]

noncomputable def widthCounter : PolynomialCounter storagePoly := PolynomialCounter.choose storagePoly
noncomputable def prepared (x : Word) : Word := pairBits (ruler x, pairBits (widthCounter.word x, x))
noncomputable def prepared_computes : PolyComputes prepared :=
  ruler_computes.pair (widthCounter.computes.pair id_computes)
noncomputable def finalState : Word → Word := BoundedIteration.run BinaryFlowAugment.advance ∘ prepared
noncomputable def finalState_computes : PolyComputes finalState :=
  prepared_computes.comp (BoundedIteration.run_computes BinaryFlowAugment.advance_computes)
noncomputable def run : Word → Word := BinaryFlowAugment.flow ∘ finalState
noncomputable def run_computes : PolyComputes run := finalState_computes.comp BinaryFlowAugment.flow_computes

theorem finalState_input (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n))
    (hb : UnitFlow.Feasible c a z b) :
    finalState (input c a z b) = input c a z (BinaryCapacityScaling.warm c a z b (n * n)) := by
  simp only [finalState, Function.comp_apply, prepared]
  rw [BoundedIteration.run_eq]
  · rw [ruler_input, List.length_replicate, iterate_input]
  · intro j _
    rw [widthCounter.word_length]
    exact iterate_length_bound c a z b hb j

theorem run_input (c : Fin n → Fin n → ℕ) (a z : Fin n) (b : UnitFlow.Matrix (Fin n))
    (hb : UnitFlow.Feasible c a z b) :
    run (input c a z b) =
      RationalMatrix.encode (fun i j => (BinaryCapacityScaling.warm c a z b (n * n) i j : ℚ)) := by
  rw [run, Function.comp_apply, finalState_input c a z b hb]
  exact BinaryFlowAugment.flow_input _ _ _ _

end UnifiedPSD.BinaryFlowWarm
