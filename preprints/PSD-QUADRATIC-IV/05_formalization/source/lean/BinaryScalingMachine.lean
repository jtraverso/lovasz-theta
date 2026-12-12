import BinaryScalingStep

/-! # The complete capacity-scaling max-flow function in polynomial binary time

A single bounded iteration runs one scaling refinement per input bit. The
bound on every intermediate encoded flow follows from feasibility and total
input capacity; truncation is therefore inactive. Leading-zero invariance
identifies its exact output with the deterministic existing `maxFlow`.
-/

namespace UnifiedPSD.BinaryScalingMachine

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryResidualTable (Word)
open BinaryScalingStep (input state)
open BinaryScalingLevels (level)
open MaterializedOddMincut (mass)
open scoped BigOperators

attribute [local irreducible] BoundedIteration.run BinaryScalingStep.advance

variable {n : ℕ}

theorem input_dimension (c : Fin n → Fin n → ℕ) (a z : Fin n) : n ≤ (input c a z).length := by
  have h := RationalMatrix.dimension_bound (fun i j => (c i j : ℚ))
  simp only [input, pairBits_length]
  omega

theorem input_capacity_lt (c : Fin n → Fin n → ℕ) (a z : Fin n) (i j : Fin n) :
    c i j < 2 ^ (input c a z).length := by
  have he : (RationalMatrix.encode (fun i j => (c i j : ℚ))).length < (input c a z).length := by
    simp only [input, pairBits_length]
    omega
  have h := (RationalMatrix.input_height (fun i j => (c i j : ℚ)) i j).1
  have hc : c i j ≤ 2 ^ (RationalMatrix.encode (fun i j => (c i j : ℚ))).length := by simpa using h
  exact hc.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) he)

theorem input_capacityBits (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    BinaryCapacityScaling.capacityBits c ≤ (input c a z).length := by
  apply Finset.sup_le
  intro p _
  exact Nat.size_le.mpr (input_capacity_lt c a z p.1 p.2)

theorem input_mass_bound (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    mass c ≤ 2 ^ (2 * n + (input c a z).length) := by
  let L := (input c a z).length
  have hsum : mass c ≤ n * n * 2 ^ L := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 ^ L :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
          (fun j _ => (input_capacity_lt c a z i j).le))
      _ = _ := by simp; ring
  have hn : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  calc
    _ ≤ n * n * 2 ^ L := hsum
    _ ≤ 2 ^ n * 2 ^ n * 2 ^ L := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

noncomputable def storagePoly : Polynomial ℕ := 100 * (Polynomial.X + 1) ^ 3

theorem iterate_length_bound (c : Fin n → Fin n → ℕ) (a z : Fin n) (j : ℕ)
    (hj : j ≤ (input c a z).length) :
    (BinaryScalingStep.advance^[j] (BinaryScalingStep.initial (input c a z))).length ≤
      storagePoly.eval (input c a z).length := by
  let L := (input c a z).length
  let r := ((input c a z).drop j).length
  have hn : n ≤ L := input_dimension c a z
  have hr : r ≤ L := by simp only [r, List.length_drop]; omega
  have hm : mass c ≤ 2 ^ (2 * n + L) := input_mass_bound c a z
  have hflow : ∀ i k, RationalHeight.Height
      (BinaryCapacityScaling.flow j (level c r) a z i k : ℚ) (2 * n + L) := by
    intro i k
    constructor
    · have habs := MaterializedFlowStorage.flow_entry_abs j (level c r) a z i k
      have hb := habs.trans ((BinaryScalingLevels.level_mass_le c r).trans hm)
      simpa only [Rat.num_intCast] using hb
    · simpa only [Rat.den_intCast] using (Nat.one_le_two_pow (n := 2 * n + L))
  have henc := RationalMatrix.encode_height (fun i k =>
    (BinaryCapacityScaling.flow j (level c r) a z i k : ℚ)) hflow
  have hmono : n * (2 * (n * (6 * (2 * n + L) + 14)) + 2) ≤
      L * (2 * (L * (6 * (2 * L + L) + 14)) + 2) := by gcongr
  rw [BinaryScalingStep.iterate_input c a z j hj]
  simp only [state, pairBits_length, storagePoly, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 100 * (L + 1) ^ 3
  nlinarith [henc.trans hmono]

noncomputable def widthCounter : PolynomialCounter storagePoly := PolynomialCounter.choose storagePoly
noncomputable def prepared (x : Word) : Word :=
  pairBits (x, pairBits (widthCounter.word x, BinaryScalingStep.initial x))
noncomputable def prepared_computes : PolyComputes prepared :=
  id_computes.pair (widthCounter.computes.pair BinaryScalingStep.initial_computes)
noncomputable def finalState : Word → Word := BoundedIteration.run BinaryScalingStep.advance ∘ prepared
noncomputable def finalState_computes : PolyComputes finalState :=
  prepared_computes.comp (BoundedIteration.run_computes BinaryScalingStep.advance_computes)
noncomputable def run : Word → Word := BinaryScalingStep.flow ∘ finalState
noncomputable def run_computes : PolyComputes run := finalState_computes.comp BinaryScalingStep.flow_computes

theorem finalState_input (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    finalState (input c a z) = state c a z [] (BinaryCapacityScaling.maxFlow c a z) := by
  unfold finalState
  simp only [Function.comp_apply, prepared]
  rw [BoundedIteration.run_eq]
  · rw [BinaryScalingStep.iterate_input c a z _ le_rfl]
    simp only [List.drop_length, List.length_nil, BinaryScalingLevels.level_zero]
    rw [BinaryScalingLevels.flow_eq_maxFlow _ c a z (input_capacityBits c a z)]
  · intro j hj
    rw [widthCounter.word_length]
    exact iterate_length_bound c a z j hj

theorem run_input (c : Fin n → Fin n → ℕ) (a z : Fin n) :
    run (input c a z) = RationalMatrix.encode (fun i j => (BinaryCapacityScaling.maxFlow c a z i j : ℚ)) := by
  rw [run, Function.comp_apply, finalState_input, BinaryScalingStep.flow_state]

end UnifiedPSD.BinaryScalingMachine
