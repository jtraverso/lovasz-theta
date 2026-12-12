import BinaryOddCallbacks

/-! # The complete odd-cut recursion as a polynomial binary machine

The machine materializes the pending command stack and result stack. Exactly
3n stack transitions suffice for an even terminal set of size at least two.
Every stored contraction has no more total capacity than the input, so the
bounded-iteration width is derived from the input itself. No recursive tree,
runtime certificate, or separation oracle is supplied to the machine.
-/

namespace UnifiedPSD.BinaryOddMachine

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryGraphMask (maskCode)
open BinaryOddCallbacks (argCode joinCode)
open BinaryOddRecursion (Arg Join)
open BinaryRecursiveEval (Command State StateGood CommandGood)
open MaterializedOddMincut (mass)
open scoped BigOperators

abbrev Word := List Bool
abbrev input := @BinaryTerminalCutMachine.input

attribute [local irreducible] BinaryRecursiveMachine.runStep BinaryOddCallbacks.expand
  BinaryOddCallbacks.combine BinaryOddCallbacks.zero BinaryGraphMaskOps.cardinalRuler
  BinaryResidualIteration.listRuler BoundedIteration.run

variable {n : ℕ}

noncomputable def step : Word → Word := BinaryRecursiveMachine.runStep
  BinaryOddCallbacks.zero BinaryOddCallbacks.expand BinaryOddCallbacks.combine
noncomputable def step_computes : PolyComputes step := BinaryRecursiveMachine.runStep_computes
  BinaryOddCallbacks.zero_computes BinaryOddCallbacks.expand_computes BinaryOddCallbacks.combine_computes

noncomputable def fuel : Word → Word := BinaryGraphMaskOps.cardinalRuler ∘ discardPrefix
noncomputable def fuel_computes : PolyComputes fuel := discardPrefix_computes.comp BinaryGraphMaskOps.cardinalRuler_computes
noncomputable def initial (x : Word) : Word := pairBits (x,
  pairBits (WordList.cons (pairBits ([], pairBits (fuel x, x))) [], []))
noncomputable def initial_computes : PolyComputes initial := id_computes.pair
  ((WordList.cons_computes ((const_computes []).pair (fuel_computes.pair id_computes))
    (const_computes [])).pair (const_computes []))

noncomputable def dimensionRuler : Word → Word := BinaryResidualIteration.listRuler ∘ extractPrefix
noncomputable def dimensionRuler_computes : PolyComputes dimensionRuler :=
  extractPrefix_computes.comp BinaryResidualIteration.listRuler_computes
noncomputable def ruler (x : Word) : Word := RepeatedAppend.copies 3 (dimensionRuler x)
noncomputable def ruler_computes : PolyComputes ruler :=
  UnaryResources.copy_computes (const_computes [true,true,true]) dimensionRuler_computes

theorem initial_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    initial (input c U) = BinaryRecursiveMachine.pack (argCode (n := n)) (maskCode (n := n)) (joinCode (n := n))
      (input c U) ([Command.call U.card (c,U)], []) := by
  simp only [initial, fuel, Function.comp_apply, input, BinaryTerminalCutMachine.input,
    discardPrefix_pairBits, BinaryGraphMaskOps.cardinalRuler_input, BinaryRecursiveMachine.pack,
    BinaryRecursiveMachine.stateCode, List.map_cons, List.map_nil, BinaryRecursiveMachine.commandCode,
    WordList.encode, argCode, WordList.cons]

theorem ruler_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    ruler (input c U) = List.replicate (3*n) true := by
  simp only [ruler, dimensionRuler, Function.comp_apply, input, BinaryTerminalCutMachine.input,
    extractPrefix_pairBits, RationalMatrix.encode, BinaryResidualIteration.listRuler_encode,
    List.length_ofFn, UnaryResources.copies_replicate]

theorem step_pack (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (s : State (Arg n) (Finset (Fin n)) (Join n)) :
    step (BinaryRecursiveMachine.pack (argCode (n := n)) (maskCode (n := n)) (joinCode (n := n)) (input c U) s) =
      BinaryRecursiveMachine.pack (argCode (n := n)) (maskCode (n := n)) (joinCode (n := n)) (input c U)
        (BinaryRecursiveEval.step ∅ BinaryOddRecursion.expand BinaryOddRecursion.combine s) := by
  apply BinaryRecursiveMachine.runStep_pack
  · exact BinaryOddCallbacks.zero_input c U
  · rintro ⟨c',U'⟩
    exact BinaryOddCallbacks.expand_input (input c U) c' U'
  · exact BinaryOddCallbacks.combine_input (input c U)

theorem iterate_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (j : ℕ) :
    step^[j] (initial (input c U)) =
      BinaryRecursiveMachine.pack (argCode (n := n)) (maskCode (n := n)) (joinCode (n := n)) (input c U)
        ((BinaryRecursiveEval.step ∅ BinaryOddRecursion.expand BinaryOddRecursion.combine)^[j]
          ([Command.call U.card (c,U)], [])) := by
  induction j with
  | zero => exact initial_input c U
  | succ j ih => rw [Function.iterate_succ_apply', ih, step_pack, Function.iterate_succ_apply']

theorem input_dimension (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) : n ≤ (input c U).length := by
  have h := RationalMatrix.dimension_bound (fun i j => (c i j : ℚ))
  simp only [input, BinaryTerminalCutMachine.input, pairBits_length]
  omega

theorem input_mass_bound (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    mass c ≤ 2 ^ (2*n + (input c U).length) := by
  let L := (input c U).length
  have hheight : ∀ i j, c i j ≤ 2 ^ L := by
    intro i j
    have h := (RationalMatrix.input_height (fun i j => (c i j : ℚ)) i j).1
    have hm : (RationalMatrix.encode (fun i j => (c i j : ℚ))).length ≤ L := by
      simp only [L, input, BinaryTerminalCutMachine.input, pairBits_length]
      omega
    have hc : c i j ≤ 2^(RationalMatrix.encode (fun i j => (c i j : ℚ))).length := by
      simpa using h
    exact hc.trans (Nat.pow_le_pow_right (by decide) hm)
  have hsum : mass c ≤ n*n*2^L := by
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2^L :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hheight i j))
      _ = _ := by simp; ring
  have hn : n ≤ 2^n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  calc
    _ ≤ n*n*2^L := hsum
    _ ≤ 2^n*2^n*2^L := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

theorem matrix_length (c : Fin n → Fin n → ℕ) (U : Finset (Fin n))
    (d : Fin n → Fin n → ℕ) (hd : mass d ≤ mass c) :
    (RationalMatrix.encode (fun i j => (d i j : ℚ))).length ≤ 100*((input c U).length+1)^3 := by
  let L := (input c U).length
  have hn : n ≤ L := input_dimension c U
  have hm := input_mass_bound c U
  have hh : ∀ i j, RationalHeight.Height (d i j : ℚ) (2*n+L) := by
    intro i j
    constructor
    · have h := (MaterializedOddMincut.entry_le_mass d i j).trans (hd.trans hm)
      simpa using h
    · simpa using Nat.one_le_two_pow (n := 2*n+L)
  have he := RationalMatrix.encode_height (fun i j => (d i j : ℚ)) hh
  have hmono : n * (2 * (n * (6 * (2*n+L) + 14)) + 2) ≤
      L * (2 * (L * (6 * (2*L+L) + 14)) + 2) := by gcongr
  change _ ≤ 100*(L+1)^3
  nlinarith [he.trans hmono]

theorem arg_length (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a : Arg n)
    (ha : BinaryOddRecursion.ArgGood (mass c) a) :
    (argCode a).length ≤ 500*((input c U).length+1)^3 := by
  have hm := matrix_length c U a.1 ha
  have hn := input_dimension c U
  have hp := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) ((input c U).length+1)
  conv_lhs => simp only [argCode, BinaryTerminalCutMachine.input, pairBits_length, BinaryGraphMask.maskCode_length]
  omega

theorem join_length (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a : Join n)
    (ha : BinaryOddRecursion.JoinGood (mass c) a) :
    (joinCode a).length ≤ 500*((input c U).length+1)^3 := by
  have hm := matrix_length c U a.1 ha
  have hn := input_dimension c U
  have hr := BinaryResidualIteration.vertexCode_length a.2.2.1
  have hq := BinaryResidualIteration.vertexCode_length a.2.2.2
  simp only [BinaryResidualTable.vertexCode] at hr hq
  have hp := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) ((input c U).length+1)
  simp only [joinCode, pairBits_length, BinaryGraphMask.maskCode_length]
  omega

theorem command_length (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (a : Command (Arg n) (Join n))
    (ha : CommandGood n (BinaryOddRecursion.ArgGood (mass c)) (BinaryOddRecursion.JoinGood (mass c)) a) :
    (BinaryRecursiveMachine.commandCode argCode joinCode a).length ≤ 600*((input c U).length+1)^3 := by
  have hn := input_dimension c U
  have hp := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) ((input c U).length+1)
  cases a with
  | call k a =>
      have he := arg_length c U a ha.2
      have hk := ha.1
      simp only [BinaryRecursiveMachine.commandCode, pairBits_length, List.length_nil, List.length_replicate]
      omega
  | join a =>
      have he := join_length c U a ha
      simp only [BinaryRecursiveMachine.commandCode, pairBits_length, List.length_cons, List.length_nil]
      omega

noncomputable def storagePoly : Polynomial ℕ := 100000 * (Polynomial.X + 1)^4

theorem iterate_length_bound (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (j : ℕ) (hj : j ≤ 3*n) :
    (step^[j] (initial (input c U))).length ≤ storagePoly.eval (input c U).length := by
  let L := (input c U).length
  let s := (BinaryRecursiveEval.step ∅ BinaryOddRecursion.expand BinaryOddRecursion.combine)^[j]
    ([Command.call U.card (c,U)], [])
  let B := 600*(L+1)^3
  have hn : n ≤ L := input_dimension c U
  have hs := BinaryOddRecursion.states_good c U j
  have hl : s.1.length+s.2.length ≤ 1+2*j := by
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero] using
      BinaryRecursiveEval.iterate_length (∅ : Finset (Fin n)) BinaryOddRecursion.expand BinaryOddRecursion.combine
        ([Command.call U.card (c,U)], []) j
  have hc := WordList.encode_le_bound (s.1.map (BinaryRecursiveMachine.commandCode argCode joinCode)) B (by
    intro w hw
    obtain ⟨cmd,hcmd,rfl⟩ := List.mem_map.mp hw
    exact command_length c U cmd (hs.1 cmd hcmd))
  have hv := WordList.encode_le_bound (s.2.map maskCode) B (by
    intro w hw
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp hw
    rw [BinaryGraphMask.maskCode_length]
    dsimp [B]
    have hp := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (L+1)
    omega)
  simp only [List.length_map] at hc hv
  have hlen : s.1.length+s.2.length ≤ 1+6*L := by omega
  rw [iterate_input]
  simp only [BinaryRecursiveMachine.pack, BinaryRecursiveMachine.stateCode, pairBits_length,
    storagePoly, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change 2*L+1+(2*(WordList.encode (s.1.map (BinaryRecursiveMachine.commandCode argCode joinCode))).length+1+
    (WordList.encode (s.2.map maskCode)).length) ≤ 100000*(L+1)^4
  have ht : 2*(WordList.encode (s.1.map (BinaryRecursiveMachine.commandCode argCode joinCode))).length +
      (WordList.encode (s.2.map maskCode)).length ≤ 2*(1+6*L)*(2*B+2) := by
    calc
      _ ≤ 2*(s.1.length*(2*B+2)) + s.2.length*(2*B+2) := Nat.add_le_add (Nat.mul_le_mul_left _ hc) hv
      _ ≤ 2*(s.1.length+s.2.length)*(2*B+2) := by nlinarith
      _ ≤ 2*(1+6*L)*(2*B+2) := by gcongr
  have hp3 := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (L+1)
  have hp4 := Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) (L+1)
  have h1 : 1+6*L ≤ 6*(L+1) := by omega
  have h2 : 2*B+2 ≤ 1202*(L+1)^3 := by dsimp [B]; omega
  have hprod : 2*(1+6*L)*(2*B+2) ≤ 14424*(L+1)^4 := by
    calc
      _ ≤ (2*(6*(L+1)))*(1202*(L+1)^3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = _ := by ring
  have ht' := ht.trans hprod
  omega

noncomputable def widthCounter : PolynomialCounter storagePoly := PolynomialCounter.choose storagePoly
noncomputable def prepared (x : Word) : Word := pairBits (ruler x, pairBits (widthCounter.word x, initial x))
noncomputable def prepared_computes : PolyComputes prepared :=
  ruler_computes.pair (widthCounter.computes.pair initial_computes)
noncomputable def finalState : Word → Word := BoundedIteration.run step ∘ prepared
noncomputable def finalState_computes : PolyComputes finalState :=
  prepared_computes.comp (BoundedIteration.run_computes step_computes)
noncomputable def run : Word → Word := WordList.head ∘ discardPrefix ∘ discardPrefix ∘ finalState
noncomputable def run_computes : PolyComputes run :=
  ((finalState_computes.comp discardPrefix_computes).comp discardPrefix_computes).comp WordList.head_computes

theorem finalState_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n))
    (he : Even U.card) (hU : 2 ≤ U.card) :
    finalState (input c U) = BinaryRecursiveMachine.pack (argCode (n := n)) (maskCode (n := n)) (joinCode (n := n))
      (input c U) ([], [BinaryOddMincut.oddCut c U]) := by
  unfold finalState
  simp only [Function.comp_apply, prepared, ruler_input]
  rw [BoundedIteration.run_eq]
  · rw [List.length_replicate, iterate_input, BinaryOddRecursion.run_exact c U he hU]
  · intro j hj
    rw [widthCounter.word_length]
    exact iterate_length_bound c U j (by simpa only [List.length_replicate] using hj)

theorem run_input (c : Fin n → Fin n → ℕ) (U : Finset (Fin n))
    (he : Even U.card) (hU : 2 ≤ U.card) :
    run (input c U) = maskCode (BinaryOddMincut.oddCut c U) := by
  rw [run, Function.comp_apply, Function.comp_apply, Function.comp_apply, finalState_input c U he hU]
  simp only [BinaryRecursiveMachine.pack, BinaryRecursiveMachine.stateCode, discardPrefix_pairBits,
    List.map_cons, List.map_nil, WordList.encode, WordList.head_cons]

end UnifiedPSD.BinaryOddMachine
