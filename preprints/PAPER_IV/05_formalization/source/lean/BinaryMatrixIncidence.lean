import BinaryMatrixTransform
import BinaryFiniteMasks
import OAI.Combinatorics.KMedianRecovery.Encoding.Words

/-! # Binary row support and diagonal completion of incidence matrices

These operations scan stored rows and entries. Their machines are total
on words and their contracts apply to arbitrary finite rational matrices.
-/

namespace UnifiedPSD.BinaryMatrixIncidence
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] WordList.mapWith WordList.Find.run BinaryMatrixTransform.run

noncomputable def occupied (x : Word) : Bool :=
  decide ((1 : ℚ) ≤ BinaryRational.decode (discardPrefix x))
noncomputable def occupied_computes : PolyComputes (fun x => [occupied x]) := by
  have h := ((RatOps.const 1).pair (RatOps.ofWords discardPrefix_computes)).comp
    BinaryRational.leWords_computes
  simpa only [occupied,Function.comp_def,BinaryRational.leWords_pair] using h

noncomputable def rowFlag (x : Word) : Bool := any occupied (pairBits ([],discardPrefix x))
noncomputable def rowFlag_computes : PolyComputes (fun x => [rowFlag x]) :=
  ((const_computes []).pair discardPrefix_computes).comp (any_computes occupied_computes)

noncomputable def support (x : Word) : Word :=
  mapWith (fun y => [rowFlag y]) (pairBits ([],x))
noncomputable def support_computes : PolyComputes support :=
  ((const_computes []).pair id_computes).comp (mapWith_computes rowFlag_computes)

open Classical in
theorem support_input {n : ℕ} (A : Fin n → Fin n → ℚ) :
    support (RationalMatrix.encode A) = maskCode
      (Finset.univ.filter (fun i => ∃ j,1 ≤ A i j)) := by
  simp only [support,RationalMatrix.encode,mapWith_ofFn,maskCode]
  congr 1
  apply congrArg List.ofFn
  funext i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [rowFlag,discardPrefix_pairBits,RationalMatrix.rowEncode_eq,any_encode,
    List.any_eq_true,List.mem_ofFn,occupied,
    Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,hj⟩
    exact ⟨j,by simpa only [BinaryRational.decode_encode] using hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,⟨j,rfl⟩,by simpa only [BinaryRational.decode_encode] using hj⟩

def diagonal (x : Word) : Bool :=
  wordEq (pairBits (BinaryMatrixTransform.row x,BinaryMatrixTransform.col x))
noncomputable def diagonal_computes : PolyComputes (fun x => [diagonal x]) :=
  (BinaryMatrixTransform.row_computes.pair BinaryMatrixTransform.col_computes).comp wordEq_computes
noncomputable def entry (x : Word) : Word :=
  if diagonal x then BinaryRational.encode 1 else BinaryMatrixTransform.entry x
noncomputable def entry_computes : PolyComputes entry :=
  diagonal_computes.cond (RatOps.const 1) BinaryMatrixTransform.entry_computes
noncomputable def complete (x : Word) : Word :=
  BinaryMatrixTransform.run entry (pairBits ([],x))
noncomputable def complete_computes : PolyComputes complete :=
  ((const_computes []).pair id_computes).comp (BinaryMatrixTransform.run_computes entry_computes)

theorem complete_input {n : ℕ} (A : Fin n → Fin n → ℚ) :
    complete (RationalMatrix.encode A) =
      RationalMatrix.encode (fun i j => if i=j then 1 else A i j) := by
  apply BinaryMatrixTransform.run_pack
  intro i j
  have hd : diagonal (BinaryMatrixTransform.callback [] A i j) = decide (i=j) := by
    simp only [diagonal,BinaryMatrixTransform.callback,BinaryMatrixTransform.row,
      BinaryMatrixTransform.col,extractPrefix_pairBits,discardPrefix_pairBits,wordEq_pair,bits_eq_iff]
  rw [entry,hd,BinaryMatrixTransform.entry_callback]
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

end UnifiedPSD.BinaryMatrixIncidence
