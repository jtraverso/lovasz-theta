import BinaryGraphMask
import BinaryWordLists
import Mathlib.Data.Finset.Sort

/-! # Polynomial constructors and ordered enumeration for finite vertex masks -/

namespace UnifiedPSD.BinaryFiniteMasks

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] WordList.mapWith WordList.Indices.run BinaryWordLists.flatMapWith

noncomputable def empty (x : Word) : Word := mapWith (fun _ => [false]) (pairBits ([],x))
noncomputable def empty_computes : PolyComputes empty :=
  ((const_computes []).pair id_computes).comp (mapWith_computes (const_computes [false]))

theorem empty_input {n : ℕ} (S : Finset (Fin n)) : empty (maskCode S) = maskCode (∅ : Finset (Fin n)) := by
  simp only [empty,maskCode,mapWith_ofFn,Finset.notMem_empty,decide_false]

noncomputable def singleton (x : Word) : Word :=
  mapWith (fun y => [wordEq y]) (pairBits (discardPrefix x,Indices.run (extractPrefix x)))
noncomputable def singleton_computes : PolyComputes singleton :=
  (discardPrefix_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (mapWith_computes wordEq_computes)

theorem singleton_input {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    singleton (pairBits (maskCode S,v.val.bits)) = maskCode {v} := by
  simp only [singleton,extractPrefix_pairBits,discardPrefix_pairBits,maskCode,
    indices_ofFn,mapWith_ofFn,wordEq_pair,bits_eq_iff,Finset.mem_singleton]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [eq_comm]

noncomputable def unionFlag (x : Word) : Bool :=
  member (pairBits (extractPrefix (extractPrefix x),discardPrefix x)) ||
    member (pairBits (discardPrefix (extractPrefix x),discardPrefix x))
noncomputable def unionFlag_computes : PolyComputes (fun x => [unionFlag x]) :=
  or_computes
    (((extractPrefix_computes.comp extractPrefix_computes).pair discardPrefix_computes).comp member_computes)
    (((extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes).comp member_computes)

noncomputable def union (x : Word) : Word :=
  mapWith (fun y => [unionFlag y]) (pairBits (x,Indices.run (extractPrefix x)))
noncomputable def union_computes : PolyComputes union :=
  (id_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (mapWith_computes unionFlag_computes)

theorem union_input {n : ℕ} (S T : Finset (Fin n)) :
    union (pairBits (maskCode S,maskCode T)) = maskCode (S ∪ T) := by
  simp only [union,extractPrefix_pairBits,maskCode,indices_ofFn,mapWith_ofFn]
  change encode (List.ofFn (fun v : Fin n => [unionFlag
    (pairBits (pairBits (maskCode S,maskCode T),v.val.bits))])) = _
  simp only [unionFlag,extractPrefix_pairBits,discardPrefix_pairBits,member_maskCode,
    ← Bool.decide_or,Finset.mem_union]

noncomputable def selectedIndex (x : Word) : Word :=
  if member x then cons (discardPrefix x) [] else []
noncomputable def selectedIndex_computes : PolyComputes selectedIndex :=
  member_computes.cond (cons_computes discardPrefix_computes (const_computes [])) (const_computes [])

noncomputable def indices (x : Word) : Word :=
  BinaryWordLists.flatMapWith selectedIndex (pairBits (x,Indices.run x))
noncomputable def indices_computes : PolyComputes indices :=
  (id_computes.pair Indices.run_computes).comp
    (BinaryWordLists.flatMapWith_computes selectedIndex_computes)

theorem filtered_finRange {n : ℕ} (S : Finset (Fin n)) :
    (List.finRange n).filter (fun v => decide (v ∈ S)) = S.sort := by
  apply List.SortedLT.eq_of_mem_iff
  · exact ((List.sortedLT_finRange n).pairwise.sublist (List.filter_sublist)).sortedLT
  · exact S.sortedLT_sort
  · intro v
    simp

theorem filter_flatMap {α : Type*} (p : α → Bool) (xs : List α) :
    xs.flatMap (fun a => if p a then [a] else []) = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h,ih]

theorem indices_input {n : ℕ} (S : Finset (Fin n)) :
    indices (maskCode S) = encode (S.sort.map (fun v => v.val.bits)) := by
  unfold indices
  have hi : Indices.run (maskCode S) = encode ((List.finRange n).map (fun v => v.val.bits)) := by
    rw [maskCode,indices_ofFn,List.ofFn_eq_map]
  rw [hi,← filtered_finRange S,← filter_flatMap (fun v => decide (v∈S)) (List.finRange n)]
  apply BinaryWordLists.flatMapWith_map
  intro v _
  simp only [selectedIndex,member_maskCode,discardPrefix_pairBits,decide_eq_true_eq]
  split_ifs <;> rfl

end UnifiedPSD.BinaryFiniteMasks
