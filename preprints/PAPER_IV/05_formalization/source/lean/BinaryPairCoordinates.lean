import RationalMatchingCoordinates
import BinaryWordLists
import BinaryFiniteBool
import OAI.Combinatorics.KMedianRecovery.Recovery.Pack7

/-! # The actual matching coordinate order on a polynomial bit machine

The sorted edge enumeration has no repetitions, so its existing `dedup`
coordinate list is exactly the nested scan of pairs i<j. The binary output
uses that literal order and can therefore index ellipsoid vectors directly.
-/

namespace UnifiedPSD.BinaryPairCoordinates

open OAI.BinaryMatching RationalMatchingCoordinates RationalMatchingSeparation
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool

attribute [local irreducible] WordList.mapWith WordList.Find.run
  BinaryWordLists.flatMapWith BinaryEllipsoidInitial.indices

variable {n : ℕ}

def candidate (i j : Fin n) : Option (Pair n) := if h : i<j then some ⟨(i,j),h⟩ else none

theorem candidate_mem {i j : Fin n} {e : Pair n} (h : e∈candidate i j) : e.val = (i,j) := by
  change candidate i j = some e at h
  unfold candidate at h
  split_ifs at h
  cases h
  rfl

def rowEdges (i : Fin n) : List (Pair n) := (List.finRange n).filterMap (candidate i)

theorem rowEdges_fst {i : Fin n} {e : Pair n} (h : e∈rowEdges i) : e.val.1=i := by
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp h
  exact congrArg Prod.fst (candidate_mem hj)

theorem rowEdges_nodup (i : Fin n) : (rowEdges i).Nodup := by
  apply List.Nodup.filterMap ?_ (List.nodup_finRange n)
  intro j k e hj hk
  have hj' := congrArg Prod.snd (candidate_mem hj)
  have hk' := congrArg Prod.snd (candidate_mem hk)
  exact hj'.symm.trans hk'

theorem edgeList_nodup (n : ℕ) : (edgeList n).Nodup := by
  change ((List.finRange n).flatMap rowEdges).Nodup
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => rowEdges_nodup i,?_⟩
  apply (List.nodup_finRange n).imp
  intro i j hij e hei hej
  exact hij ((rowEdges_fst hei).symm.trans (rowEdges_fst hej))

theorem coordinateList_eq_edgeList (n : ℕ) : coordinateList n = edgeList n :=
  (edgeList_nodup n).dedup

def code (e : Pair n) : Word := pairBits (e.val.1.val.bits,e.val.2.val.bits)

theorem code_injective : Function.Injective (code (n:=n)) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · have hh := congrArg (fun x => value (extractPrefix x)) h
    simpa only [code,extractPrefix_pairBits,value_bits] using hh
  · have hh := congrArg (fun x => value (discardPrefix x)) h
    simpa only [code,discardPrefix_pairBits,value_bits] using hh

/-- An entry scan item is pair(pair(vertex ruler, i), j). -/
def pairWord (x : Word) : Word := pairBits (discardPrefix (extractPrefix x),discardPrefix x)
noncomputable def pairWord_computes : PolyComputes pairWord :=
  (extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes

def active (x : Word) : Bool :=
  !decide (value (discardPrefix x) ≤ value (discardPrefix (extractPrefix x)))
noncomputable def active_computes : PolyComputes (fun x => [active x]) :=
  not_computes (NatOps.le discardPrefix_computes
    (extractPrefix_computes.comp discardPrefix_computes))

noncomputable def entry (x : Word) : Word :=
  if active x then WordList.cons (pairWord x) [] else []
noncomputable def entry_computes : PolyComputes entry :=
  active_computes.cond (WordList.cons_computes pairWord_computes (const_computes []))
    (const_computes [])

theorem entry_input (u : Word) (i j : Fin n) :
    entry (pairBits (pairBits (u,i.val.bits),j.val.bits)) =
      WordList.encode (((candidate i j).toList).map code) := by
  simp only [entry,active,pairWord,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,
    ←decide_not,not_le,decide_eq_true_eq,candidate,Fin.lt_def]
  split_ifs <;> simp only [Option.toList_some,Option.toList_none,List.map_cons,List.map_nil,
    WordList.encode,code]

noncomputable def row (x : Word) : Word :=
  BinaryWordLists.flatMapWith entry (pairBits (x,BinaryEllipsoidInitial.indices (extractPrefix x)))
noncomputable def row_computes : PolyComputes row :=
  (id_computes.pair (extractPrefix_computes.comp BinaryEllipsoidInitial.indices_computes)).comp
    (BinaryWordLists.flatMapWith_computes entry_computes)

theorem row_input (i : Fin n) :
    row (pairBits (List.replicate n true,i.val.bits)) = WordList.encode ((rowEdges i).map code) := by
  simp only [row,extractPrefix_pairBits,BinaryEllipsoidInitial.indices_replicate,List.ofFn_eq_map]
  rw [BinaryWordLists.flatMapWith_map entry (pairBits (List.replicate n true,i.val.bits))
    (List.finRange n) (fun j => j.val.bits) code (fun j => (candidate i j).toList)
    (fun j _ => entry_input _ i j)]
  rw [←List.filterMap_eq_flatMap_toList]
  rfl

noncomputable def run (x : Word) : Word :=
  BinaryWordLists.flatMapWith row (pairBits (x,BinaryEllipsoidInitial.indices x))
noncomputable def run_computes : PolyComputes run :=
  (id_computes.pair BinaryEllipsoidInitial.indices_computes).comp
    (BinaryWordLists.flatMapWith_computes row_computes)

theorem run_input (n : ℕ) :
    run (List.replicate n true) = WordList.encode ((coordinateList n).map code) := by
  simp only [run,BinaryEllipsoidInitial.indices_replicate,List.ofFn_eq_map]
  rw [BinaryWordLists.flatMapWith_map row (List.replicate n true) (List.finRange n)
    (fun i => i.val.bits) code rowEdges (fun i _ => row_input i)]
  rw [coordinateList_eq_edgeList]
  rfl

theorem ofFn_coordinateEquiv (n : ℕ) : List.ofFn (coordinateEquiv n) = coordinateList n :=
  List.ofFn_get _

theorem run_ofFn (n : ℕ) : run (List.replicate n true) =
    WordList.encode (List.ofFn (fun i : Fin (dimension n) => code (coordinateEquiv n i))) := by
  rw [run_input,←ofFn_coordinateEquiv,List.map_ofFn]
  rfl

end UnifiedPSD.BinaryPairCoordinates
