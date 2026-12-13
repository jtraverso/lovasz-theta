import BinaryFiniteMasks
import BinaryWordProduct
import BinaryWordFilter
import ConcreteBookState

/-! # Polynomial enumeration of the existing selected-book candidates

Only zero, one, or two leaves and the four hub choices are enumerated.
The encoded order agrees with `ConcreteBookState.candidateList`.
-/

namespace UnifiedPSD.BinaryBookCandidates
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] WordList.mapWith BinaryFiniteMasks.indices
  BinaryWordProduct.run BinaryWordFilter.run

noncomputable def singles (x : Word) : Word :=
  mapWith BinaryFiniteMasks.singleton (pairBits (x,BinaryFiniteMasks.indices x))
noncomputable def singles_computes : PolyComputes singles :=
  (id_computes.pair BinaryFiniteMasks.indices_computes).comp
    (mapWith_computes BinaryFiniteMasks.singleton_computes)

theorem singles_input {n : ℕ} (L : Finset (Fin n)) :
    singles (maskCode L) = encode ((L.sort.map (fun v => ({v} : Finset (Fin n)))).map maskCode) := by
  rw [singles,BinaryFiniteMasks.indices_input,mapWith_encode,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  exact BinaryFiniteMasks.singleton_input L v

noncomputable def pairMask (x : Word) : Word := BinaryFiniteMasks.union (pairBits
  (BinaryFiniteMasks.singleton (pairBits (extractPrefix x,extractPrefix (discardPrefix x))),
   BinaryFiniteMasks.singleton (pairBits (extractPrefix x,discardPrefix (discardPrefix x)))))
noncomputable def pairMask_computes : PolyComputes pairMask :=
  (((extractPrefix_computes.pair (discardPrefix_computes.comp extractPrefix_computes)).comp
      BinaryFiniteMasks.singleton_computes).pair
    ((extractPrefix_computes.pair (discardPrefix_computes.comp discardPrefix_computes)).comp
      BinaryFiniteMasks.singleton_computes)).comp BinaryFiniteMasks.union_computes

theorem pairMask_input {n : ℕ} (L : Finset (Fin n)) (u v : Fin n) :
    pairMask (pairBits (maskCode L,pairBits (u.val.bits,v.val.bits))) = maskCode {u,v} := by
  simp only [pairMask,extractPrefix_pairBits,discardPrefix_pairBits,
    BinaryFiniteMasks.singleton_input,BinaryFiniteMasks.union_input,Finset.singleton_union]

noncomputable def pairs (x : Word) : Word := mapWith pairMask
  (pairBits (x,BinaryWordProduct.run (pairBits (BinaryFiniteMasks.indices x,BinaryFiniteMasks.indices x))))
noncomputable def pairs_computes : PolyComputes pairs :=
  (id_computes.pair ((BinaryFiniteMasks.indices_computes.pair BinaryFiniteMasks.indices_computes).comp
    BinaryWordProduct.run_computes)).comp (mapWith_computes pairMask_computes)

theorem pairs_input {n : ℕ} (L : Finset (Fin n)) :
    pairs (maskCode L) = encode ((L.sort.flatMap (fun u => L.sort.map
      (fun v => ({u,v} : Finset (Fin n))))).map maskCode) := by
  rw [pairs,BinaryFiniteMasks.indices_input,BinaryWordProduct.run_map,mapWith_encode,List.map_map]
  simp only [List.map_flatMap,List.map_map,Function.comp_def,pairMask_input]

noncomputable def leaves (x : Word) : Word :=
  cons (BinaryFiniteMasks.empty x) (singles x ++ pairs x)
noncomputable def leaves_computes : PolyComputes leaves :=
  cons_computes BinaryFiniteMasks.empty_computes (singles_computes.append pairs_computes)

theorem leaves_input {n : ℕ} (L : Finset (Fin n)) :
    leaves (maskCode L) = encode ((ConcreteBookState.leafChoices L).map maskCode) := by
  rw [leaves,BinaryFiniteMasks.empty_input,singles_input,pairs_input]
  simp only [ConcreteBookState.leafChoices,List.map_append,List.map_cons,
    List.singleton_append,encode,BinaryWordLists.encode_append]
  simp only [cons,pairBits,List.cons_append,List.append_assoc]

def input {n : ℕ} (B : Finset (Fin n)) (a b p : Fin n) (t : Bool) : Word :=
  pairBits (maskCode B,pairBits (pairBits (a.val.bits,b.val.bits),pairBits (p.val.bits,[t])))

def block : Word → Word := extractPrefix
def hubs : Word → Word := extractPrefix ∘ discardPrefix
def first : Word → Word := extractPrefix ∘ hubs
def second : Word → Word := discardPrefix ∘ hubs
def parent : Word → Word := extractPrefix ∘ discardPrefix ∘ discardPrefix
def state : Word → Word := discardPrefix ∘ discardPrefix ∘ discardPrefix
noncomputable def block_computes : PolyComputes block := extractPrefix_computes
noncomputable def hubs_computes : PolyComputes hubs := discardPrefix_computes.comp extractPrefix_computes
noncomputable def first_computes : PolyComputes first := hubs_computes.comp extractPrefix_computes
noncomputable def second_computes : PolyComputes second := hubs_computes.comp discardPrefix_computes
noncomputable def parent_computes : PolyComputes parent :=
  (discardPrefix_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def state_computes : PolyComputes state :=
  (discardPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes

noncomputable def leafMask (x : Word) : Word :=
  erase (pairBits (erase (pairBits (block x,first x)),second x))
noncomputable def leafMask_computes : PolyComputes leafMask :=
  (((block_computes.pair first_computes).comp erase_computes).pair second_computes).comp erase_computes

theorem leafMask_input {n : ℕ} (B : Finset (Fin n)) (a b p : Fin n) (t : Bool) :
    leafMask (input B a b p t) = maskCode (B \ {a,b}) := by
  simp only [leafMask,block,first,second,hubs,input,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,erase_input]
  congr 1
  ext v
  simp only [Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  tauto

noncomputable def hubMask (secondHub : Bool) (x : Word) : Word :=
  BinaryFiniteMasks.singleton (pairBits (block x,if secondHub then second x else first x))
noncomputable def hubMask_computes (secondHub : Bool) : PolyComputes (hubMask secondHub) := by
  cases secondHub
  · exact (block_computes.pair first_computes).comp BinaryFiniteMasks.singleton_computes
  · exact (block_computes.pair second_computes).comp BinaryFiniteMasks.singleton_computes

theorem hubMask_input {n : ℕ} (secondHub : Bool) (B : Finset (Fin n)) (a b p : Fin n) (t : Bool) :
    hubMask secondHub (input B a b p t) = maskCode ({if secondHub then b else a} : Finset (Fin n)) := by
  cases secondHub <;> simp only [hubMask,block,first,second,hubs,input,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,Bool.false_eq_true,ite_true,ite_false,
    BinaryFiniteMasks.singleton_input]

noncomputable def hubChoices (x : Word) : Word := cons (BinaryFiniteMasks.empty (block x))
  (cons (hubMask false x) (cons (hubMask true x)
    (cons (BinaryFiniteMasks.union (pairBits (hubMask false x,hubMask true x))) [])))
noncomputable def hubChoices_computes : PolyComputes hubChoices :=
  cons_computes (block_computes.comp BinaryFiniteMasks.empty_computes)
    (cons_computes (hubMask_computes false) (cons_computes (hubMask_computes true)
      (cons_computes (((hubMask_computes false).pair (hubMask_computes true)).comp
        BinaryFiniteMasks.union_computes) (const_computes []))))

theorem hubChoices_input {n : ℕ} (B : Finset (Fin n)) (a b p : Fin n) (t : Bool) :
    hubChoices (input B a b p t) = encode (([∅,{a},{b},{a,b}] : List (Finset (Fin n))).map maskCode) := by
  simp only [hubChoices,block,input,extractPrefix_pairBits,BinaryFiniteMasks.empty_input]
  change cons (maskCode (∅ : Finset (Fin n))) (cons (hubMask false (input B a b p t))
    (cons (hubMask true (input B a b p t)) (cons (BinaryFiniteMasks.union
      (pairBits (hubMask false (input B a b p t),hubMask true (input B a b p t)))) []))) = _
  simp only [hubMask_input,Bool.false_eq_true,ite_true,ite_false,BinaryFiniteMasks.union_input,
    Finset.singleton_union,List.map_cons,List.map_nil,encode]

noncomputable def parentMask (x : Word) : Word := if decodeBit (state x) then
  BinaryFiniteMasks.singleton (pairBits (block x,parent x)) else BinaryFiniteMasks.empty (block x)
noncomputable def parentMask_computes : PolyComputes parentMask :=
  (readBit_computes state_computes).cond
    ((block_computes.pair parent_computes).comp BinaryFiniteMasks.singleton_computes)
    (block_computes.comp BinaryFiniteMasks.empty_computes)

theorem parentMask_input {n : ℕ} (B : Finset (Fin n)) (a b p : Fin n) (t : Bool) :
    parentMask (input B a b p t) = maskCode (BookStateCandidates.parentSet p t) := by
  cases t <;> simp only [parentMask,state,block,parent,input,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,decodeBit_single,Bool.false_eq_true,ite_true,ite_false,
    BinaryFiniteMasks.singleton_input,BinaryFiniteMasks.empty_input,BookStateCandidates.parentSet]

noncomputable def combine (x : Word) : Word := BinaryFiniteMasks.union
  (pairBits (BinaryFiniteMasks.union (discardPrefix x),parentMask (extractPrefix x)))
noncomputable def combine_computes : PolyComputes combine :=
  ((discardPrefix_computes.comp BinaryFiniteMasks.union_computes).pair
    (extractPrefix_computes.comp parentMask_computes)).comp BinaryFiniteMasks.union_computes

theorem combine_input {n : ℕ} (B H T : Finset (Fin n)) (a b p : Fin n) (t : Bool) :
    combine (pairBits (input B a b p t,pairBits (maskCode H,maskCode T))) =
      maskCode (H ∪ T ∪ BookStateCandidates.parentSet p t) := by
  simp only [combine,extractPrefix_pairBits,discardPrefix_pairBits,
    BinaryFiniteMasks.union_input,parentMask_input]

noncomputable def expanded (x : Word) : Word := mapWith combine (pairBits (x,
  BinaryWordProduct.run (pairBits (hubChoices x,leaves (leafMask x)))))
noncomputable def expanded_computes : PolyComputes expanded :=
  (id_computes.pair ((hubChoices_computes.pair (leafMask_computes.comp leaves_computes)).comp
    BinaryWordProduct.run_computes)).comp (mapWith_computes combine_computes)

theorem expanded_input {n : ℕ} (B : Finset (Fin n)) (a b p : Fin n) (t : Bool) :
    expanded (input B a b p t) = encode (([∅,{a},{b},{a,b}].flatMap (fun H =>
      (ConcreteBookState.leafChoices (B \ {a,b})).map
        (fun T => H ∪ T ∪ BookStateCandidates.parentSet p t))).map maskCode) := by
  rw [expanded,hubChoices_input,leafMask_input,leaves_input,BinaryWordProduct.run_map,
    mapWith_encode,List.map_map]
  simp only [List.map_flatMap,List.map_map,Function.comp_def,combine_input]

noncomputable def keep (x : Word) : Bool := wordEq (pairBits
  ([member (pairBits (discardPrefix x,parent (extractPrefix x)))],state (extractPrefix x)))
noncomputable def keep_computes : PolyComputes (fun x => [keep x]) :=
  (((discardPrefix_computes.pair (extractPrefix_computes.comp parent_computes)).comp
    member_computes).pair (extractPrefix_computes.comp state_computes)).comp wordEq_computes

theorem keep_input {n : ℕ} (B S : Finset (Fin n)) (a b p : Fin n) (t : Bool) :
    keep (pairBits (input B a b p t,maskCode S)) = decide (decide (p ∈ S) = t) := by
  simp only [keep,parent,state,input,Function.comp_apply,extractPrefix_pairBits,
    discardPrefix_pairBits,member_maskCode,wordEq_pair,List.cons.injEq,and_true]

noncomputable def run (x : Word) : Word := BinaryWordFilter.run keep (pairBits (x,expanded x))
noncomputable def run_computes : PolyComputes run :=
  (id_computes.pair expanded_computes).comp (BinaryWordFilter.run_computes keep_computes)

theorem run_input {n : ℕ} (B : Finset (Fin n)) (a b p : Fin n) (t : Bool) :
    run (input B a b p t) = encode ((ConcreteBookState.candidateList a b (B \ {a,b}) p t).map maskCode) := by
  rw [run,expanded_input]
  exact BinaryWordFilter.run_map keep (input B a b p t) maskCode
    (fun S => decide (decide (p ∈ S) = t)) _ (fun S _ => keep_input B S a b p t)

end UnifiedPSD.BinaryBookCandidates
