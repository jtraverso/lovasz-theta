import BinaryGraphMask
import BinaryWordLists
import BinaryOddMincut
import OAI.Combinatorics.KMedianRecovery.Branching.CopyComputes

/-! # Polynomial binary subset operations for odd-cut contraction

All operations retain the ambient vertex dimension. Contraction and lifting
work for every representative, including one inside the contracted region;
separation assumptions enter only the later correctness theorem for cuts.
-/

namespace UnifiedPSD.BinaryGraphMaskOps

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open OAI.MetricKMedianRecovery.BitMachine.UnaryResources
open BinaryFiniteBool BinaryGraphMask
open OAI.BinaryMatching.CutAlgebra OAI.BinaryMatching.OddCutParity

attribute [local irreducible] WordList.mapWith WordList.Find.run WordList.Lookup.run
  WordList.Indices.run BinaryWordLists.flatten

variable {n : ℕ}

noncomputable def complement (x : Word) : Word :=
  mapWith (fun y => [!member y]) (pairBits (x,Indices.run x))
noncomputable def complement_computes : PolyComputes complement :=
  (id_computes.pair Indices.run_computes).comp
    (mapWith_computes (not_computes member_computes))

@[simp] theorem complement_input (S : Finset (Fin n)) :
    complement (maskCode S) = maskCode Sᶜ := by
  simp only [complement,maskCode,indices_ofFn,mapWith_ofFn]
  change WordList.encode (List.ofFn (fun v : Fin n => [!member (pairBits (maskCode S,v.val.bits))])) = _
  simp only [member_maskCode,← decide_not,Finset.mem_compl]

noncomputable def intersectionFlag (x : Word) : Bool :=
  member (pairBits (extractPrefix (extractPrefix x),discardPrefix x)) &&
    member (pairBits (discardPrefix (extractPrefix x),discardPrefix x))
noncomputable def intersectionFlag_computes : PolyComputes (fun x => [intersectionFlag x]) :=
  and_computes
    (((extractPrefix_computes.comp extractPrefix_computes).pair discardPrefix_computes).comp member_computes)
    (((extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes).comp member_computes)

noncomputable def intersection (x : Word) : Word :=
  mapWith (fun y => [intersectionFlag y]) (pairBits (x,Indices.run (extractPrefix x)))
noncomputable def intersection_computes : PolyComputes intersection :=
  (id_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (mapWith_computes intersectionFlag_computes)

@[simp] theorem intersection_input (S T : Finset (Fin n)) :
    intersection (pairBits (maskCode S,maskCode T)) = maskCode (S∩T) := by
  simp only [intersection,extractPrefix_pairBits,maskCode,indices_ofFn,mapWith_ofFn]
  change WordList.encode (List.ofFn (fun v : Fin n =>
    [intersectionFlag (pairBits (pairBits (maskCode S,maskCode T),v.val.bits))])) = _
  simp only [intersectionFlag,extractPrefix_pairBits,discardPrefix_pairBits,member_maskCode,
    ← Bool.decide_and,Finset.mem_inter]

/-- One true bit for each selected input entry, and the empty word otherwise. -/
noncomputable def cardinalEntry (x : Word) : Word :=
  if decodeBit (discardPrefix x) then [true] else []
noncomputable def cardinalEntry_computes : PolyComputes cardinalEntry :=
  (discardPrefix_computes.comp decodeBit_computes).cond (const_computes [true]) (const_computes [])

noncomputable def cardinalRuler (x : Word) : Word :=
  BinaryWordLists.flatten (mapWith cardinalEntry (pairBits ([],x)))
noncomputable def cardinalRuler_computes : PolyComputes cardinalRuler :=
  (((const_computes []).pair id_computes).comp (mapWith_computes cardinalEntry_computes)).comp
    BinaryWordLists.flatten_computes

theorem select_flatten {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.map (fun a => if p a then [true] else [])).flatten = List.replicate (xs.countP p) true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ha : p a <;> simp [ha,ih,List.replicate_succ]

theorem count_members (S : Finset (Fin n)) :
    (List.finRange n).countP (fun v => decide (v∈S)) = S.card := by
  have h := (List.nodup_finRange n).card_eq_countP (P := fun v => v∈S)
  simpa only [List.toFinset_finRange,Finset.filter_mem_eq_inter,Finset.univ_inter] using h.symm

@[simp] theorem cardinalRuler_input (S : Finset (Fin n)) :
    cardinalRuler (maskCode S) = List.replicate S.card true := by
  simp only [cardinalRuler,maskCode,mapWith_ofFn,cardinalEntry,discardPrefix_pairBits,
    decodeBit_single,decide_eq_true_eq,BinaryWordLists.flatten_encode]
  rw [List.ofFn_eq_map]
  simpa only [decide_eq_true_eq] using
    (select_flatten (List.finRange n) (fun v => decide (v∈S))).trans
      (congrArg (fun k => List.replicate k true) (count_members S))

noncomputable def cardinalBits : Word → Word := lengthBits ∘ cardinalRuler
noncomputable def cardinalBits_computes : PolyComputes cardinalBits :=
  cardinalRuler_computes.comp lengthBits_computes

@[simp] theorem cardinalBits_input (S : Finset (Fin n)) :
    cardinalBits (maskCode S) = S.card.bits := by
  simp only [cardinalBits,Function.comp_apply,cardinalRuler_input,lengthBits_eq,List.length_replicate]

noncomputable def odd (x : Word) : Bool := decodeBit ((value (cardinalBits x) % 2).bits)
noncomputable def odd_computes : PolyComputes (fun x => [odd x]) := by
  have h := readBit_computes (NatOps.mod cardinalBits_computes (const_computes (2:ℕ).bits))
  simpa only [odd,value_bits] using h

@[simp] theorem odd_input (S : Finset (Fin n)) : odd (maskCode S) = decide (Odd S.card) := by
  apply Bool.eq_iff_iff.mpr
  simp only [odd,cardinalBits_input,value_bits,decodeBit,decide_eq_true_eq,Nat.odd_iff]
  have h := Nat.mod_lt S.card (by decide : 0<2)
  omega

noncomputable def outside (x : Word) : Word :=
  Find.run (fun y => !member y) (pairBits (x,Indices.run x))
noncomputable def outside_computes : PolyComputes outside :=
  (id_computes.pair Indices.run_computes).comp (Find.run_computes (not_computes member_computes))

@[simp] theorem outside_input (S : Finset (Fin n)) :
    outside (maskCode S) = Find.optionEncode ((BinaryOddMincut.outside S).map (fun v => v.val.bits)) := by
  simp only [outside,maskCode,indices_ofFn,Find.run_encode]
  change Find.optionEncode ((List.ofFn (fun v : Fin n => v.val.bits)).find?
    (fun w => !member (pairBits (maskCode S,w)))) = _
  rw [List.ofFn_eq_map,List.find?_map]
  congr 1
  congr 1
  apply congrArg (fun f => (List.finRange n).find? f)
  funext v
  simp only [Function.comp_apply,member_maskCode,← decide_not]

/-- Input: region mask, representative index, queried vertex index. -/
noncomputable def contractVertex (x : Word) : Word :=
  if member (pairBits (extractPrefix x,discardPrefix (discardPrefix x))) then
    discardPrefix (discardPrefix x) else extractPrefix (discardPrefix x)
noncomputable def contractVertex_computes : PolyComputes contractVertex :=
  ((extractPrefix_computes.pair (discardPrefix_computes.comp discardPrefix_computes)).comp
    member_computes).cond
      (discardPrefix_computes.comp discardPrefix_computes)
      (discardPrefix_computes.comp extractPrefix_computes)

@[simp] theorem contractVertex_input (S : Finset (Fin n)) (r v : Fin n) :
    contractVertex (pairBits (maskCode S,pairBits (r.val.bits,v.val.bits))) =
      (contractMap S r v).val.bits := by
  simp only [contractVertex,extractPrefix_pairBits,discardPrefix_pairBits,member_maskCode,
    decide_eq_true_eq,contractMap]
  split_ifs <;> rfl

/-- Input: region mask, representative index, cut mask. -/
def region : Word → Word := extractPrefix
def representative : Word → Word := extractPrefix ∘ discardPrefix
def cut : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def region_computes : PolyComputes region := extractPrefix_computes
noncomputable def representative_computes : PolyComputes representative :=
  discardPrefix_computes.comp extractPrefix_computes
noncomputable def cut_computes : PolyComputes cut :=
  discardPrefix_computes.comp discardPrefix_computes

noncomputable def liftVertex (x : Word) : Word := contractVertex
  (pairBits (region (extractPrefix x),pairBits (representative (extractPrefix x),discardPrefix x)))
noncomputable def liftVertex_computes : PolyComputes liftVertex :=
  ((extractPrefix_computes.comp region_computes).pair
    ((extractPrefix_computes.comp representative_computes).pair discardPrefix_computes)).comp
      contractVertex_computes

noncomputable def liftFlag (x : Word) : Bool :=
  member (pairBits (cut (extractPrefix x),liftVertex x))
noncomputable def liftFlag_computes : PolyComputes (fun x => [liftFlag x]) :=
  ((extractPrefix_computes.comp cut_computes).pair liftVertex_computes).comp member_computes

@[simp] theorem liftFlag_input (S X : Finset (Fin n)) (r v : Fin n) :
    liftFlag (pairBits (pairBits (maskCode S,pairBits (r.val.bits,maskCode X)),v.val.bits)) =
      decide (v∈OAI.BinaryMatching.CutAlgebra.lift (contractMap S r) X) := by
  simp only [liftFlag,liftVertex,region,representative,cut,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,contractVertex_input,member_maskCode,
    OAI.BinaryMatching.CutAlgebra.lift,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def lift (x : Word) : Word :=
  mapWith (fun y => [liftFlag y]) (pairBits (x,Indices.run (region x)))
noncomputable def lift_computes : PolyComputes lift :=
  (id_computes.pair (region_computes.comp Indices.run_computes)).comp
    (mapWith_computes liftFlag_computes)

@[simp] theorem lift_input (S X : Finset (Fin n)) (r : Fin n) :
    lift (pairBits (maskCode S,pairBits (r.val.bits,maskCode X))) =
      maskCode (OAI.BinaryMatching.CutAlgebra.lift (contractMap S r) X) := by
  simp only [lift,region,extractPrefix_pairBits,maskCode,indices_ofFn,mapWith_ofFn]
  change WordList.encode (List.ofFn (fun v : Fin n => [liftFlag
    (pairBits (pairBits (maskCode S,pairBits (r.val.bits,maskCode X)),v.val.bits))])) = _
  simp only [liftFlag_input]

end UnifiedPSD.BinaryGraphMaskOps
