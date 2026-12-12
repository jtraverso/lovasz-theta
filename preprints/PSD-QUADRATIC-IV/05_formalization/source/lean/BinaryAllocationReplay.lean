import BinaryGraphMask
import MaterializedAllocationDriver

/-! # Binary replay of the explicit allocation stack

The replay machine only reads vertex masks, a vertex index, and one stored
comparison bit. It reconstructs the selected block table and the used mask.
-/

namespace UnifiedPSD.BinaryAllocationReplay
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask MaterializedAllocationDriver

attribute [local irreducible] WordList.mapWith WordList.Indices.run WordList.Lookup.run

variable {n : ℕ}

def frameCode (frame : Frame (Fin n)) : Word :=
  pairBits (maskCode frame.block,pairBits (frame.parent.val.bits,
    pairBits (maskCode frame.zeroSet,pairBits (maskCode frame.oneSet,[frame.preferOne]))))

def entryCode (entry : Finset (Fin n) × Finset (Fin n)) : Word :=
  pairBits (maskCode entry.1,maskCode entry.2)

def stateCode (state : ReplayState (Fin n)) : Word :=
  pairBits (WordList.encode (state.table.map entryCode),maskCode state.used)

noncomputable def unionPoint (x : Word) : Bool :=
  member (pairBits (extractPrefix (extractPrefix x),discardPrefix x)) ||
    member (pairBits (discardPrefix (extractPrefix x),discardPrefix x))

noncomputable def unionPoint_computes : PolyComputes (fun x => [unionPoint x]) :=
  or_computes
    (((extractPrefix_computes.comp extractPrefix_computes).pair discardPrefix_computes).comp member_computes)
    (((extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes).comp member_computes)

noncomputable def unionMasks (x : Word) : Word :=
  mapWith (fun y => [unionPoint y]) (pairBits (x,Indices.run (extractPrefix x)))

noncomputable def unionMasks_computes : PolyComputes unionMasks :=
  (id_computes.pair (extractPrefix_computes.comp Indices.run_computes)).comp
    (mapWith_computes unionPoint_computes)

theorem unionMasks_input (S T : Finset (Fin n)) :
    unionMasks (pairBits (maskCode S,maskCode T)) = maskCode (S ∪ T) := by
  simp only [unionMasks,extractPrefix_pairBits,maskCode,indices_ofFn,mapWith_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext v
  simp only [unionPoint,extractPrefix_pairBits,discardPrefix_pairBits]
  change [member (pairBits (maskCode S,v.val.bits)) ||
    member (pairBits (maskCode T,v.val.bits))] = [decide (v ∈ S ∪ T)]
  simp only [member_maskCode,← Bool.decide_or,Finset.mem_union]

/-- `Fold` supplies `(context,(frame,accumulator))`; context is unused. -/
def frameWord : Word → Word := extractPrefix ∘ discardPrefix
def stateWord : Word → Word := discardPrefix ∘ discardPrefix
def blockWord : Word → Word := extractPrefix ∘ frameWord
def parentWord : Word → Word := extractPrefix ∘ discardPrefix ∘ frameWord
def zeroWord : Word → Word := extractPrefix ∘ discardPrefix ∘ discardPrefix ∘ frameWord
def oneWord : Word → Word := extractPrefix ∘ discardPrefix ∘ discardPrefix ∘ discardPrefix ∘ frameWord
def flagWord : Word → Word := discardPrefix ∘ discardPrefix ∘ discardPrefix ∘ discardPrefix ∘ frameWord
def tableWord : Word → Word := extractPrefix ∘ stateWord
def usedWord : Word → Word := discardPrefix ∘ stateWord

noncomputable def frameWord_computes : PolyComputes frameWord := discardPrefix_computes.comp extractPrefix_computes
noncomputable def stateWord_computes : PolyComputes stateWord := discardPrefix_computes.comp discardPrefix_computes
noncomputable def blockWord_computes : PolyComputes blockWord := frameWord_computes.comp extractPrefix_computes
noncomputable def parentWord_computes : PolyComputes parentWord :=
  (frameWord_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def zeroWord_computes : PolyComputes zeroWord :=
  ((frameWord_computes.comp discardPrefix_computes).comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def oneWord_computes : PolyComputes oneWord :=
  (((frameWord_computes.comp discardPrefix_computes).comp discardPrefix_computes).comp
    discardPrefix_computes).comp extractPrefix_computes
noncomputable def flagWord_computes : PolyComputes flagWord :=
  (((frameWord_computes.comp discardPrefix_computes).comp discardPrefix_computes).comp
    discardPrefix_computes).comp discardPrefix_computes
noncomputable def tableWord_computes : PolyComputes tableWord := stateWord_computes.comp extractPrefix_computes
noncomputable def usedWord_computes : PolyComputes usedWord := stateWord_computes.comp discardPrefix_computes

noncomputable def alreadyUsed (x : Word) : Bool := member (pairBits (usedWord x,parentWord x))
noncomputable def alreadyUsed_computes : PolyComputes (fun x => [alreadyUsed x]) :=
  (usedWord_computes.pair parentWord_computes).comp member_computes

noncomputable def selectedWord (x : Word) : Word :=
  if alreadyUsed x then zeroWord x else if decodeBit (flagWord x) then oneWord x else zeroWord x
noncomputable def selectedWord_computes : PolyComputes selectedWord :=
  alreadyUsed_computes.cond zeroWord_computes
    ((readBit_computes flagWord_computes).cond oneWord_computes zeroWord_computes)

noncomputable def operation (x : Word) : Word :=
  pairBits (WordList.cons (pairBits (blockWord x,selectedWord x)) (tableWord x),
    unionMasks (pairBits (selectedWord x,usedWord x)))
noncomputable def operation_computes : PolyComputes operation :=
  (cons_computes (blockWord_computes.pair selectedWord_computes) tableWord_computes).pair
    ((selectedWord_computes.pair usedWord_computes).comp unionMasks_computes)

theorem selectedWord_input (ctx : Word) (frame : Frame (Fin n)) (state : ReplayState (Fin n)) :
    selectedWord (pairBits (ctx,pairBits (frameCode frame,stateCode state))) =
      maskCode (chosen frame state.used) := by
  simp only [selectedWord,alreadyUsed,frameWord,stateWord,parentWord,zeroWord,oneWord,flagWord,usedWord,
    Function.comp_apply,frameCode,stateCode,extractPrefix_pairBits,discardPrefix_pairBits,
    member_maskCode,decodeBit_single,decide_eq_true_eq,chosen]
  split_ifs <;> rfl

theorem operation_input (ctx : Word) (frame : Frame (Fin n)) (state : ReplayState (Fin n)) :
    operation (pairBits (ctx,pairBits (frameCode frame,stateCode state))) =
      stateCode (restore state frame) := by
  unfold operation
  rw [selectedWord_input]
  simp only [blockWord,frameWord,usedWord,stateWord,tableWord,Function.comp_apply,
    frameCode,stateCode,extractPrefix_pairBits,discardPrefix_pairBits,unionMasks_input,
    restore,List.map_cons,WordList.encode,entryCode]

theorem fold_input (ctx : Word) (frames : List (Frame (Fin n))) (state : ReplayState (Fin n)) :
    (frames.map frameCode).foldl (Fold.operation operation ctx) (stateCode state) =
      stateCode (frames.foldl restore state) := by
  induction frames generalizing state with
  | nil => rfl
  | cons frame frames ih =>
    simp only [List.map_cons,List.foldl_cons,Fold.operation,operation_input]
    exact ih _

theorem maskCode_length (S : Finset (Fin n)) : (maskCode S).length = 4*n := by
  exact BinaryGraphMask.maskCode_length S

theorem entryCode_length (entry : Finset (Fin n) × Finset (Fin n)) :
    (entryCode entry).length = 12*n+1 := by
  simp only [entryCode,pairBits_length,maskCode_length]
  omega

theorem frameCode_length (frame : Frame (Fin n)) :
    (frameCode frame).length = 24*n+2*frame.parent.val.bits.length+5 := by
  simp only [frameCode,pairBits_length,maskCode_length,List.length_singleton]
  omega

theorem stackCode_lower (frames : List (Frame (Fin n))) :
    frames.length*(48*n+12) ≤ (WordList.encode (frames.map frameCode)).length := by
  induction frames with
  | nil => simp [WordList.encode]
  | cons frame frames ih =>
    simp only [List.map_cons,WordList.encode,WordList.length_cons,List.length_cons,frameCode_length]
    nlinarith

theorem stateCode_length (state : ReplayState (Fin n)) :
    (stateCode state).length = state.table.length*(48*n+8)+4*n+1 := by
  simp only [stateCode,pairBits_length,maskCode_length,WordList.length_encode,List.length_map,
    List.map_map,Function.comp_def,entryCode_length]
  simp
  ring

theorem fold_table_length (frames : List (Frame (Fin n))) (state : ReplayState (Fin n)) :
    (frames.foldl restore state).table.length = state.table.length+frames.length := by
  induction frames generalizing state with
  | nil => simp
  | cons frame frames ih =>
    simp only [List.foldl_cons,ih,restore,List.length_cons]
    omega

def input (frames : List (Frame (Fin n))) : Word :=
  Fold.pack (WordList.encode (frames.map frameCode)) []
    (stateCode (⟨[],∅⟩ : ReplayState (Fin n)))

noncomputable def run : Word → Word := Fold.run operation (3*Polynomial.X+3)
noncomputable def run_computes : PolyComputes run :=
  Fold.run_computes operation_computes (3*Polynomial.X+3)

/-- The whole replay is polynomial in its actual input word. Its storage
bound is linear: each frame contributes one selected-mask assignment. -/
theorem run_input (frames : List (Frame (Fin n))) :
    run (input frames) = stateCode (replay frames) := by
  let W := WordList.encode (frames.map frameCode)
  let initial : ReplayState (Fin n) := ⟨[],∅⟩
  unfold run input
  rw [Fold.run_encode operation (3*Polynomial.X+3) [] (stateCode initial)
    (frames.map frameCode) (W.length+4*n+1)]
  · exact fold_input [] frames initial
  · intro k
    rw [← List.map_take,fold_input,stateCode_length,fold_table_length]
    have htake := List.length_take_le' k frames
    have hstack := stackCode_lower frames
    change (0+(frames.take k).length)*(48*n+8)+4*n+1 ≤ _
    have hh : (frames.take k).length*(48*n+8) ≤ frames.length*(48*n+12) := by gcongr; omega
    simpa only [Nat.zero_add] using Nat.add_le_add_right
      (Nat.add_le_add_right (hh.trans hstack) (4*n)) 1
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Fold.length_pack,List.length_nil,stateCode_length,initial,
      Nat.zero_mul,Nat.zero_add]
    change 2*W.length+0+(W.length+4*n+1)+2 ≤ 3*(2*W.length+0+(4*n+1)+2)+3
    omega

end UnifiedPSD.BinaryAllocationReplay
