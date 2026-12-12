import BinaryAllocationDriver
import BinaryMatrixTransform
import MaterializedAllocationPayload

/-! # Polynomial assembly of the global rational squared matrix

The callback is a concrete local rational-output machine. The computation
adds off-diagonal local entries over the recovered table and writes ones
on the diagonal. The local machine is instantiated at the final endpoint.
-/

namespace UnifiedPSD.BinaryAllocationSquares
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] WordList.mapWith RationalMatrix.getEntry
  BinaryMatrixTransform.run

def context (x : Word) : Word := extractPrefix (BinaryMatrixTransform.context x)
def table (x : Word) : Word := discardPrefix (BinaryMatrixTransform.context x)
noncomputable def context_computes : PolyComputes context :=
  BinaryMatrixTransform.context_computes.comp extractPrefix_computes
noncomputable def table_computes : PolyComputes table :=
  BinaryMatrixTransform.context_computes.comp discardPrefix_computes

noncomputable def point (localMachine : Word → Word) (x : Word) : Word := RationalMatrix.getEntry
  (pairBits (pairBits (localMachine (pairBits (context (extractPrefix x),discardPrefix x)),
    BinaryMatrixTransform.row (extractPrefix x)),BinaryMatrixTransform.col (extractPrefix x)))
noncomputable def point_computes {localMachine : Word → Word} (hl : PolyComputes localMachine) : PolyComputes (point localMachine) :=
  (((((extractPrefix_computes.comp context_computes).pair discardPrefix_computes).comp hl).pair
    (extractPrefix_computes.comp BinaryMatrixTransform.row_computes)).pair
    (extractPrefix_computes.comp BinaryMatrixTransform.col_computes)).comp RationalMatrix.getEntry_computes

noncomputable def terms (localMachine : Word → Word) (x : Word) : Word :=
  mapWith (point localMachine) (pairBits (x,table x))
noncomputable def terms_computes {localMachine : Word → Word} (hl : PolyComputes localMachine) : PolyComputes (terms localMachine) :=
  (id_computes.pair table_computes).comp (mapWith_computes (point_computes hl))
def diagonal (x : Word) : Bool := wordEq (pairBits (BinaryMatrixTransform.row x,BinaryMatrixTransform.col x))
noncomputable def diagonal_computes : PolyComputes (fun x => [diagonal x]) :=
  (BinaryMatrixTransform.row_computes.pair BinaryMatrixTransform.col_computes).comp wordEq_computes

noncomputable def entry (localMachine : Word → Word) (x : Word) : Word :=
  if diagonal x then BinaryRational.encode 1 else RationalArray.sumWords (terms localMachine x)
noncomputable def entry_computes {localMachine : Word → Word} (hl : PolyComputes localMachine) : PolyComputes (entry localMachine) :=
  diagonal_computes.cond (const_computes (BinaryRational.encode 1))
    ((terms_computes hl).comp RationalArray.sumWords_computes)
noncomputable def run (localMachine : Word → Word) : Word → Word := BinaryMatrixTransform.run (entry localMachine)
noncomputable def run_computes {localMachine : Word → Word} (hl : PolyComputes localMachine) : PolyComputes (run localMachine) :=
  BinaryMatrixTransform.run_computes (entry_computes hl)

def input {n : ℕ} (ctx : Word) (entries : List (Finset (Fin n) × Finset (Fin n)))
    (A : Fin n → Fin n → ℚ) : Word := BinaryMatrixTransform.pack
      (pairBits (ctx,encode (entries.map BinaryAllocationReplay.entryCode))) A

def Contract {n : ℕ} (ctx : Word) (localMachine : Word → Word)
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ B S,localMachine (BinaryAllocationStep.valueInput ctx B S) = RationalMatrix.encode (localSquares B S)

attribute [local irreducible] point terms diagonal entry

theorem run_input {n : ℕ} (ctx : Word) (entries : List (Finset (Fin n) × Finset (Fin n)))
    (A : Fin n → Fin n → ℚ) (localMachine : Word → Word)
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hl : Contract ctx localMachine localSquares) :
    run localMachine (input ctx entries A) = RationalMatrix.encode
      (MaterializedAllocationPayload.squares entries localSquares) := by
  unfold run input
  apply BinaryMatrixTransform.run_pack (entry localMachine)
    (pairBits (ctx,encode (entries.map BinaryAllocationReplay.entryCode))) A
    (MaterializedAllocationPayload.squares entries localSquares)
  intro u v
  let cb := BinaryMatrixTransform.callback
    (pairBits (ctx,encode (entries.map BinaryAllocationReplay.entryCode))) A u v
  have hlCode (B S : Finset (Fin n)) :
      localMachine (pairBits (ctx,BinaryAllocationReplay.entryCode (B,S))) =
        RationalMatrix.encode (localSquares B S) := by
    simpa only [BinaryAllocationReplay.entryCode,BinaryAllocationStep.valueInput] using hl B S
  have hp (B S : Finset (Fin n)) : point localMachine (pairBits (cb,BinaryAllocationReplay.entryCode (B,S))) =
      BinaryRational.encode (localSquares B S u v) := by
    simp only [point,context,cb,BinaryMatrixTransform.callback,BinaryMatrixTransform.pack,
      BinaryMatrixTransform.context,BinaryMatrixTransform.row,BinaryMatrixTransform.col,
      extractPrefix_pairBits,discardPrefix_pairBits]
    rw [hlCode B S]
    exact RationalMatrix.getEntry_encode (localSquares B S) u v
  have ht : terms localMachine cb = RationalArray.encode
      (entries.map (fun e => localSquares e.1 e.2 u v)) := by
    unfold terms
    have he : table cb = encode (entries.map BinaryAllocationReplay.entryCode) := by
      simp only [table,cb,BinaryMatrixTransform.context_callback,discardPrefix_pairBits]
    rw [he,mapWith_encode,List.map_map,RationalArray.encode,List.map_map]
    apply congrArg WordList.encode
    apply List.map_congr_left
    intro e _
    exact hp e.1 e.2
  have hd : diagonal cb = decide (u=v) := by
    simp only [diagonal,cb,BinaryMatrixTransform.callback,BinaryMatrixTransform.row,
      BinaryMatrixTransform.col,extractPrefix_pairBits,discardPrefix_pairBits,wordEq_pair,bits_eq_iff]
  dsimp only [cb] at hd ht
  rw [entry,hd,ht,RationalArray.sumWords_encode]
  simp only [MaterializedAllocationPayload.squares,decide_eq_true_eq]
  split_ifs <;> rfl

end UnifiedPSD.BinaryAllocationSquares
