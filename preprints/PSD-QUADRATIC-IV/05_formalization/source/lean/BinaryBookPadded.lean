import BinaryBookPair
import BookMaximumRealization

/-! # Binary book optimization with two zero padding coordinates

The input consists only of the actual rational leaf weights and the hub
weight. Padding is a verified binary machine and covers zero leaves too.
The same returned record is realized by one optimal supported PSD matrix.
-/

namespace UnifiedPSD.BinaryBookPadded

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BookDirect BookGraphCoordinates BookGraphReduction BookRationalOracle BookPoisson GraphAllocation
open PairRationalOracle

abbrev Word := List Bool

def padVector (x : Word) : Word := cons (BinaryRational.encode 0) (cons (BinaryRational.encode 0) x)
noncomputable def padVector_computes : PolyComputes padVector :=
  cons_computes (const_computes (BinaryRational.encode 0))
    (cons_computes (const_computes (BinaryRational.encode 0)) id_computes)

theorem padVector_encode {m : ℕ} (a : Fin m → ℚ) :
    padVector (RationalMatrix.rowEncode a) = RationalMatrix.rowEncode (pad a) := by
  rw [RationalMatrix.rowEncode,RationalMatrix.rowEncode,pad,List.ofFn_fin_append]
  simp only [RationalArray.encode,List.map_append,BinaryWordLists.encode_append]
  rfl

def padInput (x : Word) : Word :=
  pairBits (padVector (extractPrefix x),
    pairBits (padVector (extractPrefix (discardPrefix x)),discardPrefix (discardPrefix x)))
noncomputable def padInput_computes : PolyComputes padInput :=
  (extractPrefix_computes.comp padVector_computes).pair
    (((discardPrefix_computes.comp extractPrefix_computes).comp padVector_computes).pair
      (discardPrefix_computes.comp discardPrefix_computes))

theorem padInput_encode {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) :
    padInput (BinaryBookPair.input a b c) = BinaryBookPair.input (pad a) (pad b) c := by
  simp only [padInput,BinaryBookPair.input,extractPrefix_pairBits,discardPrefix_pairBits,
    padVector_encode]

noncomputable def run : Word → Word := BinaryBookPair.run ∘ padInput
noncomputable def run_computes : PolyComputes run := padInput_computes.comp BinaryBookPair.run_computes

def pairOutput {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) (i j : Fin (2+m)) : Output m :=
  let data := pairOracle (pad a i) (pad a j) (pad b i) (pad b j) c
  ⟨data.value,BookDirect.squares ⟨i,j,data⟩⟩

theorem run_realized {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) :
    ∃ i j : Fin (2+m),i < j ∧
      run (BinaryBookPair.input a b c) = BinaryBookPair.recordCode (pad a) (pad b) c (i,j) ∧
      ∃ R : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
        SupportedCorrelation bookGraph R ∧
        (∀ u v,R u v^2 = (BookDirectMatrix.squaredMatrix (pairOutput a b c i j) u v : ℝ)) ∧
        bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c R =
          ((pairOutput a b c i j).value : ℝ) ∧
        ∀ T : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
          SupportedCorrelation bookGraph T →
          bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c T ≤
            ((pairOutput a b c i j).value : ℝ) := by
  obtain ⟨i,j,w,hij,hcode,hu,hv,hd,hw⟩ := BinaryBookPair.run_realized (pad a) (pad b) c (by omega)
  obtain ⟨R,hR,hz,hval,hmax⟩ := BookMaximumRealization.output_correct a b c w
  have he : ∀ e,(BookMaximumRealization.output w).z e = (pairOutput a b c i j).z e := by
    intro e
    cases e with
    | none => exact hd
    | some e => cases e <;> simp only [BookMaximumRealization.output,pairOutput,BookDirect.squares,hu,hv]
  have hraw : ∀ e,rawSquares R e = ((pairOutput a b c i j).z e : ℝ) := by
    intro e
    rw [hz,he]
  refine ⟨i,j,hij,?_,R,hR,?_,?_,?_⟩
  · rw [run,Function.comp_apply,padInput_encode]
    exact hcode
  · intro u v
    exact BookDirectMatrix.squaredMatrix_correct _ R hR hraw u v
  · simpa only [pairOutput,hw] using hval
  · intro T hT
    simpa only [pairOutput,hw] using hmax T hT

end UnifiedPSD.BinaryBookPadded
