import BinaryBookMatrix
import BinaryBookScores

/-! # The binary selected-book output realizes one exact optimum -/

namespace UnifiedPSD.BinaryBookOutput
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BookDirect BookPaddedOptimizer BookGraphReduction BookEdges BookGraphCoordinates
open GraphAllocation GraphRationality

attribute [local irreducible] BinaryBookPadded.run BinaryBookGraphInput.run
  BinaryBookMatrix.run BinaryBookMatrix.outputRecord BinaryBookPair.recordCode
  BookPaddedWeights.edgeWeight BinaryBookGraphInput.input RationalMatrix.encode
  BookPaddedOptimizer.value BinaryBookPadded.pairOutput BookOutputTransport.squaredMatrix
theorem run_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) {B S : Finset (Fin n)} {a b : Fin n}
    (hbook : ChordalBookStructure.BookOn G B a b) (hSB : S ⊆ B) :
    ∃ Q : Matrix (Fin n) (Fin n) ℚ,
      BinaryBookMatrix.run (BinaryBookGraphInput.input (BookPaddedWeights.edgeWeight G w) S a b) =
        RationalMatrix.encode Q ∧
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation (GraphBlockGraphs.blockGraph G S) R ∧
        (∀ u v,R u v^2 = (Q u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R =
          (BinaryBookScores.localValue (BookPaddedWeights.edgeWeight G w) a b S : ℝ) := by
  let q := pushedWeight G w hbook S hSB
  let A : Fin n → ℚ := fun i => q (edgeLabel (some (.inl i)))
  let C : Fin n → ℚ := fun i => q (edgeLabel (some (.inr i)))
  let d : ℚ := q (edgeLabel none)
  obtain ⟨i,j,_,hr,R,hR,hz,hval,_⟩ := BinaryBookPadded.run_realized A C d
  have hrecord : BinaryBookMatrix.outputRecord
      (BinaryBookGraphInput.input (BookPaddedWeights.edgeWeight G w) S a b) =
      BinaryBookPair.recordCode (pad A) (pad C) d (i,j) := by
    rw [BinaryBookMatrix.outputRecord,Function.comp_apply,
      BinaryBookGraphInput.run_pushed G w hbook hSB]
    exact hr
  have hv : extractPrefix (BinaryBookMatrix.outputRecord
      (BinaryBookGraphInput.input (BookPaddedWeights.edgeWeight G w) S a b)) =
      BinaryRational.encode (value G w hbook S hSB) := by
    simpa only [BinaryBookValue.selected,BinaryBookValue.run,
      BinaryBookMatrix.outputRecord,Function.comp_apply] using
      BinaryBookValue.selected_input G w hbook hSB
  rw [hrecord] at hv
  have hvalue : (BinaryBookPadded.pairOutput A C d i j).value = value G w hbook S hSB := by
    have hd := congrArg BinaryRational.decode hv
    simpa only [BinaryBookPair.recordCode,BinaryRationalArgmax.code,extractPrefix_pairBits,
      BinaryRational.decode_encode,BinaryBookPair.value,BinaryBookPadded.pairOutput] using hd
  have hobjective : objective bookGraph (fun e => (q e : ℝ)) R =
      ((BinaryBookPadded.pairOutput A C d i j).value : ℝ) := by
    rw [BookRationalOracle.objective_eq_bookObjective _ R hR]
    exact hval
  obtain ⟨T,hT,hTQ,hTv⟩ := BookOutputTransport.localOutput_correct G w hbook S hSB
    (BinaryBookPadded.pairOutput A C d i j) R hR hz hobjective
  refine ⟨BookOutputTransport.squaredMatrix a b S (BinaryBookPadded.pairOutput A C d i j),
    BinaryBookMatrix.run_record _ S a b hbook.hubs_ne A C d i j hrecord,T,hT,hTQ,?_⟩
  rw [hTv,hvalue,BinaryBookScores.localValue_eq G w hbook hSB]

end UnifiedPSD.BinaryBookOutput
