import BinaryBookPadded
import BinaryBookGraphInput

/-! # The selected-book value oracle is the existing concrete rational value

Different maximizing-pair tie rules may choose different raw points, but
the encoded optimum equals `BookDirect.output.value` exactly. This equality
lets the global binary driver reuse the existing denominator and message
invariants without replacing their local-value function.
-/

namespace UnifiedPSD.BinaryBookValue

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BookGraphReduction

abbrev Word := List Bool

noncomputable def run : Word → Word := extractPrefix ∘ BinaryBookPadded.run
noncomputable def run_computes : PolyComputes run :=
  BinaryBookPadded.run_computes.comp extractPrefix_computes

theorem run_input {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) :
    run (BinaryBookPair.input a b c) = BinaryRational.encode (BookDirect.output a b c).value := by
  obtain ⟨i,j,_,hc,R,hR,_,hval,hmax⟩ := BinaryBookPadded.run_realized a b c
  obtain ⟨T,hT,_,htval,htmax⟩ := BookDirect.output_correct a b c
  have hvalue : (BinaryBookPadded.pairOutput a b c i j).value =
      (BookDirect.output a b c).value := by
    apply Rat.cast_injective (α := ℝ)
    apply le_antisymm
    · rw [← hval]
      exact htmax R hR
    · rw [← htval]
      exact hmax T hT
  rw [run,Function.comp_apply,hc]
  simp only [BinaryBookPair.recordCode,BinaryRationalArgmax.code,extractPrefix_pairBits]
  change BinaryRational.encode (BinaryBookPadded.pairOutput a b c i j).value = _
  rw [hvalue]

noncomputable def selected : Word → Word := run ∘ BinaryBookGraphInput.run
noncomputable def selected_computes : PolyComputes selected :=
  BinaryBookGraphInput.run_computes.comp run_computes

theorem selected_input {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) {B S : Finset (Fin n)} {a b : Fin n}
    (hbook : ChordalBookStructure.BookOn G B a b) (hSB : S ⊆ B) :
    selected (BinaryBookGraphInput.input (BookPaddedWeights.edgeWeight G w) S a b) =
      BinaryRational.encode (BookPaddedOptimizer.value G w hbook S hSB) := by
  rw [selected,Function.comp_apply,BinaryBookGraphInput.run_pushed G w hbook hSB,run_input]
  rfl

end UnifiedPSD.BinaryBookValue
