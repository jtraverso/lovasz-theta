import BinaryLocalDispatch
import GraphClassAlgorithm

/-! # Correctness contracts for the binary local dispatcher

The matching fallback is instantiated by the closed matching machine at
the graph endpoint. Book branches use the computed hubs and exact encoded
book selector; neither the class proof nor real PSD matrices are inputs.
-/

namespace UnifiedPSD.BinaryLocalSemantics
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryGraphMask BinaryLocalDispatch ConstructiveAllocationDP
open FiniteBlockDecomposition GraphAllocation GraphRationality GraphBlockGraphs
open GraphSelectedValue

abbrev Word := List Bool

attribute [local irreducible] BinaryBookHubs.chosen BinaryBookMatrix.run
  BinaryBookSelection.run BinaryBookValue.selected BinaryBookGraphInput.run BinaryBookValue.run

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ)

noncomputable def localValue (fallback : Finset (Fin n) → Finset (Fin n) → ℚ)
    (B S : Finset (Fin n)) : ℚ :=
  match BinaryBookHubs.chosen G B with
  | none => fallback B S
  | some (a,b) => BinaryBookScores.localValue (BookPaddedWeights.edgeWeight G w) a b S

noncomputable def localSquares
    (fallback : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (B S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
  match BinaryBookHubs.chosen G B with
  | none => fallback B S
  | some (a,b) => BinaryPayloadDecode.matrix n (BinaryBookMatrix.run
      (BinaryBookGraphInput.input (BookPaddedWeights.edgeWeight G w) S a b))

noncomputable def selector (fallback : Selector (Fin n)) : Selector (Fin n) :=
  fun B p hp t F0 F1 => match BinaryBookHubs.chosen G B with
  | none => fallback B p hp t F0 F1
  | some (a,b) => ConcreteBookState.selectState a b B p t
      (BinaryBookScores.localValue (BookPaddedWeights.edgeWeight G w) a b) F0 F1

theorem value_contract (fallbackWord : Word → Word)
    (fallback : Finset (Fin n) → Finset (Fin n) → ℚ)
    (hf : BinaryAllocationStep.ValueContract (context G w) fallbackWord fallback) :
    BinaryAllocationStep.ValueContract (context G w) (BinaryLocalDispatch.value fallbackWord)
      (localValue G w fallback) := by
  intro B S
  cases hc : BinaryBookHubs.chosen G B with
  | none =>
    have he : found (BinaryAllocationStep.valueInput (context G w) B S) = [] := by
      rw [found_input,hc]
      rfl
    change (if found _ = [] then _ else _) = _
    rw [ite_eq_left he]
    simpa only [localValue,hc] using hf B S
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have hn : found (BinaryAllocationStep.valueInput (context G w) B S) ≠ [] := by
      rw [found_input,hc]
      simp only [Option.map_some,Find.optionEncode]
      intro h
      cases h
    change (if found _ = [] then _ else _) = _
    rw [ite_eq_right hn,bookInput_input G w B S a b hc]
    rw [BinaryBookValue.selected,Function.comp_apply,BinaryBookGraphInput.run_input,BinaryBookValue.run_input]
    simp only [localValue,hc,BinaryBookScores.localValue]

theorem squares_contract (fallbackWord : Word → Word)
    (fallback : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hf : BinaryAllocationSquares.Contract (context G w) fallbackWord fallback) :
    BinaryAllocationSquares.Contract (context G w) (BinaryLocalDispatch.squares fallbackWord)
      (localSquares G w fallback) := by
  intro B S
  cases hc : BinaryBookHubs.chosen G B with
  | none =>
    have he : found (BinaryAllocationStep.valueInput (context G w) B S) = [] := by
      rw [found_input,hc]
      rfl
    change (if found _ = [] then _ else _) = _
    rw [ite_eq_left he]
    simpa only [localSquares,hc] using hf B S
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have hb := BinaryBookHubs.chosen_correct G B hc
    have hn : found (BinaryAllocationStep.valueInput (context G w) B S) ≠ [] := by
      rw [found_input,hc]
      simp only [Option.map_some,Find.optionEncode]
      intro h
      cases h
    change (if found _ = [] then _ else _) = _
    rw [ite_eq_right hn,bookInput_input G w B S a b hc]
    simp only [localSquares,hc]
    exact BinaryBookMatrix.run_decode _ S a b hb.hubs_ne

theorem selector_contract (fallbackWord : Word → Word) (fallback : Selector (Fin n))
    (hf : BinaryAllocationStep.SelectorContract (context G w) fallbackWord fallback) :
    BinaryAllocationStep.SelectorContract (context G w) (BinaryLocalDispatch.select fallbackWord)
      (selector G w fallback) := by
  intro B p hp t F0 F1
  have he : selectorFound (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) =
      Find.optionEncode ((BinaryBookHubs.chosen G B).map BinaryBookHubs.pairCode) := by
    rw [selectorFound,Function.comp_apply,selectorQuery_input,found_input]
  cases hc : BinaryBookHubs.chosen G B with
  | none =>
    have hz : selectorFound (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) = [] := by
      rw [he,hc]
      rfl
    change (if selectorFound _ = [] then _ else _) = _
    rw [ite_eq_left hz]
    simpa only [selector,hc] using hf B p hp t F0 F1
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have hz : selectorFound (BinaryAllocationStep.selectorInput (context G w) B p t F0 F1) ≠ [] := by
      rw [he,hc]
      simp only [Option.map_some,Find.optionEncode]
      intro h
      cases h
    change (if selectorFound _ = [] then _ else _) = _
    rw [ite_eq_right hz,bookSelectorInput_input G w B a b p t F0 F1 hc,BinaryBookSelection.run_input]
    simp only [selector,hc]

theorem triangleFree_of_none (hG : GraphClassAlgorithm.classTest G = true)
    {B : Finset (Fin n)} (hB : B ∈ blocks G Finset.univ) (hc : BinaryBookHubs.chosen G B = none) :
    (blockGraph G B).CliqueFree 3 := by
  have hclass := (GraphClassAlgorithm.classTest_eq_true G).mp hG B hB
  rcases hclass with ⟨a,b,hbook⟩ | htf
  · have hf := (BinaryBookHubs.chosen_none_iff G B).mp hc
    have ht := (GraphLocalRecognition.bookTest_eq_true G B).mpr ⟨a,b,hbook⟩
    rw [hf] at ht
    contradiction
  · exact htf

theorem localValue_correct (hG : GraphClassAlgorithm.classTest G = true)
    (fallback : Finset (Fin n) → Finset (Fin n) → ℚ)
    (hf : ∀ B ∈ blocks G Finset.univ,(blockGraph G B).CliqueFree 3 → ∀ S ⊆ B,
      (fallback B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S) :
    ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      (localValue G w fallback B S : ℝ) = selectedValue G (fun e => (w e : ℝ)) S := by
  intro B hB S hSB
  cases hc : BinaryBookHubs.chosen G B with
  | none => simpa only [localValue,hc] using hf B hB (triangleFree_of_none G hG hB hc) S hSB
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have hb := BinaryBookHubs.chosen_correct G B hc
    simp only [localValue,hc]
    rw [BinaryBookScores.localValue_eq G w hb hSB]
    exact BookPaddedOptimizer.value_eq_selectedValue G w hb S hSB

theorem selector_correct (hG : GraphClassAlgorithm.classTest G = true)
    (fallbackValue : Finset (Fin n) → Finset (Fin n) → ℚ) (fallbackSelect : Selector (Fin n))
    (hf : ∀ B ∈ blocks G Finset.univ,(blockGraph G B).CliqueFree 3 →
      ∀ p (hp : p∈B) t F0 F1,(∀ v,F1 v≤F0 v) →
        fallbackSelect B p hp t F0 F1 ∈ AllocationMessages.blockStates B p t ∧
        localScore B p (fallbackValue B) F0 F1 (fallbackSelect B p hp t F0 F1) =
          AllocationMessages.blockMessage B p hp t (fallbackValue B) F0 F1) :
    SelectorCorrect (blocks G Finset.univ) (localValue G w fallbackValue) (selector G w fallbackSelect) := by
  intro B hB p hp t F0 F1 hfree
  cases hc : BinaryBookHubs.chosen G B with
  | none =>
    have he : localValue G w fallbackValue B = fallbackValue B := by
      funext S
      simp only [localValue,hc]
    rw [he]
    simpa only [selector,hc] using hf B hB (triangleFree_of_none G hG hB hc) p hp t F0 F1 hfree
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have hb := BinaryBookHubs.chosen_correct G B hc
    have he : localValue G w fallbackValue B = BinaryBookScores.localValue (BookPaddedWeights.edgeWeight G w) a b := by
      funext S
      simp only [localValue,hc]
    rw [he]
    simp only [selector,hc]
    have hs := BinaryBookSelection.run_correct G w hb hp t F0 F1 hfree
    exact ⟨hs.2.1,hs.2.2.2.symm⟩

theorem localOutput_correct (hG : GraphClassAlgorithm.classTest G = true)
    (fallbackValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (fallbackSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hf : ∀ B ∈ blocks G Finset.univ,(blockGraph G B).CliqueFree 3 → ∀ S ⊆ B,
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation (blockGraph G S) R ∧
        (∀ u v,R u v^2=(fallbackSquares B S u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R=(fallbackValue B S : ℝ)) :
    ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation (blockGraph G S) R ∧
        (∀ u v,R u v^2=(localSquares G w fallbackSquares B S u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R=(localValue G w fallbackValue B S : ℝ) := by
  intro B hB S hSB
  cases hc : BinaryBookHubs.chosen G B with
  | none => simpa only [localValue,localSquares,hc] using hf B hB (triangleFree_of_none G hG hB hc) S hSB
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have hb := BinaryBookHubs.chosen_correct G B hc
    obtain ⟨Q,hQ,R,hR,hz,hv⟩ := BinaryBookOutput.run_correct G w hb hSB
    have hd : BinaryPayloadDecode.matrix n (BinaryBookMatrix.run
        (BinaryBookGraphInput.input (BookPaddedWeights.edgeWeight G w) S a b)) = Q := by
      rw [hQ]
      exact BinaryPayloadDecode.matrix_encode Q
    simp only [localValue,localSquares,hc,hd]
    exact ⟨R,hR,hz,hv⟩

end UnifiedPSD.BinaryLocalSemantics
