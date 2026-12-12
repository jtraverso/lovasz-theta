import BookPairGraphMachine

/-! # The book optimizer on the ordinary list of leaf weights

The binary preprocessor inserts the two zero hub coordinates. Thus the
machine-to-matrix theorem accepts exactly the coupling and the leaf list;
the coordinate encoding is an explicit polynomial-time operation.
-/

namespace UnifiedPSD.BookPairInputMachine

open BeyondBethe Complexity BookPairBinaryMachine BookPairSelectionCorrectness
  BookPairGraphMachine BookRationalOracle

def leafCoefficients {m : ℕ} (a b : Fin m → ℚ) : List BookPairBinaryMachine.Coeff :=
  List.ofFn (fun i => (a i, b i))

theorem bookCoefficients_eq {m : ℕ} (a b : Fin m → ℚ) :
    bookCoefficients a b = (0, 0) :: (0, 0) :: leafCoefficients a b := by
  have hf : (fun k : Fin (2 + m) =>
      (liftLeafRat a ((bookCoordinateEquiv m).symm k),
       liftLeafRat b ((bookCoordinateEquiv m).symm k))) =
      Fin.append (fun _ : Fin 2 => ((0 : ℚ), (0 : ℚ))) (fun i => (a i, b i)) := by
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simp [bookCoordinateEquiv, liftLeafRat]
    · intro i
      simp [bookCoordinateEquiv, liftLeafRat]
  unfold bookCoefficients
  rw [hf, List.ofFn_fin_append]
  simp [List.ofFn_succ, leafCoefficients]

def padInput (word : List Bool) : List Bool :=
  pair (machinePairFirst word)
    (pair (coeffCode (0, 0)) (pair (coeffCode (0, 0)) (machinePairSecond word)))

theorem padInput_mem_FP : padInput ∈ FP := by
  have h₂ := machinePair_mem_FP (machineConst_mem_FP (coeffCode (0, 0)))
    machinePairSecond_mem_FP
  have h₁ := machinePair_mem_FP (machineConst_mem_FP (coeffCode (0, 0))) h₂
  have h := machinePair_mem_FP machinePairFirst_mem_FP h₁
  exact h

theorem padInput_spec (c : ℚ) (qs : List BookPairBinaryMachine.Coeff) :
    padInput (pair (rationalEntryBinaryCode c) (coeffListCode qs)) =
      pair (rationalEntryBinaryCode c) (coeffListCode ((0, 0) :: (0, 0) :: qs)) := by
  simp [padInput, coeffListCode, binaryListCode]

def leafProgram (word : List Bool) : List Bool := bookProgram (padInput word)

theorem leafProgram_mem_FP : leafProgram ∈ FP := by
  have h := machineCompose_mem_FP padInput_mem_FP bookProgram_mem_FP
  exact h

theorem leafProgram_spec (c : ℚ) (qs : List BookPairBinaryMachine.Coeff) :
    leafProgram (pair (rationalEntryBinaryCode c) (coeffListCode qs)) =
      bookProgram (pair (rationalEntryBinaryCode c)
        (coeffListCode ((0, 0) :: (0, 0) :: qs))) := by
  rw [leafProgram, padInput_spec]

/-- The complete book theorem on the unpadded binary leaf-weight input. -/
theorem leafProgram_graph_polytime : leafProgram ∈ FP ∧
    ∀ (m : ℕ) (a b : Fin m → ℚ) (c : ℚ),
      ∃ p : Record, ∃ i j : Fin (bookCoefficients a b).length,
        leafProgram (pair (rationalEntryBinaryCode c) (coeffListCode (leafCoefficients a b))) =
          recordCode p.first p.second p.data ∧
        i < j ∧ i.val = (bookCoefficients a b).length - p.first.length ∧
        j.val = (bookCoefficients a b).length - p.second.length ∧
        RealizesBookOutput a b c (bookCoefficients a b) (encodedEquiv a b) i j p := by
  refine ⟨leafProgram_mem_FP, ?_⟩
  intro m a b c
  obtain ⟨p, i, j, hcode, hij, hi, hj, hrealized⟩ :=
    bookProgram_graph_polytime.2 m a b c
  refine ⟨p, i, j, ?_, hij, hi, hj, hrealized⟩
  rw [leafProgram_spec, ← bookCoefficients_eq]
  exact hcode

end UnifiedPSD.BookPairInputMachine
