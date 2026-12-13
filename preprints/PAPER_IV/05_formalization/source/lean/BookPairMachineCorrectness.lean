import BookPairBinaryMachine
import BookPairSelectionCorrectness

/-! # The binary book scan selects a true maximizing pair

`bookProgram_mem_FP` supplies the machine bound. The statements here identify
its actual output on every well-formed input with the complete triangular
pair scan. Suffix records retain coordinate positions even with repetitions.
-/

namespace UnifiedPSD.BookPairMachineCorrectness

open BeyondBethe Complexity RationalExpressionMachine RationalOracleMachine
  PairRationalOracle BookPairBinaryMachine BookPairSelectionCorrectness

/-- Only a missing candidate has the empty encoding. -/
def encode : Option Record → List Bool
  | none => []
  | some p => recordCode p.first p.second p.data

theorem mapped_coeff_code (qs : List BookPairBinaryMachine.Coeff) :
    binaryListCode id (qs.map coeffCode) = coeffListCode qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simpa only [List.map_cons, binaryListCode, id_eq, coeffListCode] using
      (congrArg (pair (coeffCode q)) ih)

theorem selectRecord_nil_left (word : List Bool) :
    selectRecord (pair [] word) = word := by
  cases word <;> simp [selectRecord]

theorem selectRecord_nil_right (word : List Bool) :
    selectRecord (pair word []) = word := by
  cases word <;> simp [selectRecord]

theorem selectRecord_encode (old fresh : Option Record) :
    selectRecord (pair (encode old) (encode fresh)) = encode (choose old fresh) := by
  cases old with
  | none => exact selectRecord_nil_left (encode fresh)
  | some p =>
    cases fresh with
    | none => exact selectRecord_nil_right (encode (some p))
    | some q =>
      simp only [encode, selectRecord_spec, choose]
      split <;> rfl

theorem rowFold_code (c : ℚ) (i : BookPairBinaryMachine.Coeff)
    (is js : List BookPairBinaryMachine.Coeff) (old : Option Record) :
    ContextScanMachine.fold pointProgram selectRecord
      (pair (rationalEntryBinaryCode c) (coeffListCode (i :: is)))
      (js.map coeffCode) (encode old) = encode (rowFold c i is js old) := by
  induction js generalizing old with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, ContextScanMachine.fold]
    rw [show binaryListCode id (coeffCode j :: js.map coeffCode) =
      coeffListCode (j :: js) from mapped_coeff_code (j :: js), pointProgram_spec]
    change ContextScanMachine.fold pointProgram selectRecord
      (pair (rationalEntryBinaryCode c) (coeffListCode (i :: is)))
      (js.map coeffCode)
      (selectRecord (pair (encode old) (encode (some (record c i is j js))))) = _
    rw [selectRecord_encode, ih]
    rfl

theorem rowProgram_code (c : ℚ) (i : BookPairBinaryMachine.Coeff)
    (is : List BookPairBinaryMachine.Coeff) :
    rowProgram (pair (rationalEntryBinaryCode c) (coeffListCode (i :: is))) =
      encode (rowFold c i is is none) := by
  have hinit : rowInitial (pair (rationalEntryBinaryCode c) (coeffListCode (i :: is))) =
      pair (pair (rationalEntryBinaryCode c) (coeffListCode (i :: is))) (coeffListCode is) := by
    simp [rowInitial, coeffListCode, binaryListCode]
  rw [rowProgram, hinit, ← mapped_coeff_code is, ContextScanMachine.scan_spec]
  exact rowFold_code c i is is none

theorem bookFold_code (c : ℚ) (qs : List BookPairBinaryMachine.Coeff) (old : Option Record) :
    ContextScanMachine.fold rowProgram selectRecord (rationalEntryBinaryCode c)
      (qs.map coeffCode) (encode old) = encode (bookFold c qs old) := by
  induction qs generalizing old with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, ContextScanMachine.fold]
    rw [show binaryListCode id (coeffCode i :: is.map coeffCode) =
      coeffListCode (i :: is) from mapped_coeff_code (i :: is), rowProgram_code,
      selectRecord_encode, ih]
    rfl

/-- The actual machine executes the abstract complete pair scan, rather
than a separately specified maximizer. -/
theorem bookProgram_code (c : ℚ) (qs : List BookPairBinaryMachine.Coeff) :
    bookProgram (pair (rationalEntryBinaryCode c) (coeffListCode qs)) =
      encode (bookFold c qs none) := by
  rw [bookProgram, ← mapped_coeff_code qs, ContextScanMachine.scan_spec]
  exact bookFold_code c qs none

/-- Correctness includes selection from the actual pair list and domination
of every generated pair, for arbitrary signs and repeated coefficients. -/
theorem bookProgram_attains (c : ℚ) (qs : List BookPairBinaryMachine.Coeff)
    (hqs : 2 ≤ qs.length) :
    ∃ p : Record,
      bookProgram (pair (rationalEntryBinaryCode c) (coeffListCode qs)) =
        recordCode p.first p.second p.data ∧
      p ∈ candidates c qs ∧ ∀ q ∈ candidates c qs, q.data.value ≤ p.data.value := by
  obtain ⟨p, hp, hmem, hmax⟩ := bookFold_attains c qs hqs
  refine ⟨p, ?_, hmem, hmax⟩
  rw [bookProgram_code, hp]
  rfl

/-- Literal polynomial-time membership and the maximum specification are
both properties of the same binary function. -/
theorem bookProgram_polytime_correct :
    bookProgram ∈ FP ∧
    ∀ (c : ℚ) (qs : List BookPairBinaryMachine.Coeff), 2 ≤ qs.length →
      ∃ p : Record,
        bookProgram (pair (rationalEntryBinaryCode c) (coeffListCode qs)) =
          recordCode p.first p.second p.data ∧
        p ∈ candidates c qs ∧
        ∀ (before : List BookPairBinaryMachine.Coeff) (i : BookPairBinaryMachine.Coeff)
          (middle : List BookPairBinaryMachine.Coeff) (j : BookPairBinaryMachine.Coeff)
          (after : List BookPairBinaryMachine.Coeff),
          qs = before ++ i :: (middle ++ j :: after) →
          (pairOracle i.1 j.1 i.2 j.2 c).value ≤ p.data.value := by
  refine ⟨bookProgram_mem_FP, ?_⟩
  intro c qs hqs
  obtain ⟨p, hp, hmem, hmax⟩ := bookProgram_attains c qs hqs
  refine ⟨p, hp, hmem, ?_⟩
  intro before i middle j after he
  apply hmax (record c i (middle ++ j :: after) j after)
  rw [he]
  exact record_mem_candidates c before i middle j after

/-- The two zero coordinates used by the book reduction make the candidate
family nonempty even for a bridge with no actual leaves. -/
theorem bookProgram_attains_padded (c : ℚ) (qs : List BookPairBinaryMachine.Coeff) :
    ∃ p : Record,
      bookProgram (pair (rationalEntryBinaryCode c)
        (coeffListCode (qs ++ [(0, 0), (0, 0)]))) =
        recordCode p.first p.second p.data ∧
      p ∈ candidates c (qs ++ [(0, 0), (0, 0)]) ∧
      ∀ q ∈ candidates c (qs ++ [(0, 0), (0, 0)]),
        q.data.value ≤ p.data.value := by
  apply bookProgram_attains
  simp

end UnifiedPSD.BookPairMachineCorrectness
