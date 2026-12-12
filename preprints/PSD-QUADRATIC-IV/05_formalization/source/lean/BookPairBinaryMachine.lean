import ContextScanMachine
import RationalOracleMachine

/-! # A uniform binary machine for the triangular book-pair scan

The input is a rational coupling and a list of rational coefficient pairs.
The outer scan fixes one suffix; the inner scan visits strictly later
coordinates. The selected record carries the two suffixes and all six exact
rational oracle fields. The suffixes retain the positions needed for sparse
reconstruction, including repeated coefficient values.
-/

namespace UnifiedPSD.BookPairBinaryMachine

open BeyondBethe Complexity RationalExpressionMachine RationalOracleMachine
  PairRationalOracle

abbrev Coeff := ℚ × ℚ

def coeffCode (q : Coeff) : List Bool :=
  pair (rationalEntryBinaryCode q.1) (rationalEntryBinaryCode q.2)

def coeffListCode (qs : List Coeff) : List Bool := binaryListCode coeffCode qs

def dataCode (q : PairData) : List Bool := binaryListCode rationalEntryBinaryCode
  [q.u₁sq, q.u₂sq, q.v₁sq, q.v₂sq, q.dotsq, q.value]

def recordCode (is js : List Coeff) (q : PairData) : List Bool :=
  pair (coeffListCode is) (pair (coeffListCode js) (dataCode q))

def firstSuffix (word : List Bool) : List Bool := machinePairSecond (machinePairFirst word)
def secondSuffix (word : List Bool) : List Bool := machinePairSecond word
def firstCoeff (word : List Bool) : List Bool := machinePairFirst (firstSuffix word)
def secondCoeff (word : List Bool) : List Bool := machinePairFirst (secondSuffix word)
def couplingCode (word : List Bool) : List Bool := machinePairFirst (machinePairFirst word)

def oracleInput (word : List Bool) : List Bool :=
  pair (machinePairFirst (firstCoeff word))
    (pair (machinePairFirst (secondCoeff word))
      (pair (machinePairSecond (firstCoeff word))
        (pair (machinePairSecond (secondCoeff word)) (pair (couplingCode word) []))))

def pointProgram (word : List Bool) : List Bool :=
  pair (firstSuffix word) (pair (secondSuffix word) (pairProgram (oracleInput word)))

theorem firstSuffix_mem_FP : firstSuffix ∈ FP := by
  have h := machineCompose_mem_FP machinePairFirst_mem_FP machinePairSecond_mem_FP
  exact h

theorem secondSuffix_mem_FP : secondSuffix ∈ FP := machinePairSecond_mem_FP

theorem firstCoeff_mem_FP : firstCoeff ∈ FP := by
  have h := machineCompose_mem_FP firstSuffix_mem_FP machinePairFirst_mem_FP
  exact h

theorem secondCoeff_mem_FP : secondCoeff ∈ FP := by
  have h := machineCompose_mem_FP secondSuffix_mem_FP machinePairFirst_mem_FP
  exact h

theorem couplingCode_mem_FP : couplingCode ∈ FP := by
  have h := machineCompose_mem_FP machinePairFirst_mem_FP machinePairFirst_mem_FP
  exact h

theorem oracleInput_mem_FP : oracleInput ∈ FP := by
  have hc := machinePair_mem_FP couplingCode_mem_FP (machineConst_mem_FP [])
  have hb₂ := machineCompose_mem_FP secondCoeff_mem_FP machinePairSecond_mem_FP
  have h₃ := machinePair_mem_FP hb₂ hc
  have hb₁ := machineCompose_mem_FP firstCoeff_mem_FP machinePairSecond_mem_FP
  have h₂ := machinePair_mem_FP hb₁ h₃
  have ha₂ := machineCompose_mem_FP secondCoeff_mem_FP machinePairFirst_mem_FP
  have h₁ := machinePair_mem_FP ha₂ h₂
  have ha₁ := machineCompose_mem_FP firstCoeff_mem_FP machinePairFirst_mem_FP
  have h := machinePair_mem_FP ha₁ h₁
  exact h

theorem pointProgram_mem_FP : pointProgram ∈ FP := by
  have hdata := machineCompose_mem_FP oracleInput_mem_FP pairProgram_mem_FP
  have hinner := machinePair_mem_FP secondSuffix_mem_FP hdata
  have h := machinePair_mem_FP firstSuffix_mem_FP hinner
  exact h

def recordValueCode (word : List Bool) : List Bool :=
  projectionCode 5 (machinePairSecond (machinePairSecond word))

theorem recordValueCode_mem_FP : recordValueCode ∈ FP := by
  have htwo := machineCompose_mem_FP machinePairSecond_mem_FP machinePairSecond_mem_FP
  have h := machineCompose_mem_FP htwo (projectionCode_mem_FP 5)
  exact h

def selectRecord (word : List Bool) : List Bool :=
  let old := machinePairFirst word
  let fresh := machinePairSecond word
  machineIfEmpty fresh old (machineIfEmpty old fresh
    (machineIfHead (machineRawRatLeBit
      (pair (recordValueCode fresh) (recordValueCode old))) old fresh))

theorem selectRecord_mem_FP : selectRecord ∈ FP := by
  have hnew := machineCompose_mem_FP machinePairSecond_mem_FP recordValueCode_mem_FP
  have hold := machineCompose_mem_FP machinePairFirst_mem_FP recordValueCode_mem_FP
  have hinput := machinePair_mem_FP hnew hold
  have htest := machineCompose_mem_FP hinput machineRawRatLeBit_mem_FP
  have hcompare := machineIfHead_mem_FP htest machinePairFirst_mem_FP machinePairSecond_mem_FP
  have holdEmpty := machineIfEmpty_mem_FP machinePairFirst_mem_FP machinePairSecond_mem_FP hcompare
  have h := machineIfEmpty_mem_FP machinePairSecond_mem_FP machinePairFirst_mem_FP holdEmpty
  exact h

theorem selectRecord_length (old fresh : List Bool) :
    (selectRecord (pair old fresh)).length ≤ max old.length fresh.length := by
  cases old with
  | nil => cases fresh <;> simp [selectRecord]
  | cons a old =>
    cases fresh with
    | nil => simp [selectRecord]
    | cons b fresh =>
      simpa only [selectRecord, machinePairFirst_pair, machinePairSecond_pair,
        machineIfEmpty_cons, machineIfHead] using
        Cobham.selectHead_length_le
          (machineRawRatLeBit (pair (recordValueCode (b :: fresh))
            (recordValueCode (a :: old)))) (a :: old) (b :: fresh)

def rowInitial (word : List Bool) : List Bool :=
  pair word (machinePairSecond (machinePairSecond word))

def rowProgram (word : List Bool) : List Bool :=
  ContextScanMachine.scan pointProgram selectRecord (rowInitial word)

theorem rowProgram_mem_FP : rowProgram ∈ FP := by
  have htail := machineCompose_mem_FP machinePairSecond_mem_FP machinePairSecond_mem_FP
  have hinitial := machinePair_mem_FP id_mem_FP htail
  have hscan := ContextScanMachine.scan_mem_FP pointProgram_mem_FP selectRecord_mem_FP selectRecord_length
  have h := machineCompose_mem_FP hinitial hscan
  exact h

def bookProgram : List Bool → List Bool :=
  ContextScanMachine.scan rowProgram selectRecord

theorem bookProgram_mem_FP : bookProgram ∈ FP := by
  have h := ContextScanMachine.scan_mem_FP rowProgram_mem_FP selectRecord_mem_FP selectRecord_length
  exact h

theorem rawRatOfRat_code (q : ℚ) :
    rawRatBinaryCode (rawRatOfRat q) = rationalEntryBinaryCode q := rfl

theorem pointProgram_spec (c : ℚ) (i j : Coeff) (is js : List Coeff) :
    pointProgram (pair (pair (rationalEntryBinaryCode c) (coeffListCode (i :: is)))
      (coeffListCode (j :: js))) =
    recordCode (i :: is) (j :: js) (pairOracle i.1 j.1 i.2 j.2 c) := by
  have hinput : oracleInput
      (pair (pair (rationalEntryBinaryCode c) (coeffListCode (i :: is)))
        (coeffListCode (j :: js))) =
      environmentCode (fun k : Fin 5 => rawRatOfRat (![i.1, j.1, i.2, j.2, c] k)) := by
    simp [oracleInput, firstCoeff, secondCoeff, firstSuffix, secondSuffix,
      couplingCode, coeffListCode, coeffCode, binaryListCode, environmentCode,
      rawRatOfRat_code]
  unfold pointProgram
  rw [hinput, pairProgram_spec]
  simp [firstSuffix, secondSuffix, recordCode, dataCode]

theorem recordValueCode_spec (is js : List Coeff) (q : PairData) :
    recordValueCode (recordCode is js q) = rationalEntryBinaryCode q.value := by
  simp [recordValueCode, recordCode, dataCode, binaryListCode, projectionCode]

theorem recordCode_ne_nil (is js : List Coeff) (q : PairData) :
    recordCode is js q ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [recordCode, pair_length, List.length_nil] at hlen
  omega

theorem selectRecord_spec (is js ks ls : List Coeff) (p q : PairData) :
    selectRecord (pair (recordCode is js p) (recordCode ks ls q)) =
      if q.value ≤ p.value then recordCode is js p else recordCode ks ls q := by
  have hold := recordCode_ne_nil is js p
  have hfresh := recordCode_ne_nil ks ls q
  have he : ∀ test a b : List Bool, test ≠ [] → machineIfEmpty test a b = b := by
    intro test a b h
    cases test with
    | nil => exact False.elim (h rfl)
    | cons _ _ => simp
  simp only [selectRecord, machinePairFirst_pair, machinePairSecond_pair]
  rw [he _ _ _ hfresh, he _ _ _ hold, recordValueCode_spec, recordValueCode_spec,
    ← rawRatOfRat_code q.value, ← rawRatOfRat_code p.value, machineRawRatLeBit_encode]
  simp only [rawRatOfRat_value]
  by_cases h : q.value ≤ p.value <;> simp [h]

end UnifiedPSD.BookPairBinaryMachine
