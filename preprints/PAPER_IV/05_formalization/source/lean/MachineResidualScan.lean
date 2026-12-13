import MaterializedScalingFlow

/-! # A concrete binary-machine residual predecessor scan

The first-success scan is implemented on right-nested binary list codes by a
verified FP step. A global state-length bound and the encoded input length as
iteration ruler instantiate Complexitylib's bounded-iteration theorem. The
result is an FP theorem for this complete serialized scan, including failed
candidates and malformed inputs, not a cost assigned to an abstract oracle.
-/

namespace UnifiedPSD.MachineResidualScan

open BeyondBethe Complexity

abbrev Word := List Bool

def accepted (pred : Word → Word) (word : Word) : Bool := (pred word).headD false

def optionCode : Option Word → Word
  | none => []
  | some word => true :: word

def step (pred : Word → Word) (state : Word) : Word :=
  let todo := machinePairFirst state
  let current := machineListHead todo
  machineIfEmpty todo state
    (machineIfHead (machineHeadBit (pred current))
      (pair [] (true :: current)) (pair (machineListTail todo) []))

theorem step_mem_FP {pred : Word → Word} (hp : pred ∈ FP) : step pred ∈ FP := by
  have ht : (fun state => machineListHead (machinePairFirst state)) ∈ FP :=
    machineCompose_mem_FP machinePairFirst_mem_FP machineListHead_mem_FP
  have hflag := machineCompose_mem_FP (machineCompose_mem_FP ht hp) machineHeadBit_mem_FP
  have hsome := machinePair_mem_FP (machineConst_mem_FP [])
    (machineCompose_mem_FP ht (machinePrepend_mem_FP true))
  have hnext := machinePair_mem_FP
    (machineCompose_mem_FP machinePairFirst_mem_FP machineListTail_mem_FP)
    (machineConst_mem_FP [])
  exact machineIfEmpty_mem_FP machinePairFirst_mem_FP id_mem_FP
    (machineIfHead_mem_FP hflag hsome hnext)

@[simp] theorem step_pack (pred : Word → Word) (todo result : Word) :
    step pred (pair todo result) =
      if todo = [] then pair todo result else
      if accepted pred (machineListHead todo) then
        pair [] (true :: machineListHead todo) else pair (machineListTail todo) [] := by
  cases todo with
  | nil => simp [step]
  | cons bit tail =>
      simp only [step, machinePairFirst_pair, machineIfEmpty_cons,
        List.cons_ne_nil, ite_false]
      cases hp : pred (machineListHead (bit :: tail)) with
      | nil => simp [accepted, hp]
      | cons b bs => cases b <;> simp [accepted, hp]

/-- Every step shortens a canonical packed state, on arbitrary input words. -/
theorem step_pack_length (pred : Word → Word) (todo result : Word) :
    (step pred (pair todo result)).length ≤ (pair todo result).length := by
  rw [step_pack]
  split_ifs with ht hp
  · exact le_rfl
  · have hhead := machinePairFirst_length_le todo
    have hpos : 0 < todo.length := List.length_pos_iff.mpr ht
    simp only [machineListHead] at *
    simp only [pair_length, List.length_nil, List.length_cons]
    omega
  · have htail := machinePairSecond_length_le todo
    simp only [machineListTail, pair_length, List.length_nil]
    omega

theorem step_pack_exists (pred : Word → Word) (todo result : Word) :
    ∃ next out, step pred (pair todo result) = pair next out := by
  rw [step_pack]
  split_ifs <;> exact ⟨_, _, rfl⟩

def init (word : Word) : Word := pair word []

theorem iterate_length (pred : Word → Word) (word : Word) (k : ℕ) :
    ((step pred)^[k] (init word)).length ≤ (init word).length := by
  have h : ∃ todo result, (step pred)^[k] (init word) = pair todo result ∧
      (pair todo result).length ≤ (init word).length := by
    induction k with
    | zero => exact ⟨word, [], rfl, le_rfl⟩
    | succ k ih =>
        obtain ⟨todo, result, heq, hlen⟩ := ih
        obtain ⟨next, out, hstep⟩ := step_pack_exists pred todo result
        refine ⟨next, out, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', heq, hstep]
        · rw [← hstep]
          exact (step_pack_length pred todo result).trans hlen
  obtain ⟨todo, result, heq, hlen⟩ := h
  exact heq ▸ hlen

def finalState (pred : Word → Word) (word : Word) : Word :=
  (step pred)^[word.length] (init word)

theorem finalState_mem_FP {pred : Word → Word} (hp : pred ∈ FP) : finalState pred ∈ FP := by
  have hi : init ∈ FP := machinePair_mem_FP id_mem_FP (machineConst_mem_FP [])
  exact Cobham.iterate_mem_FP (step_mem_FP hp) hi id_mem_FP hi
    (fun word k _ => iterate_length pred word k)

def findFirst (pred : Word → Word) (word : Word) : Word := machinePairSecond (finalState pred word)

theorem findFirst_mem_FP {pred : Word → Word} (hp : pred ∈ FP) : findFirst pred ∈ FP :=
  machineCompose_mem_FP (f := finalState pred) (g := machinePairSecond)
    (finalState_mem_FP hp) machinePairSecond_mem_FP

@[simp] theorem iterate_done (pred : Word → Word) (result : Word) (k : ℕ) :
    (step pred)^[k] (pair [] result) = pair [] result := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp

private theorem code_nonempty (word rest : Word) : pair word rest ≠ [] := by
  intro h
  have hh := congrArg List.length h
  simp at hh

private theorem iterate_list (pred : Word → Word) (xs : List Word) (k : ℕ)
    (hk : xs.length ≤ k) :
    (step pred)^[k] (pair (binaryListCode id xs) []) =
      pair [] (optionCode (xs.find? (accepted pred))) := by
  induction xs generalizing k with
  | nil => simp [binaryListCode, optionCode]
  | cons x xs ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
          have hrest : xs.length ≤ k := by simpa using hk
          rw [Function.iterate_succ_apply, step_pack]
          simp only [binaryListCode, id_eq, code_nonempty, ite_false,
            machineListHead, machineListTail, machinePairFirst_pair, machinePairSecond_pair]
          by_cases hp : accepted pred x = true
          · simp [hp, optionCode]
          · have hf : accepted pred x = false := by cases h : accepted pred x <;> simp_all
            simpa [hf] using ih k hrest

private theorem length_le_code (xs : List Word) : xs.length ≤ (binaryListCode id xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [binaryListCode, pair_length, List.length_cons]; omega

theorem findFirst_correct (pred : Word → Word) (xs : List Word) :
    findFirst pred (binaryListCode id xs) = optionCode (xs.find? (accepted pred)) := by
  simp only [findFirst, finalState, init]
  rw [iterate_list pred xs _ (length_le_code xs), machinePairSecond_pair]

/-- A candidate carries its vertex, capacity, signed flow and reachability bit. -/
structure Candidate where
  vertex : ℕ
  capacity : ℕ
  flow : ℤ
  reached : Bool

def candidateCode (x : Candidate) : Word :=
  pair x.vertex.bits (pair
    (pair (rawRatBinaryCode (rawRatOfRat (x.capacity : ℚ)))
      (rawRatBinaryCode (rawRatOfRat (x.flow : ℚ)))) [x.reached])

def candidateTest (word : Word) : Word :=
  let payload := machinePairSecond word
  machineIfHead (MaterializedScalingFlow.residualFlag (machinePairFirst payload))
    (machineHeadBit (machinePairSecond payload)) [false]

theorem candidateTest_mem_FP : candidateTest ∈ FP := by
  have hcomparison := machineCompose_mem_FP
    (machineCompose_mem_FP machinePairSecond_mem_FP machinePairFirst_mem_FP)
    MaterializedScalingFlow.residualFlag_mem_FP
  have hreach := machineCompose_mem_FP
    (machineCompose_mem_FP machinePairSecond_mem_FP machinePairSecond_mem_FP)
    machineHeadBit_mem_FP
  exact machineIfHead_mem_FP hcomparison hreach (machineConst_mem_FP [false])

@[simp] theorem candidateTest_code (x : Candidate) :
    candidateTest (candidateCode x) = [decide (x.flow < (x.capacity : ℤ)) && x.reached] := by
  simp only [candidateTest, candidateCode, machinePairSecond_pair, machinePairFirst_pair,
    MaterializedScalingFlow.residualFlag_correct, machineHeadBit_cons]
  by_cases h : x.flow < (x.capacity : ℤ) <;> simp [h]

def residualScan : Word → Word := findFirst candidateTest

theorem residualScan_mem_FP : residualScan ∈ FP := findFirst_mem_FP candidateTest_mem_FP

theorem residualScan_correct (xs : List Candidate) :
    residualScan (binaryListCode candidateCode xs) =
      optionCode ((xs.find? (fun x => decide (x.flow < (x.capacity : ℤ)) && x.reached)).map candidateCode) := by
  have hcode : binaryListCode candidateCode xs = binaryListCode id (xs.map candidateCode) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [binaryListCode, List.map_cons, ih, id_eq]
  rw [residualScan, hcode, findFirst_correct]
  clear hcode
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.find?_cons, accepted, candidateTest_code, List.headD_cons]
      cases hx : decide (x.flow < (x.capacity : ℤ)) && x.reached <;> simp_all

/-- The encoded scanner has the same first success as the counted materialized scan. -/
theorem residualScan_findCount (xs : List Candidate) :
    residualScan (binaryListCode candidateCode xs) =
      optionCode ((MaterializedResidualSearch.findCount
        (fun x => decide (x.flow < (x.capacity : ℤ)) && x.reached) xs).1.map candidateCode) := by
  rw [MaterializedResidualSearch.findCount_fst]
  exact residualScan_correct xs

end UnifiedPSD.MachineResidualScan
