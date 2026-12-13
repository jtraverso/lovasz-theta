import LeanPool.BeyondBethe.BeyondBethe.MachineRationalUnary
import LeanPool.BeyondBethe.BeyondBethe.MachineRationalCompare

/-! # Fixed rational programs compiled to verified polynomial-time bit machines

The cost assertion is `Complexity.FP`: a deterministic multitape Turing
machine with a proved polynomial bound in the input bitstring length.
It follows from the imported arithmetic machines and concrete composition
theorems, rather than a cost assigned to rational operations by definition.
-/

namespace UnifiedPSD.RationalExpressionMachine

open BeyondBethe Complexity

inductive Expr (n : ℕ) where
  | var (i : Fin n)
  | const (q : ℚ)
  | add (a b : Expr n)
  | mul (a b : Expr n)
  | neg (a : Expr n)
  | inv (a : Expr n)
  | iteLe (a b yes no : Expr n)

def eval {n : ℕ} (ρ : Fin n → ℚ) : Expr n → ℚ
  | .var i => ρ i
  | .const q => q
  | .add a b => eval ρ a + eval ρ b
  | .mul a b => eval ρ a * eval ρ b
  | .neg a => -eval ρ a
  | .inv a => (eval ρ a)⁻¹
  | .iteLe a b yes no => if eval ρ a ≤ eval ρ b then eval ρ yes else eval ρ no

def rawEval {n : ℕ} (ρ : Fin n → RawRat) : Expr n → RawRat
  | .var i => ρ i
  | .const q => rawRatOfRat q
  | .add a b => (rawEval ρ a).add (rawEval ρ b)
  | .mul a b => (rawEval ρ a).mul (rawEval ρ b)
  | .neg a => (rawEval ρ a).neg
  | .inv a => (rawEval ρ a).inv
  | .iteLe a b yes no =>
      if (rawEval ρ a).value ≤ (rawEval ρ b).value then rawEval ρ yes else rawEval ρ no

theorem rawEval_value {n : ℕ} (ρ : Fin n → RawRat) (e : Expr n) :
    (rawEval ρ e).value = eval (fun i => (ρ i).value) e := by
  induction e with
  | var i => rfl
  | const q => exact rawRatOfRat_value q
  | add a b ha hb => simp [rawEval, eval, ha, hb]
  | mul a b ha hb => simp [rawEval, eval, ha, hb]
  | neg a ha => simp [rawEval, eval, ha]
  | inv a ha => simp [rawEval, eval, ha]
  | iteLe a b yes no ha hb hy hn =>
      simp only [rawEval, eval, ha, hb]
      split <;> simp_all

def environmentCode : {n : ℕ} → (Fin n → RawRat) → List Bool
  | 0, _ => []
  | n + 1, ρ => pair (rawRatBinaryCode (ρ 0)) (environmentCode (fun i : Fin n => ρ i.succ))

def projectionCode : ℕ → List Bool → List Bool
  | 0, word => machinePairFirst word
  | k + 1, word => projectionCode k (machinePairSecond word)

theorem projectionCode_mem_FP (k : ℕ) : projectionCode k ∈ Complexity.FP := by
  induction k with
  | zero => exact machinePairFirst_mem_FP
  | succ k ih =>
      have h := machineCompose_mem_FP machinePairSecond_mem_FP ih
      exact h

theorem projectionCode_environment {n : ℕ} (ρ : Fin n → RawRat) (i : Fin n) :
    projectionCode i.val (environmentCode ρ) = rawRatBinaryCode (ρ i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [projectionCode, environmentCode]
      · simpa [projectionCode, environmentCode] using ih (fun j : Fin n => ρ j.succ) j

def compile {n : ℕ} : Expr n → List Bool → List Bool
  | .var i, word => projectionCode i.val word
  | .const q, _ => rawRatBinaryCode (rawRatOfRat q)
  | .add a b, word => machineRawRatAddCode (pair (compile a word) (compile b word))
  | .mul a b, word => machineRawRatMulCode (pair (compile a word) (compile b word))
  | .neg a, word => machineRawRatNegCode (compile a word)
  | .inv a, word => machineRawRatInvCode (compile a word)
  | .iteLe a b yes no, word =>
      machineIfHead (machineRawRatLeBit (pair (compile a word) (compile b word)))
        (compile yes word) (compile no word)

theorem compile_mem_FP {n : ℕ} (e : Expr n) : compile e ∈ Complexity.FP := by
  induction e with
  | var i => exact projectionCode_mem_FP i.val
  | const q => exact machineConst_mem_FP _
  | add a b ha hb =>
      have hpair := machinePair_mem_FP ha hb
      have h := machineCompose_mem_FP hpair machineRawRatAddCode_mem_FP
      exact h
  | mul a b ha hb =>
      have hpair := machinePair_mem_FP ha hb
      have h := machineCompose_mem_FP hpair machineRawRatMulCode_mem_FP
      exact h
  | neg a ha =>
      have h := machineCompose_mem_FP ha machineRawRatNegCode_mem_FP
      exact h
  | inv a ha =>
      have h := machineCompose_mem_FP ha machineRawRatInvCode_mem_FP
      exact h
  | iteLe a b yes no ha hb hy hn =>
      have hpair := machinePair_mem_FP ha hb
      have hflag := machineCompose_mem_FP hpair machineRawRatLeBit_mem_FP
      have h := machineIfHead_mem_FP hflag hy hn
      exact h

theorem compile_spec {n : ℕ} (e : Expr n) (ρ : Fin n → RawRat) :
    compile e (environmentCode ρ) = rawRatBinaryCode (rawEval ρ e) := by
  induction e with
  | var i => exact projectionCode_environment ρ i
  | const q => rfl
  | add a b ha hb => simp [compile, rawEval, ha, hb, machineRawRatAddCode_encode]
  | mul a b ha hb => simp [compile, rawEval, ha, hb, machineRawRatMulCode_encode]
  | neg a ha => simp [compile, rawEval, ha, machineRawRatNegCode_encode]
  | inv a ha => simp [compile, rawEval, ha, machineRawRatInvCode_encode]
  | iteLe a b yes no ha hb hy hn =>
      simp only [compile, ha, hb, hy, hn, machineRawRatLeBit_encode, rawEval]
      by_cases h : (rawEval ρ a).value ≤ (rawEval ρ b).value <;> simp [h]

def canonicalCompile {n : ℕ} (e : Expr n) (word : List Bool) : List Bool :=
  machineNormalizeRawRatEntryCode (compile e word)

theorem canonicalCompile_mem_FP {n : ℕ} (e : Expr n) :
    canonicalCompile e ∈ Complexity.FP := by
  have h := machineCompose_mem_FP (compile_mem_FP e) machineNormalizeRawRatEntryCode_mem_FP
  exact h

theorem canonicalCompile_spec {n : ℕ} (e : Expr n) (ρ : Fin n → ℚ) :
    canonicalCompile e (environmentCode (fun i => rawRatOfRat (ρ i))) =
      rationalEntryBinaryCode (eval ρ e) := by
  rw [canonicalCompile, compile_spec, machineNormalizeRawRatEntryCode_encode,
    binaryNormalizeRawRat_eq_value, rawEval_value]
  simp only [rawRatOfRat_value]

def tupleCompile {n : ℕ} : List (Expr n) → List Bool → List Bool
  | [], _ => []
  | e :: es, word => pair (canonicalCompile e word) (tupleCompile es word)

theorem tupleCompile_mem_FP {n : ℕ} (es : List (Expr n)) :
    tupleCompile es ∈ Complexity.FP := by
  induction es with
  | nil => exact machineConst_mem_FP []
  | cons e es ih =>
      have h := machinePair_mem_FP (canonicalCompile_mem_FP e) ih
      exact h

theorem tupleCompile_spec {n : ℕ} (es : List (Expr n)) (ρ : Fin n → ℚ) :
    tupleCompile es (environmentCode (fun i => rawRatOfRat (ρ i))) =
      binaryListCode rationalEntryBinaryCode (es.map (eval ρ)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [tupleCompile, canonicalCompile_spec, ih, List.map_cons, binaryListCode]

end UnifiedPSD.RationalExpressionMachine
