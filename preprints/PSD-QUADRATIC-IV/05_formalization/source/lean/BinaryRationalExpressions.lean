import RationalOracleMachine
import OAI.Combinatorics.KMedianRecovery.Encoding.Words
import OAI.Combinatorics.KMedianRecovery.Encoding.OptionEncode

/-! # Rational expression programs in the stack-machine binary model

This compiler reuses the checked oracle expressions while normalizing every
rational arithmetic result. It permits direct composition with the binary
matching and graph-preprocessing machines, without assuming an equivalence
between two different Turing-machine libraries.
-/

namespace UnifiedPSD.BinaryRationalExpressions

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open RationalExpressionMachine PairRationalOracle

abbrev Word := List Bool

noncomputable def environment {n : ℕ} (word : Word) (i : Fin n) : ℚ :=
  BinaryRational.decode (Lookup.run (pairBits (i.val.bits,word)))

def environmentCode {n : ℕ} (ρ : Fin n → ℚ) : Word := RationalMatrix.rowEncode ρ

theorem environment_code {n : ℕ} (ρ : Fin n → ℚ) :
    environment (environmentCode ρ) = ρ := by
  funext i
  simp only [environment,environmentCode,RationalMatrix.rowEncode_eq,lookup_ofFn,
    BinaryRational.decode_encode]

noncomputable def compile {n : ℕ} (e : Expr n) (word : Word) : Word :=
  BinaryRational.encode (eval (environment word) e)

noncomputable def compile_computes {n : ℕ} (e : Expr n) : PolyComputes (compile e) := by
  induction e with
  | var i =>
    exact RatOps.ofWords (((const_computes i.val.bits).pair id_computes).comp Lookup.run_computes)
  | const q => exact RatOps.const q
  | add a b ha hb => exact RatOps.add ha hb
  | mul a b ha hb => exact RatOps.mul ha hb
  | neg a ha => exact RatOps.neg ha
  | inv a ha => exact RatOps.inv ha
  | iteLe a b yes no ha hb hy hn =>
    have hc : PolyComputes (fun word =>
        [decide (eval (environment word) a ≤ eval (environment word) b)]) := by
      have h := (ha.pair hb).comp BinaryRational.leWords_computes
      simpa only [Function.comp_def,compile,BinaryRational.leWords_pair] using h
    have h := hc.cond hy hn
    change PolyComputes (fun word => BinaryRational.encode
      (if eval (environment word) a ≤ eval (environment word) b then
        eval (environment word) yes else eval (environment word) no))
    simpa only [compile,decide_eq_true_eq,apply_ite] using h

theorem compile_spec {n : ℕ} (e : Expr n) (ρ : Fin n → ℚ) :
    compile e (environmentCode ρ) = BinaryRational.encode (eval ρ e) := by
  rw [compile,environment_code]

noncomputable def tupleCompile {n : ℕ} (es : List (Expr n)) (word : Word) : Word :=
  WordList.encode (es.map (fun e => compile e word))

noncomputable def tupleCompile_computes {n : ℕ} (es : List (Expr n)) :
    PolyComputes (tupleCompile es) := by
  induction es with
  | nil => exact const_computes []
  | cons e es ih => exact cons_computes (compile_computes e) ih

theorem tupleCompile_spec {n : ℕ} (es : List (Expr n)) (ρ : Fin n → ℚ) :
    tupleCompile es (environmentCode ρ) =
      RationalArray.encode (es.map (eval ρ)) := by
  simp only [tupleCompile,compile_spec,RationalArray.encode,List.map_map,Function.comp_def]

noncomputable def pairProgram : Word → Word := tupleCompile RationalOracleMachine.pairExpressions

noncomputable def pairProgram_computes : PolyComputes pairProgram :=
  tupleCompile_computes RationalOracleMachine.pairExpressions

theorem pairProgram_spec (a₁ a₂ b₁ b₂ c : ℚ) :
    pairProgram (environmentCode ![a₁,a₂,b₁,b₂,c]) =
      RationalArray.encode
        [(pairOracle a₁ a₂ b₁ b₂ c).u₁sq,(pairOracle a₁ a₂ b₁ b₂ c).u₂sq,
          (pairOracle a₁ a₂ b₁ b₂ c).v₁sq,(pairOracle a₁ a₂ b₁ b₂ c).v₂sq,
          (pairOracle a₁ a₂ b₁ b₂ c).dotsq,(pairOracle a₁ a₂ b₁ b₂ c).value] := by
  rw [pairProgram,tupleCompile_spec]
  simp [RationalOracleMachine.pairExpressions,pairOracle,eval]

end UnifiedPSD.BinaryRationalExpressions
