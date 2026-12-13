import BinaryRecursiveInvariant
import BinaryOddMincut
import MaterializedOddMincut

/-! # The exact odd-cut recursion on an explicit bounded command stack

The generic command-stack evaluator executes the existing deterministic odd
cut routine. The already-proved terminal-cut counter bounds its real stack
transitions by 3n. Stored capacities retain their total-mass bound at every
pending command and join, including both contracted branches.
-/

namespace UnifiedPSD.BinaryOddRecursion

open OAI.BinaryMatching OAI.BinaryMatching.CutAlgebra OAI.BinaryMatching.OddCutParity
open BinaryRecursiveEval
open MaterializedOddMincut (mass)

abbrev Arg (n : ℕ) := (Fin n → Fin n → ℕ) × Finset (Fin n)
abbrev Join (n : ℕ) := (Fin n → Fin n → ℕ) × (Finset (Fin n) × (Fin n × Fin n))

variable {n : ℕ}

def expand (a : Arg n) : Branch (Arg n) (Finset (Fin n)) (Join n) :=
  let A := BinaryTerminalMincut.terminalCut a.1 a.2
  if OddSide a.2 A then .leaf A else
    match BinaryOddMincut.outside A, BinaryOddMincut.outside Aᶜ with
    | some r, some q => .fork (a.1, A, r, q)
      (push a.1 (contractMap A r), A ∩ a.2)
      (push a.1 (contractMap Aᶜ q), Aᶜ ∩ a.2)
    | _, _ => .leaf ∅

def combine (j : Join n) (X Y : Finset (Fin n)) : Finset (Fin n) :=
  BinaryOddMincut.cheaper j.1 (lift (contractMap j.2.1 j.2.2.1) X)
    (lift (contractMap j.2.1ᶜ j.2.2.2) Y)

theorem value_eq (k : ℕ) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    BinaryRecursiveEval.value ∅ expand combine k (c,U) = BinaryOddMincut.recurse k c U := by
  induction k generalizing c U with
  | zero => rfl
  | succ k ih =>
      simp only [BinaryRecursiveEval.value, expand, BinaryOddMincut.recurse]
      by_cases ho : OddSide U (BinaryTerminalMincut.terminalCut c U)
      · simp only [ho, ite_true]
      · simp only [ho, ite_false]
        cases hr : BinaryOddMincut.outside (BinaryTerminalMincut.terminalCut c U) <;>
          cases hq : BinaryOddMincut.outside ((BinaryTerminalMincut.terminalCut c U)ᶜ) <;>
          simp only [combine, ih]

theorem cost_count (k : ℕ) (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) :
    BinaryRecursiveEval.cost expand k (c,U) ≤ 3 * (BinaryOddMincut.countedRecurse k c U).2 + 1 := by
  induction k generalizing c U with
  | zero => simp [BinaryRecursiveEval.cost, BinaryOddMincut.countedRecurse]
  | succ k ih =>
      simp only [BinaryRecursiveEval.cost, expand, BinaryOddMincut.countedRecurse]
      by_cases ho : OddSide U (BinaryTerminalMincut.terminalCut c U)
      · simp only [ho, ite_true]
        norm_num
      · simp only [ho, ite_false]
        cases hr : BinaryOddMincut.outside (BinaryTerminalMincut.terminalCut c U) with
        | none => norm_num
        | some r =>
            cases hq : BinaryOddMincut.outside (BinaryTerminalMincut.terminalCut c U)ᶜ with
            | none => norm_num
            | some q =>
                simp only
                have hx := ih (push c (contractMap (BinaryTerminalMincut.terminalCut c U) r))
                  (BinaryTerminalMincut.terminalCut c U ∩ U)
                have hy := ih (push c (contractMap (BinaryTerminalMincut.terminalCut c U)ᶜ q))
                  ((BinaryTerminalMincut.terminalCut c U)ᶜ ∩ U)
                omega

theorem cost_bound (c : Fin n → Fin n → ℕ) (U : Finset (Fin n))
    (he : Even U.card) (hU : 2 ≤ U.card) : BinaryRecursiveEval.cost expand U.card (c,U) ≤ 3*n := by
  have h := cost_count U.card c U
  have hc := BinaryOddMincut.countedRecurse_calls U.card c U he hU le_rfl
  have hn := Finset.card_le_univ U
  simp only [Fintype.card_fin] at hn
  omega

theorem run_exact (c : Fin n → Fin n → ℕ) (U : Finset (Fin n))
    (he : Even U.card) (hU : 2 ≤ U.card) :
    (BinaryRecursiveEval.step ∅ expand combine)^[3*n] ([.call U.card (c,U)], []) =
      ([], [BinaryOddMincut.oddCut c U]) := by
  rw [BinaryRecursiveEval.runs_extra ∅ expand combine U.card (c,U) (3*n) (cost_bound c U he hU), value_eq]
  rfl

def ArgGood (M : ℕ) (a : Arg n) : Prop := mass a.1 ≤ M
def JoinGood (M : ℕ) (j : Join n) : Prop := mass j.1 ≤ M

theorem expand_good (M : ℕ) (a : Arg n) (ha : ArgGood M a) :
    match expand a with
    | .leaf _ => True
    | .fork j x y => JoinGood M j ∧ ArgGood M x ∧ ArgGood M y := by
  rcases a with ⟨c,U⟩
  by_cases ho : OddSide U (BinaryTerminalMincut.terminalCut c U)
  · simp only [expand, ho, ite_true]
  · simp only [expand, ho, ite_false]
    cases hr : BinaryOddMincut.outside (BinaryTerminalMincut.terminalCut c U) <;>
      cases hq : BinaryOddMincut.outside ((BinaryTerminalMincut.terminalCut c U)ᶜ)
    · trivial
    · trivial
    · trivial
    · refine ⟨ha, ?_, ?_⟩ <;>
        exact (MaterializedOddMincut.mass_push_le c _).trans ha

theorem states_good (c : Fin n → Fin n → ℕ) (U : Finset (Fin n)) (j : ℕ) :
    StateGood n (ArgGood (mass c)) (fun _ : Finset (Fin n) => True) (JoinGood (mass c))
      ((BinaryRecursiveEval.step ∅ expand combine)^[j] ([.call U.card (c,U)], [])) := by
  apply BinaryRecursiveEval.iterate_good
  · trivial
  · intro a ha
    have h := expand_good (n := n) (mass c) a ha
    cases he : expand a with
    | leaf b => trivial
    | fork j x y => simpa only [he] using h
  · intros; trivial
  · constructor
    · intro cmd hcmd
      simp only [List.mem_singleton] at hcmd
      subst cmd
      refine ⟨?_, le_rfl⟩
      simpa using Finset.card_le_univ U
    · simp

end UnifiedPSD.BinaryOddRecursion
