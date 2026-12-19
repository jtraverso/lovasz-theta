/-
From openai/math (https://github.com/openai/math, commit d8a83e95f2784780115951f4e26343f0de305676),
file lean/OAI/Computability/MatchingCount/RecursiveBounds.lean.
Upstream authors: OpenAI.
Released under the Apache License 2.0; see audit/vendor-licenses/openai-math-LICENSE.txt.

MODIFIED FILE: import and namespace isolation only; the coding-independent
definitions and proofs are unchanged and the unary compiler is omitted.
Modifications: Copyright (c) 2026 Juan Pablo Traverso Gianini, released under the same license.
-/
import BinaryRecursiveEval

/-! # Invariants of the explicit recursion stack

The coding-independent definitions and proofs are adapted unchanged from
OAI/Computability/MatchingCount/RecursiveBounds.lean. The original unary
compiler is not imported and its source remains unchanged.
-/

namespace UnifiedPSD.BinaryRecursiveEval

variable {A B C : Type}

def CommandGood (K : ℕ) (PA : A → Prop) (PC : C → Prop) : Command A C → Prop
  | .call k a => k≤K ∧ PA a
  | .join c => PC c

def StateGood (K : ℕ) (PA : A → Prop) (PB : B → Prop) (PC : C → Prop) (s : State A B C) : Prop :=
  (∀ c∈s.1,CommandGood K PA PC c) ∧ (∀ b∈s.2,PB b)

lemma step_good (zero : B) (expand : A → Branch A B C) (combine : C → B → B → B)
    (K : ℕ) (PA : A → Prop) (PB : B → Prop) (PC : C → Prop)
    (hz : PB zero)
    (he : ∀ a,PA a → match expand a with | .leaf b => PB b | .fork c x y => PC c ∧ PA x ∧ PA y)
    (hc : ∀ c,PC c → ∀ x,PB x → ∀ y,PB y → PB (combine c x y))
    (s : State A B C) (hs : StateGood K PA PB PC s) :
    StateGood K PA PB PC (step zero expand combine s) := by
  rcases s with ⟨w,v⟩
  rcases hs with ⟨hw,hv⟩
  cases w with
  | nil => exact ⟨hw,hv⟩
  | cons cmd w =>
    have hw' : ∀ c∈w,CommandGood K PA PC c := fun c h => hw c (List.mem_cons_of_mem _ h)
    have hcmd := hw cmd List.mem_cons_self
    cases cmd with
    | call k a =>
      rcases hcmd with ⟨hk,ha⟩
      cases k with
      | zero =>
        exact ⟨hw',by simpa only [step,List.mem_cons,forall_eq_or_imp] using And.intro hz hv⟩
      | succ k =>
        have hh := he a ha
        cases h : expand a with
        | leaf b =>
          simp only [h] at hh
          simp only [step,h,StateGood]
          exact ⟨hw',by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro hh hv⟩
        | fork c x y =>
          simp only [h] at hh
          simp only [step,h,StateGood]
          refine ⟨?_,hv⟩
          intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl|rfl|rfl|hd
          · exact ⟨by omega,hh.2.1⟩
          · exact ⟨by omega,hh.2.2⟩
          · exact hh.1
          · exact hw' d hd
    | join c =>
      cases v with
      | nil => exact ⟨by simp [step],hv⟩
      | cons y v =>
        cases v with
        | nil => exact ⟨by simp [step],hv⟩
        | cons x v =>
          simp only [step,StateGood]
          refine ⟨hw',?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · exact hc c hcmd x (hv x (by simp)) y (hv y (by simp))
          · exact hv b (by simp [hb])

lemma step_length (zero : B) (expand : A → Branch A B C) (combine : C → B → B → B)
    (s : State A B C) :
    (step zero expand combine s).1.length+(step zero expand combine s).2.length ≤ s.1.length+s.2.length+2 := by
  rcases s with ⟨w,v⟩
  cases w with
  | nil => simp [step]
  | cons cmd w =>
    cases cmd with
    | call k a =>
      cases k with
      | zero => simp [step]; omega
      | succ k => cases h : expand a <;> simp [step,h] <;> omega
    | join c => cases v with
      | nil => simp [step]
      | cons y v => cases v <;> simp [step]; omega

lemma iterate_length (zero : B) (expand : A → Branch A B C) (combine : C → B → B → B)
    (s : State A B C) (j : ℕ) :
    ((step zero expand combine)^[j] s).1.length+((step zero expand combine)^[j] s).2.length ≤ s.1.length+s.2.length+2*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hh := step_length zero expand combine ((step zero expand combine)^[j] s)
    omega

lemma iterate_good (zero : B) (expand : A → Branch A B C) (combine : C → B → B → B)
    (K : ℕ) (PA : A → Prop) (PB : B → Prop) (PC : C → Prop)
    (hz : PB zero)
    (he : ∀ a,PA a → match expand a with | .leaf b => PB b | .fork c x y => PC c ∧ PA x ∧ PA y)
    (hc : ∀ c,PC c → ∀ x,PB x → ∀ y,PB y → PB (combine c x y))
    (s : State A B C) (hs : StateGood K PA PB PC s) (j : ℕ) :
    StateGood K PA PB PC ((step zero expand combine)^[j] s) := by
  induction j with
  | zero => exact hs
  | succ j ih => rw [Function.iterate_succ_apply']; exact step_good zero expand combine K PA PB PC hz he hc _ ih


end UnifiedPSD.BinaryRecursiveEval
