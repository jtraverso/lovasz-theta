import BinaryFiniteBool
import NatThresholdBisection

/-! # Polynomial binary implementation of natural threshold bisection

The bounded loop uses the actual input length as its iteration counter.
The existing bisection query theorem discharges that bound. No monotonicity
or correctness assumption is needed for equality to the executed search.
-/

namespace UnifiedPSD.BinaryThresholdSearch
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open BinaryFiniteBool

attribute [local irreducible] BoundedIteration.polynomialRun

def input (ctx : Word) (lo hi : ℕ) : Word := pairBits (ctx,pairBits (lo.bits,hi.bits))
def contextWord : Word → Word := extractPrefix
def lowerWord : Word → Word := extractPrefix ∘ discardPrefix
def upperWord : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def contextWord_computes : PolyComputes contextWord := extractPrefix_computes
noncomputable def lowerWord_computes : PolyComputes lowerWord := discardPrefix_computes.comp extractPrefix_computes
noncomputable def upperWord_computes : PolyComputes upperWord := discardPrefix_computes.comp discardPrefix_computes

def midpoint (x : Word) : Word :=
  (value (lowerWord x)+(value (upperWord x)-value (lowerWord x))/2).bits
noncomputable def midpoint_computes : PolyComputes midpoint := by
  have hhalf := NatOps.div (NatOps.sub upperWord_computes lowerWord_computes)
    (const_computes (2:ℕ).bits)
  have h := NatOps.add lowerWord_computes hhalf
  change PolyComputes (fun x => (value (lowerWord x)+(value (upperWord x)-value (lowerWord x))/2).bits)
  simpa only [value_bits] using h

def canStep (x : Word) : Bool := decide (value (lowerWord x)+1 < value (upperWord x))
noncomputable def canStep_computes : PolyComputes (fun x => [canStep x]) := by
  have h := not_computes (NatOps.le upperWord_computes
    (NatOps.add lowerWord_computes (const_computes (1:ℕ).bits)))
  simpa only [canStep,value_bits,← decide_not,not_le] using h

def question (x : Word) : Word := pairBits (contextWord x,midpoint x)
noncomputable def question_computes : PolyComputes question := contextWord_computes.pair midpoint_computes
noncomputable def answer (test : Word → Word) (x : Word) : Bool := decodeBit (test (question x))
noncomputable def answer_computes {test : Word → Word} (ht : PolyComputes test) :
    PolyComputes (fun x => [answer test x]) := readBit_computes (question_computes.comp ht)

noncomputable def step (test : Word → Word) (x : Word) : Word :=
  if canStep x then
    if answer test x then pairBits (contextWord x,pairBits (midpoint x,upperWord x))
    else pairBits (contextWord x,pairBits (lowerWord x,midpoint x))
  else x
noncomputable def step_computes {test : Word → Word} (ht : PolyComputes test) : PolyComputes (step test) :=
  canStep_computes.cond
    ((answer_computes ht).cond (contextWord_computes.pair (midpoint_computes.pair upperWord_computes))
      (contextWord_computes.pair (lowerWord_computes.pair midpoint_computes))) id_computes

def next (test : ℕ → Bool) (bounds : ℕ × ℕ) : ℕ × ℕ :=
  let lo := bounds.1
  let hi := bounds.2
  if lo+1 < hi then
    let mid := lo+(hi-lo)/2
    if test mid then (mid,hi) else (lo,mid)
  else bounds

theorem step_input (ctx : Word) (test : Word → Word) (pred : ℕ → Bool)
    (ht : ∀ k,test (pairBits (ctx,k.bits)) = [pred k]) (lo hi : ℕ) :
    step test (input ctx lo hi) = input ctx (next pred (lo,hi)).1 (next pred (lo,hi)).2 := by
  simp only [step,canStep,answer,question,midpoint,contextWord,lowerWord,upperWord,input,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,ht,decodeBit_single,
    decide_eq_true_eq,next]
  split_ifs <;> rfl

theorem next_bounds (test : ℕ → Bool) (lo hi : ℕ) :
    (next test (lo,hi)).1 ≤ max lo hi ∧ (next test (lo,hi)).2 ≤ max lo hi := by
  unfold next
  dsimp only
  split_ifs with hstep htest
  · have hm : lo+(hi-lo)/2 ≤ hi := by omega
    exact ⟨hm.trans (le_max_right _ _),le_max_right _ _⟩
  · have hm : lo+(hi-lo)/2 ≤ hi := by omega
    exact ⟨le_max_left _ _,hm.trans (le_max_right _ _)⟩
  · exact ⟨le_max_left _ _,le_max_right _ _⟩

theorem iterate_bounds (test : ℕ → Bool) (lo hi k : ℕ) :
    ((next test)^[k] (lo,hi)).1 ≤ max lo hi ∧ ((next test)^[k] (lo,hi)).2 ≤ max lo hi := by
  induction k with
  | zero => exact ⟨le_max_left _ _,le_max_right _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hb := next_bounds test ((next test)^[k] (lo,hi)).1 ((next test)^[k] (lo,hi)).2
    exact ⟨hb.1.trans (max_le ih.1 ih.2),hb.2.trans (max_le ih.1 ih.2)⟩

theorem iterate_search (test : ℕ → Bool) (lo hi k : ℕ)
    (hk : (NatThresholdBisection.search test lo hi).2 ≤ k) :
    ((next test)^[k] (lo,hi)).1 = (NatThresholdBisection.search test lo hi).1 := by
  by_cases hstep : lo+1 < hi
  · let mid := lo+(hi-lo)/2
    have hlm : lo < mid := by dsimp only [mid]; omega
    have hmh : mid < hi := by dsimp only [mid]; omega
    by_cases ht : test mid = true
    · have hnext : next test (lo,hi) = (mid,hi) := by simp only [next,hstep,ite_true,show lo+(hi-lo)/2=mid from rfl,ht]
      rw [NatThresholdBisection.search] at hk ⊢
      simp only [hstep,ite_true,show lo+(hi-lo)/2=mid from rfl,ht] at hk ⊢
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply,hnext]
        exact iterate_search test mid hi k (by omega)
    · have hfalse : test mid = false := Bool.eq_false_iff.mpr ht
      have hnext : next test (lo,hi) = (lo,mid) := by simp only [next,hstep,ite_true,show lo+(hi-lo)/2=mid from rfl,hfalse,Bool.false_eq_true,ite_false]
      rw [NatThresholdBisection.search] at hk ⊢
      simp only [hstep,ite_true,show lo+(hi-lo)/2=mid from rfl,hfalse,Bool.false_eq_true,ite_false] at hk ⊢
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply,hnext]
        exact iterate_search test lo mid k (by omega)
  · have hn : next test (lo,hi) = (lo,hi) := by simp only [next,hstep,ite_false]
    rw [Function.iterate_fixed hn,NatThresholdBisection.search]
    simp only [hstep,ite_false]
termination_by hi-lo
decreasing_by all_goals omega

theorem iterate_input (ctx : Word) (test : Word → Word) (pred : ℕ → Bool)
    (ht : ∀ k,test (pairBits (ctx,k.bits)) = [pred k]) (lo hi k : ℕ) :
    (step test)^[k] (input ctx lo hi) =
      input ctx ((next pred)^[k] (lo,hi)).1 ((next pred)^[k] (lo,hi)).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,step_input ctx test pred ht,Function.iterate_succ_apply']

theorem iterate_length (ctx : Word) (test : Word → Word) (pred : ℕ → Bool)
    (ht : ∀ k,test (pairBits (ctx,k.bits)) = [pred k]) (lo hi k : ℕ) :
    ((step test)^[k] (input ctx lo hi)).length ≤ 4*(input ctx lo hi).length+4 := by
  rw [iterate_input ctx test pred ht]
  have hb := iterate_bounds pred lo hi k
  have h0 := Nat.size_le_size hb.1
  have h1 := Nat.size_le_size hb.2
  have hm : (max lo hi).size ≤ lo.size+hi.size := by
    by_cases hh : lo ≤ hi
    · rw [max_eq_right hh]; omega
    · rw [max_eq_left (le_of_not_ge hh)]; omega
  simp only [input,pairBits_length,Nat.size_eq_bits_len]
  omega

noncomputable def run (test : Word → Word) : Word → Word :=
  lowerWord ∘ BoundedIteration.polynomialRun (step test) Polynomial.X (4*Polynomial.X+4)
noncomputable def run_computes {test : Word → Word} (ht : PolyComputes test) : PolyComputes (run test) :=
  (BoundedIteration.polynomialRun_computes (step_computes ht) Polynomial.X (4*Polynomial.X+4)).comp
    lowerWord_computes

theorem run_input (ctx : Word) (test : Word → Word) (pred : ℕ → Bool)
    (ht : ∀ k,test (pairBits (ctx,k.bits)) = [pred k]) (lo hi : ℕ) :
    run test (input ctx lo hi) = (NatThresholdBisection.search pred lo hi).1.bits := by
  have hq : (NatThresholdBisection.search pred lo hi).2 ≤ (input ctx lo hi).length := by
    have hc := NatThresholdBisection.search_queries pred lo hi
    have hb : Nat.clog 2 (hi-lo) ≤ hi.size :=
      Nat.clog_le_of_le_pow ((Nat.sub_le hi lo).trans (Nat.le_of_lt (Nat.lt_size_self hi)))
    simp only [input,pairBits_length,Nat.size_eq_bits_len]
    omega
  have he := BoundedIteration.polynomialRun_eq (step test) Polynomial.X (4*Polynomial.X+4)
    (input ctx lo hi) (by
      intro k _
      simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
        using iterate_length ctx test pred ht lo hi k)
  simp only [run,Function.comp_apply,he,Polynomial.eval_X]
  rw [iterate_input ctx test pred ht]
  simp only [lowerWord,Function.comp_apply,input,extractPrefix_pairBits,discardPrefix_pairBits]
  exact congrArg Nat.bits (iterate_search pred lo hi (input ctx lo hi).length hq)

end UnifiedPSD.BinaryThresholdSearch
