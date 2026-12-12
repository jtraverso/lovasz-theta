import PairMatrixBridge

/-! An executable separator for the relaxed weighted perfect-matching
system. The exponentially many odd subsets are handled by the proved
minimum odd-cut program, not by listing them. -/

open scoped BigOperators

namespace UnifiedPSD.RationalMatchingSeparation

open OAI.BinaryMatching PairMatrixBridge

variable {n : ℕ}

def degree (x : Pair n → ℚ) (v : Fin n) : ℚ :=
  ∑ e, if e.val.1 = v ∨ e.val.2 = v then x e else 0

def score (w : Pair n → ℤ) (x : Pair n → ℚ) : ℚ := ∑ e, (w e : ℚ) * x e

inductive Constraint (n : ℕ)
  | lower (e : Pair n)
  | upper (e : Pair n)
  | degreeLower (v : Fin n)
  | degreeUpper (v : Fin n)
  | objective
  | oddCut (S : Finset (Fin n))
  deriving DecidableEq

def Admissible : Constraint n → Prop
  | .oddCut S => Odd S.card
  | _ => True

def Holds (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) : Constraint n → Prop
  | .lower e => 0 ≤ x e
  | .upper e => x e ≤ 1
  | .degreeLower v => 1 - ε ≤ degree x v
  | .degreeUpper v => degree x v ≤ 1 + ε
  | .objective => (K : ℚ) - 1/4 ≤ score w x
  | .oddCut S => 1 - ε ≤ cut x S

instance (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) (r : Constraint n) :
    Decidable (Holds ε w K x r) := by
  cases r <;> unfold Holds <;> infer_instance

def edgeList (n : ℕ) : List (Pair n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j => if h : i < j then some ⟨(i,j),h⟩ else none

theorem mem_edgeList (e : Pair n) : e ∈ edgeList n := by
  apply List.mem_flatMap.mpr
  refine ⟨e.val.1,by simp,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨e.val.2,by simp,?_⟩
  simp [e.property]

def basicList (n : ℕ) : List (Constraint n) :=
  ((edgeList n).flatMap fun e => [.lower e,.upper e]) ++
  ((List.finRange n).flatMap fun v => [.degreeLower v,.degreeUpper v]) ++ [.objective]

theorem lower_mem (e : Pair n) : Constraint.lower e ∈ basicList n := by
  simp only [basicList,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl (Or.inl ⟨e,mem_edgeList e,Or.inl rfl⟩)

theorem upper_mem (e : Pair n) : Constraint.upper e ∈ basicList n := by
  simp only [basicList,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl (Or.inl ⟨e,mem_edgeList e,Or.inr rfl⟩)

theorem degreeLower_mem (v : Fin n) : Constraint.degreeLower v ∈ basicList n := by
  simp only [basicList,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl (Or.inr ⟨v,by simp,Or.inl rfl⟩)

theorem degreeUpper_mem (v : Fin n) : Constraint.degreeUpper v ∈ basicList n := by
  simp only [basicList,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  exact Or.inl (Or.inr ⟨v,by simp,Or.inr rfl⟩)

theorem objective_mem : Constraint.objective ∈ basicList n := by simp [basicList]

theorem basic_admissible (r : Constraint n) (hr : r ∈ basicList n) : Admissible r := by
  cases r <;> first | trivial | simp [basicList] at hr

def BasicFeasible (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ v, 1 - ε ≤ degree x v ∧ degree x v ≤ 1 + ε) ∧
  (K : ℚ) - 1/4 ≤ score w x

def Feasible (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) : Prop :=
  BasicFeasible ε w K x ∧
    ∀ S : Finset (Fin n), Odd S.card → 1 - ε ≤ cut x S

theorem all_basic_iff (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) :
    (∀ r ∈ basicList n, Holds ε w K x r) ↔ BasicFeasible ε w K x := by
  constructor
  · intro h
    exact ⟨fun e => ⟨h _ (lower_mem e),h _ (upper_mem e)⟩,
      fun v => ⟨h _ (degreeLower_mem v),h _ (degreeUpper_mem v)⟩,
      h _ objective_mem⟩
  · intro h r hr
    cases r with
    | lower e => exact (h.1 e).1
    | upper e => exact (h.1 e).2
    | degreeLower v => exact (h.2.1 v).1
    | degreeUpper v => exact (h.2.1 v).2
    | objective => exact h.2.2
    | oddCut S => simp [basicList] at hr

def badBasic (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) : Option (Constraint n) :=
  (basicList n).find? (fun r => decide (¬ Holds ε w K x r))

theorem badBasic_none_iff (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) :
    badBasic ε w K x = none ↔ BasicFeasible ε w K x := by
  simpa only [badBasic,List.find?_eq_none,decide_eq_true_eq,not_not] using
    all_basic_iff ε w K x

theorem badBasic_some_spec (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ)
    (r : Constraint n) (hr : badBasic ε w K x = some r) :
    Admissible r ∧ ¬ Holds ε w K x r := by
  refine ⟨basic_admissible r (List.mem_of_find?_eq_some hr),?_⟩
  have hh : decide (¬ Holds ε w K x r) = true :=
    List.find?_some (p := fun q : Constraint n => decide (¬ Holds ε w K x q)) hr
  exact of_decide_eq_true hh

def separate (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ) : Option (Constraint n) :=
  match badBasic ε w K x with
  | some r => some r
  | none => (oddSeparator x (1 - ε)).map Constraint.oddCut

theorem separate_none_iff (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ)
    (heven : Even n) (hn : 2 ≤ n) :
    separate ε w K x = none ↔ Feasible ε w K x := by
  cases hb : badBasic ε w K x with
  | some r =>
    have hnfeas : ¬ BasicFeasible ε w K x := by
      intro h
      have hnone := (badBasic_none_iff ε w K x).mpr h
      simp [hb] at hnone
    simp only [separate,hb,Option.some_ne_none,Feasible]
    exact (iff_false_intro (fun h => hnfeas h.1)).symm
  | none =>
    have hbasic := (badBasic_none_iff ε w K x).mp hb
    have hnon : ∀ e, 0 ≤ x e := fun e => (hbasic.1 e).1
    simp only [separate,hb,Option.map_eq_none_iff,Feasible]
    rw [oddSeparator_none_iff x hnon heven hn]
    exact ⟨fun h => ⟨hbasic,h⟩,And.right⟩

theorem separate_some_spec (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ)
    (heven : Even n) (hn : 2 ≤ n) (r : Constraint n)
    (hr : separate ε w K x = some r) : Admissible r ∧ ¬ Holds ε w K x r := by
  cases hb : badBasic ε w K x with
  | some q =>
    have he : q = r := Option.some.inj (by simpa only [separate,hb] using hr)
    subst r
    exact badBasic_some_spec ε w K x q hb
  | none =>
    have hbasic := (badBasic_none_iff ε w K x).mp hb
    have hnon : ∀ e, 0 ≤ x e := fun e => (hbasic.1 e).1
    cases ho : oddSeparator x (1 - ε) with
    | none => simp [separate,hb,ho] at hr
    | some S =>
      have he : Constraint.oddCut S = r := Option.some.inj
        (by simpa only [separate,hb,ho,Option.map_some] using hr)
      subst r
      obtain ⟨hodd,hlt⟩ := oddSeparator_some_spec x hnon heven hn (1 - ε) S ho
      exact ⟨hodd,not_le_of_gt hlt⟩

/-- The returned label describes a literal rational affine inequality. -/
def coefficients (w : Pair n → ℤ) : Constraint n → Pair n → ℚ
  | .lower e => fun f => if f = e then -1 else 0
  | .upper e => fun f => if f = e then 1 else 0
  | .degreeLower v => fun e => if e.val.1 = v ∨ e.val.2 = v then -1 else 0
  | .degreeUpper v => fun e => if e.val.1 = v ∨ e.val.2 = v then 1 else 0
  | .objective => fun e => -(w e : ℚ)
  | .oddCut S => fun e => if cross S e then -1 else 0

def bound (ε : ℚ) (K : ℤ) : Constraint n → ℚ
  | .lower _ => 0
  | .upper _ => 1
  | .degreeLower _ => ε - 1
  | .degreeUpper _ => 1 + ε
  | .objective => 1/4 - (K : ℚ)
  | .oddCut _ => ε - 1

private theorem sum_ite_neg (x : Pair n → ℚ) (p : Pair n → Prop) [DecidablePred p] :
    (∑ e, if p e then -x e else 0) = -(∑ e, if p e then x e else 0) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

theorem holds_iff_row (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ)
    (r : Constraint n) :
    Holds ε w K x r ↔ (∑ e, coefficients w r e * x e) ≤ bound ε K r := by
  cases r with
  | lower e => simp [Holds,coefficients,bound,ite_mul]
  | upper e => simp [Holds,coefficients,bound,ite_mul]
  | degreeLower v =>
    simp only [Holds,coefficients,bound,ite_mul,neg_one_mul,zero_mul]
    rw [sum_ite_neg]
    change 1 - ε ≤ degree x v ↔ -(degree x v) ≤ ε - 1
    constructor <;> intro h <;> linarith
  | degreeUpper v => simp [Holds,coefficients,bound,ite_mul,degree]
  | objective =>
    simp only [Holds,coefficients,bound,neg_mul,Finset.sum_neg_distrib]
    change (K : ℚ) - 1/4 ≤ score w x ↔ -(score w x) ≤ 1/4 - (K : ℚ)
    constructor <;> intro h <;> linarith
  | oddCut S =>
    simp only [Holds,coefficients,bound,ite_mul,neg_one_mul,zero_mul]
    rw [sum_ite_neg]
    change 1 - ε ≤ cut x S ↔ -(cut x S) ≤ ε - 1
    constructor <;> intro h <;> linarith

theorem separate_some_row (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (x : Pair n → ℚ)
    (heven : Even n) (hn : 2 ≤ n) (r : Constraint n)
    (hr : separate ε w K x = some r) :
    Admissible r ∧ bound ε K r < ∑ e, coefficients w r e * x e := by
  obtain ⟨ha,hbad⟩ := separate_some_spec ε w K x heven hn r hr
  exact ⟨ha,lt_of_not_ge (fun hh => hbad ((holds_iff_row ε w K x r).mpr hh))⟩

end UnifiedPSD.RationalMatchingSeparation
