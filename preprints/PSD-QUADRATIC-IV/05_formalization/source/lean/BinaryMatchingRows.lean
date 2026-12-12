import BinaryMatchingContext
import BinaryGraphMask

/-! # Literal matching inequalities produced by a polynomial binary machine

Every coefficient and bound is computed from the encoded context and a
constraint label. The coordinate loop uses the actual explicit edge order.
This includes odd-cut rows once the cut mask has been produced by the
concrete odd-cut machine; no list of odd subsets is generated.
-/

namespace UnifiedPSD.BinaryMatchingRows

open OAI.BinaryMatching RationalMatchingCoordinates RationalMatchingSeparation
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool (wordEq wordEq_computes and_computes or_computes not_computes)
open BinaryGraphMask (maskCode member member_computes)

abbrev Word := List Bool
attribute [local irreducible] WordList.mapWith WordList.Indices.run WordList.Lookup.run
  BinaryPairCoordinates.run

variable {n : ℕ}

def kind : Constraint n → ℕ
  | .lower _ => 0
  | .upper _ => 1
  | .degreeLower _ => 2
  | .degreeUpper _ => 3
  | .objective => 4
  | .oddCut _ => 5

def payload : Constraint n → Word
  | .lower e => BinaryPairCoordinates.code e
  | .upper e => BinaryPairCoordinates.code e
  | .degreeLower v => v.val.bits
  | .degreeUpper v => v.val.bits
  | .objective => []
  | .oddCut S => maskCode S

def labelCode (r : Constraint n) : Word := pairBits ((kind r).bits, payload r)
def input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) : Word :=
  pairBits (BinaryMatchingContext.code ε w K, labelCode r)
def callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n)) : Word :=
  pairBits (input ε w K r, i.val.bits)

-- Coefficient input is pair(pair(context,label), coordinate index).
def context : Word → Word := extractPrefix ∘ extractPrefix
def label : Word → Word := discardPrefix ∘ extractPrefix
def tag : Word → Word := extractPrefix ∘ label
def data : Word → Word := discardPrefix ∘ label
def index : Word → Word := discardPrefix
noncomputable def context_computes : PolyComputes context := extractPrefix_computes.comp extractPrefix_computes
noncomputable def label_computes : PolyComputes label := extractPrefix_computes.comp discardPrefix_computes
noncomputable def tag_computes : PolyComputes tag := label_computes.comp extractPrefix_computes
noncomputable def data_computes : PolyComputes data := label_computes.comp discardPrefix_computes
noncomputable def index_computes : PolyComputes index := discardPrefix_computes

noncomputable def coordinates : Word → Word := BinaryPairCoordinates.run ∘ BinaryMatchingContext.order ∘ context
noncomputable def coordinates_computes : PolyComputes coordinates :=
  (context_computes.comp BinaryMatchingContext.order_computes).comp BinaryPairCoordinates.run_computes
noncomputable def coordinate (x : Word) : Word := Lookup.run (pairBits (index x, coordinates x))
noncomputable def coordinate_computes : PolyComputes coordinate :=
  (index_computes.pair coordinates_computes).comp Lookup.run_computes
noncomputable def weight (x : Word) : Word := Lookup.run
  (pairBits (index x, BinaryMatchingContext.weights (context x)))
noncomputable def weight_computes : PolyComputes weight :=
  (index_computes.pair (context_computes.comp BinaryMatchingContext.weights_computes)).comp Lookup.run_computes

@[simp] theorem context_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n)) :
    context (callback ε w K r i) = BinaryMatchingContext.code ε w K := by simp [context, callback, input]
@[simp] theorem label_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n)) :
    label (callback ε w K r i) = labelCode r := by simp [label, callback, input]
@[simp] theorem index_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n)) :
    index (callback ε w K r i) = i.val.bits := by simp [index, callback]
@[simp] theorem coordinate_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n)) :
    coordinate (callback ε w K r i) = BinaryPairCoordinates.code (coordinateEquiv n i) := by
  simp only [coordinate, coordinates, Function.comp_apply, context_callback, BinaryMatchingContext.order_code,
    BinaryPairCoordinates.run_ofFn, index_callback, lookup_ofFn]
@[simp] theorem weight_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n)) :
    weight (callback ε w K r i) = BinaryRational.encode (w (coordinateEquiv n i) : ℚ) := by
  simp only [weight, context_callback, BinaryMatchingContext.weights_code, RationalMatrix.rowEncode_eq,
    index_callback, lookup_ofFn]

def isKind (k : ℕ) (x : Word) : Bool := wordEq (pairBits (tag x, k.bits))
noncomputable def isKind_computes (k : ℕ) : PolyComputes (fun x => [isKind k x]) :=
  (tag_computes.pair (const_computes k.bits)).comp wordEq_computes
noncomputable def sameEdge (x : Word) : Bool := wordEq (pairBits (coordinate x, data x))
noncomputable def sameEdge_computes : PolyComputes (fun x => [sameEdge x]) :=
  (coordinate_computes.pair data_computes).comp wordEq_computes
noncomputable def incident (x : Word) : Bool :=
  wordEq (pairBits (extractPrefix (coordinate x), data x)) ||
    wordEq (pairBits (discardPrefix (coordinate x), data x))
noncomputable def incident_computes : PolyComputes (fun x => [incident x]) :=
  or_computes
    (((coordinate_computes.comp extractPrefix_computes).pair data_computes).comp wordEq_computes)
    (((coordinate_computes.comp discardPrefix_computes).pair data_computes).comp wordEq_computes)
noncomputable def leftMember (x : Word) : Bool := member (pairBits (data x, extractPrefix (coordinate x)))
noncomputable def rightMember (x : Word) : Bool := member (pairBits (data x, discardPrefix (coordinate x)))
noncomputable def leftMember_computes : PolyComputes (fun x => [leftMember x]) :=
  (data_computes.pair (coordinate_computes.comp extractPrefix_computes)).comp member_computes
noncomputable def rightMember_computes : PolyComputes (fun x => [rightMember x]) :=
  (data_computes.pair (coordinate_computes.comp discardPrefix_computes)).comp member_computes
noncomputable def crossing (x : Word) : Bool :=
  (leftMember x && !rightMember x) || (!leftMember x && rightMember x)
noncomputable def crossing_computes : PolyComputes (fun x => [crossing x]) :=
  or_computes (and_computes leftMember_computes (not_computes rightMember_computes))
    (and_computes (not_computes leftMember_computes) rightMember_computes)

noncomputable def indicator (p : Word → Bool) (q : ℚ) (x : Word) : Word :=
  if p x then BinaryRational.encode q else BinaryRational.encode 0
noncomputable def indicator_computes {p : Word → Bool} (hp : PolyComputes (fun x => [p x])) (q : ℚ) :
    PolyComputes (indicator p q) := hp.cond (const_computes (BinaryRational.encode q))
      (const_computes (BinaryRational.encode 0))
noncomputable def coefficient (x : Word) : Word :=
  if isKind 0 x then indicator sameEdge (-1) x else
  if isKind 1 x then indicator sameEdge 1 x else
  if isKind 2 x then indicator incident (-1) x else
  if isKind 3 x then indicator incident 1 x else
  if isKind 4 x then BinaryRational.encode (-BinaryRational.decode (weight x)) else
    indicator crossing (-1) x
noncomputable def coefficient_computes : PolyComputes coefficient :=
  (isKind_computes 0).cond (indicator_computes sameEdge_computes (-1))
    ((isKind_computes 1).cond (indicator_computes sameEdge_computes 1)
      ((isKind_computes 2).cond (indicator_computes incident_computes (-1))
        ((isKind_computes 3).cond (indicator_computes incident_computes 1)
          ((isKind_computes 4).cond (RatOps.neg (RatOps.ofWords weight_computes))
            (indicator_computes crossing_computes (-1))))))

private theorem code_eq_iff (e f : Pair n) : BinaryPairCoordinates.code e = BinaryPairCoordinates.code f ↔ e=f :=
  BinaryPairCoordinates.code_injective.eq_iff

private theorem nat_bits_eq (a b : ℕ) : a.bits = b.bits ↔ a=b := by
  constructor
  · intro h
    have hv := congrArg BinaryArithmetic.value h
    simpa only [BinaryArithmetic.value_bits] using hv
  · rintro rfl
    rfl

@[simp] theorem isKind_pair (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (z : Word) (k : ℕ) :
    isKind k (pairBits (input ε w K r,z)) = decide (kind r=k) := by
  simp only [isKind, tag, label, Function.comp_apply, input, labelCode,
    extractPrefix_pairBits, discardPrefix_pairBits, BinaryFiniteBool.wordEq_pair, nat_bits_eq]
@[simp] theorem isKind_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n)) (k : ℕ) :
    isKind k (callback ε w K r i) = decide (kind r=k) := isKind_pair ε w K r i.val.bits k

theorem sameEdge_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n))
    (e : Pair n) (h : payload r = BinaryPairCoordinates.code e) :
    sameEdge (callback ε w K r i) = decide (coordinateEquiv n i=e) := by
  simp only [sameEdge, coordinate_callback, data, Function.comp_apply, label_callback, labelCode,
    discardPrefix_pairBits, h, BinaryFiniteBool.wordEq_pair, code_eq_iff]

theorem incident_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n))
    (v : Fin n) (h : payload r = v.val.bits) :
    incident (callback ε w K r i) = decide ((coordinateEquiv n i).val.1=v ∨ (coordinateEquiv n i).val.2=v) := by
  simp only [incident, coordinate_callback, data, Function.comp_apply, label_callback, labelCode,
    discardPrefix_pairBits, h, BinaryPairCoordinates.code, extractPrefix_pairBits,
    BinaryFiniteBool.wordEq_pair, BinaryGraphMask.bits_eq_iff, ← Bool.decide_or]

theorem crossing_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n))
    (S : Finset (Fin n)) (h : payload r = maskCode S) :
    crossing (callback ε w K r i) = decide (PairMatrixBridge.cross S (coordinateEquiv n i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [crossing, leftMember, rightMember, coordinate_callback, data, Function.comp_apply,
    label_callback, labelCode, discardPrefix_pairBits, h, BinaryPairCoordinates.code, extractPrefix_pairBits,
    BinaryGraphMask.member_maskCode, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  rfl

theorem coefficient_callback (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (i : Fin (dimension n)) :
    coefficient (callback ε w K r i) =
      BinaryRational.encode (RationalMatchingSeparation.coefficients w r (coordinateEquiv n i)) := by
  cases r with
  | lower e =>
      simp [coefficient, isKind_callback, kind, indicator,
        sameEdge_callback ε w K (.lower e) i e rfl, RationalMatchingSeparation.coefficients, apply_ite]
      split_ifs <;> aesop
  | upper e =>
      simp [coefficient, isKind_callback, kind, indicator,
        sameEdge_callback ε w K (.upper e) i e rfl, RationalMatchingSeparation.coefficients, apply_ite]
      split_ifs <;> aesop
  | degreeLower v =>
      simp [coefficient, isKind_callback, kind, indicator,
        incident_callback ε w K (.degreeLower v) i v rfl, RationalMatchingSeparation.coefficients, apply_ite]
      split_ifs <;> aesop
  | degreeUpper v =>
      simp [coefficient, isKind_callback, kind, indicator,
        incident_callback ε w K (.degreeUpper v) i v rfl, RationalMatchingSeparation.coefficients, apply_ite]
      split_ifs <;> aesop
  | objective =>
      simp [coefficient, isKind_callback, kind, weight_callback, BinaryRational.decode_encode,
        RationalMatchingSeparation.coefficients]
  | oddCut S =>
      simp [coefficient, isKind_callback, kind, indicator,
        crossing_callback ε w K (.oddCut S) i S rfl, RationalMatchingSeparation.coefficients, apply_ite]
      split_ifs <;> aesop

noncomputable def epsilon : Word → Word := BinaryMatchingContext.epsilon ∘ context
noncomputable def target : Word → Word := BinaryMatchingContext.target ∘ context
noncomputable def epsilon_computes : PolyComputes epsilon := context_computes.comp BinaryMatchingContext.epsilon_computes
noncomputable def target_computes : PolyComputes target := context_computes.comp BinaryMatchingContext.target_computes
noncomputable def degreeLowerBound (x : Word) : Word :=
  BinaryRational.encode (BinaryRational.decode (epsilon x)-1)
noncomputable def degreeLowerBound_computes : PolyComputes degreeLowerBound :=
  RatOps.sub (RatOps.ofWords epsilon_computes) (RatOps.const 1)
noncomputable def objectiveBound (x : Word) : Word :=
  BinaryRational.encode (1/4-BinaryRational.decode (target x))
noncomputable def objectiveBound_computes : PolyComputes objectiveBound :=
  RatOps.sub (RatOps.const (1/4)) (RatOps.ofWords target_computes)
noncomputable def boundAt (x : Word) : Word :=
  if isKind 0 x then BinaryRational.encode 0 else
  if isKind 1 x then BinaryRational.encode 1 else
  if isKind 3 x then BinaryRational.encode (1+BinaryRational.decode (epsilon x)) else
  if isKind 4 x then objectiveBound x else degreeLowerBound x
noncomputable def boundAt_computes : PolyComputes boundAt :=
  (isKind_computes 0).cond (const_computes (BinaryRational.encode 0))
    ((isKind_computes 1).cond (const_computes (BinaryRational.encode 1))
      ((isKind_computes 3).cond (RatOps.add (RatOps.const 1) (RatOps.ofWords epsilon_computes))
        ((isKind_computes 4).cond objectiveBound_computes degreeLowerBound_computes)))

@[simp] theorem epsilon_pair (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (z : Word) :
    epsilon (pairBits (input ε w K r,z)) = BinaryRational.encode ε := by
  simp [epsilon, context, input]
@[simp] theorem target_pair (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) (z : Word) :
    target (pairBits (input ε w K r,z)) = BinaryRational.encode (K : ℚ) := by
  simp [target, context, input]

theorem boundAt_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) :
    boundAt (pairBits (input ε w K r, [])) = BinaryRational.encode (RationalMatchingSeparation.bound ε K r) := by
  cases r <;>
    simp [boundAt, isKind_pair, kind, objectiveBound, degreeLowerBound,
      epsilon_pair, target_pair, BinaryRational.decode_encode, RationalMatchingSeparation.bound]

noncomputable def coefficientsWord (x : Word) : Word := mapWith coefficient
  (pairBits (x, Indices.run (BinaryMatchingContext.weights (extractPrefix x))))
noncomputable def coefficientsWord_computes : PolyComputes coefficientsWord :=
  (id_computes.pair ((extractPrefix_computes.comp BinaryMatchingContext.weights_computes).comp Indices.run_computes)).comp
    (mapWith_computes coefficient_computes)
noncomputable def boundWord (x : Word) : Word := boundAt (pairBits (x, []))
noncomputable def boundWord_computes : PolyComputes boundWord :=
  (id_computes.pair (const_computes [])).comp boundAt_computes
noncomputable def run (x : Word) : Word := pairBits (coefficientsWord x, boundWord x)
noncomputable def run_computes : PolyComputes run := coefficientsWord_computes.pair boundWord_computes

theorem run_input (ε : ℚ) (w : Pair n → ℤ) (K : ℤ) (r : Constraint n) :
    run (input ε w K r) = BinaryRow.encode (MatchingSeparationRows.row ε w K r) := by
  unfold run coefficientsWord boundWord
  rw [boundAt_input]
  have hw : BinaryMatchingContext.weights (extractPrefix (input ε w K r)) =
      RationalMatrix.rowEncode (fun i => (w (coordinateEquiv n i) : ℚ)) := by
    simp [input]
  rw [hw, RationalMatrix.rowEncode_eq, indices_ofFn, mapWith_ofFn]
  have hc : ∀ i : Fin (dimension n), coefficient (pairBits (input ε w K r, i.val.bits)) =
      BinaryRational.encode (RationalMatchingSeparation.coefficients w r (coordinateEquiv n i)) :=
    coefficient_callback ε w K r
  simp only [hc, BinaryRow.encode, MatchingSeparationRows.row, RationalMatrix.rowEncode_eq]

end UnifiedPSD.BinaryMatchingRows
