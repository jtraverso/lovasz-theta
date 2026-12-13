import BinaryOptionalEncoding
import BinaryPerfectParameters

/-! # Binary optional-to-perfect matching reduction

The symmetric optional-matching input is converted to the upper-triangular
weight matrix on two copies used by the exact perfect-matching decision.
Allowed original edges keep their signed weights; every other edge has
weight zero. The concrete separator is supplied by the next assembly module.
-/

namespace UnifiedPSD.BinaryOptionalLift

open scoped BigOperators
open OAI.BinaryMatching SortedMatchingDoubling BinaryOptionalEncoding
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.UnaryResources
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool

abbrev Word := List Bool

attribute [local irreducible] WordList.mapWith RationalMatrix.getEntry
  BinaryEllipsoidInitial.indices BinaryPerfectParameters.run

variable {n : ℕ}

theorem liftedWeight_leftPair (A : Finset (Pair n)) (w : Pair n → ℤ) (e : Pair n) :
    liftedWeight A w (leftPair e) = if e∈A then w e else 0 := by
  simp [liftedWeight,leftPair_injective.eq_iff]

theorem liftedWeight_outside (A : Finset (Pair n)) (w : Pair n → ℤ)
    (e : Pair (n+n)) (he : n ≤ e.val.2.val) : liftedWeight A w e=0 := by
  apply Finset.sum_eq_zero
  intro a _
  have hne : leftPair a ≠ e := by
    intro h
    have hv := congrArg (fun e : Pair (n+n) => e.val.2.val) h
    change a.val.2.val=e.val.2.val at hv
    have ha := a.val.2.isLt
    omega
  simp only [hne,ite_false]

def liftMatrix (A : Finset (Pair n)) (w : Pair n → ℤ) (i j : Fin (n+n)) : ℚ :=
  if hij : i<j then
    if hj : j.val<n then
      let e : Pair n := ⟨(⟨i.val,lt_trans hij hj⟩,⟨j.val,hj⟩),hij⟩
      if e∈A then (w e:ℚ) else 0
    else 0
  else 0

theorem liftMatrix_eq (A : Finset (Pair n)) (w : Pair n → ℤ) :
    liftMatrix A w = BinaryPerfectParameters.matrix (liftedWeight A w) := by
  funext i j
  by_cases hij : i<j
  · simp only [liftMatrix,BinaryPerfectParameters.matrix,dite_eq_left hij]
    by_cases hj : j.val<n
    · simp only [dite_eq_left hj]
      let e : Pair n := ⟨(⟨i.val,lt_trans hij hj⟩,⟨j.val,hj⟩),hij⟩
      have he : leftPair e = ⟨(i,j),hij⟩ := by
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> rfl
      change (if e∈A then (w e:ℚ) else 0) = (liftedWeight A w ⟨(i,j),hij⟩:ℚ)
      rw [←he,liftedWeight_leftPair]
      split_ifs <;> simp
    · simp only [dite_eq_right hj,liftedWeight_outside A w ⟨(i,j),hij⟩ (not_lt.mp hj),Int.cast_zero]
  · simp only [liftMatrix,BinaryPerfectParameters.matrix,dite_eq_right hij]

def mask : Word → Word := extractPrefix
def weights : Word → Word := discardPrefix
noncomputable def mask_computes : PolyComputes mask := extractPrefix_computes
noncomputable def weights_computes : PolyComputes weights := discardPrefix_computes

noncomputable def order : Word → Word := BinaryResidualIteration.listRuler ∘ mask
noncomputable def order_computes : PolyComputes order :=
  mask_computes.comp BinaryResidualIteration.listRuler_computes
@[simp] theorem order_context (A : Finset (Pair n)) (w : Pair n → ℤ) :
    order (context A w) = List.replicate n true := by
  simp only [order,Function.comp_apply,mask,context,extractPrefix_pairBits,
    RationalMatrix.encode,BinaryResidualIteration.listRuler_encode,List.length_ofFn]

noncomputable def doubled (x : Word) : Word := order x ++ order x
noncomputable def doubled_computes : PolyComputes doubled := order_computes.append order_computes
@[simp] theorem doubled_context (A : Finset (Pair n)) (w : Pair n → ℤ) :
    doubled (context A w)=List.replicate (n+n) true := by
  simp only [doubled,order_context,List.replicate_add]

noncomputable def indices : Word → Word := BinaryEllipsoidInitial.indices ∘ doubled
noncomputable def indices_computes : PolyComputes indices :=
  doubled_computes.comp BinaryEllipsoidInitial.indices_computes
@[simp] theorem indices_context (A : Finset (Pair n)) (w : Pair n → ℤ) :
    indices (context A w) = WordList.encode (List.ofFn (fun i : Fin (n+n) => i.val.bits)) := by
  rw [indices,Function.comp_apply,doubled_context,BinaryEllipsoidInitial.indices_replicate]

/-- A cell scan item is pair(pair(optional context,i),j). -/
def ctx : Word → Word := extractPrefix ∘ extractPrefix
def first : Word → Word := discardPrefix ∘ extractPrefix
def second : Word → Word := discardPrefix
noncomputable def ctx_computes : PolyComputes ctx := extractPrefix_computes.comp extractPrefix_computes
noncomputable def first_computes : PolyComputes first := extractPrefix_computes.comp discardPrefix_computes
noncomputable def second_computes : PolyComputes second := discardPrefix_computes

noncomputable def orderBits : Word → Word := lengthBits ∘ order ∘ ctx
noncomputable def orderBits_computes : PolyComputes orderBits :=
  (ctx_computes.comp order_computes).comp lengthBits_computes
noncomputable def maskEntry (x : Word) : Word := RationalMatrix.getEntry
  (pairBits (pairBits (mask (ctx x),first x),second x))
noncomputable def maskEntry_computes : PolyComputes maskEntry :=
  (((ctx_computes.comp mask_computes).pair first_computes).pair second_computes).comp
    RationalMatrix.getEntry_computes
noncomputable def weightEntry (x : Word) : Word := RationalMatrix.getEntry
  (pairBits (pairBits (weights (ctx x),first x),second x))
noncomputable def weightEntry_computes : PolyComputes weightEntry :=
  (((ctx_computes.comp weights_computes).pair first_computes).pair second_computes).comp
    RationalMatrix.getEntry_computes

noncomputable def allowed (x : Word) : Bool := !decide (BinaryRational.decode (maskEntry x) ≤ 0)
noncomputable def allowed_computes : PolyComputes (fun x => [allowed x]) := by
  have h := ((RatOps.ofWords maskEntry_computes).pair (RatOps.const 0)).comp
    BinaryRational.leWords_computes
  apply not_computes
  simpa only [Function.comp_def,BinaryRational.leWords_pair] using h

noncomputable def cell (x : Word) : Word :=
  if value (second x) ≤ value (first x) then BinaryRational.encode 0
  else if value (orderBits x) ≤ value (second x) then BinaryRational.encode 0
  else if allowed x then weightEntry x else BinaryRational.encode 0
noncomputable def cell_computes : PolyComputes cell := by
  have h := (NatOps.le second_computes first_computes).cond (RatOps.const 0)
    ((NatOps.le orderBits_computes second_computes).cond (RatOps.const 0)
      (allowed_computes.cond weightEntry_computes (RatOps.const 0)))
  unfold cell
  simpa only [decide_eq_true_eq] using h

theorem cell_context (A : Finset (Pair n)) (w : Pair n → ℤ) (i j : Fin (n+n)) :
    cell (pairBits (pairBits (context A w,i.val.bits),j.val.bits)) =
      BinaryRational.encode (liftMatrix A w i j) := by
  simp only [cell,first,second,orderBits,ctx,Function.comp_apply,extractPrefix_pairBits,
    discardPrefix_pairBits,order_context,lengthBits_eq,List.length_replicate,value_bits]
  by_cases hij : i<j
  · have hji : ¬j.val ≤ i.val := by exact not_le.mpr hij
    simp only [hji,ite_false,liftMatrix,dite_eq_left hij]
    by_cases hj : j.val<n
    · have hnj : ¬n ≤ j.val := not_le.mpr hj
      simp only [hnj,ite_false,dite_eq_left hj]
      let e : Pair n := ⟨(⟨i.val,lt_trans hij hj⟩,⟨j.val,hj⟩),hij⟩
      have hm : maskEntry (pairBits (pairBits (context A w,i.val.bits),j.val.bits)) =
          BinaryRational.encode (if e∈A then 1 else 0) := by
        simp only [maskEntry,mask,ctx,first,second,context,Function.comp_apply,
          extractPrefix_pairBits,discardPrefix_pairBits]
        exact (RationalMatrix.getEntry_encode (maskMatrix A) e.val.1 e.val.2).trans
          (congrArg BinaryRational.encode (maskMatrix_at A e))
      have hw : weightEntry (pairBits (pairBits (context A w,i.val.bits),j.val.bits)) =
          BinaryRational.encode (w e:ℚ) := by
        simp only [weightEntry,weights,ctx,first,second,context,Function.comp_apply,
          extractPrefix_pairBits,discardPrefix_pairBits]
        exact (RationalMatrix.getEntry_encode (weightMatrix w) e.val.1 e.val.2).trans
          (congrArg BinaryRational.encode (weightMatrix_at w e))
      change (if allowed _ then weightEntry _ else BinaryRational.encode 0) =
        BinaryRational.encode (if e∈A then (w e:ℚ) else 0)
      rw [allowed,hm,hw,BinaryRational.decode_encode]
      by_cases he : e∈A <;> simp [he]
    · simp only [not_lt.mp hj,ite_true,dite_eq_right hj]
  · have hji : j.val ≤ i.val := by exact le_of_not_gt hij
    simp only [hji,ite_true,liftMatrix,dite_eq_right hij]

noncomputable def row (x : Word) : Word :=
  mapWith cell (pairBits (x,indices (extractPrefix x)))
noncomputable def row_computes : PolyComputes row :=
  (id_computes.pair (extractPrefix_computes.comp indices_computes)).comp (mapWith_computes cell_computes)
theorem row_context (A : Finset (Pair n)) (w : Pair n → ℤ) (i : Fin (n+n)) :
    row (pairBits (context A w,i.val.bits)) = RationalMatrix.rowEncode (liftMatrix A w i) := by
  simp only [row,extractPrefix_pairBits,indices_context,mapWith_ofFn,cell_context,
    RationalMatrix.rowEncode_eq]

noncomputable def lift : Word → Word := fun x => mapWith row (pairBits (x,indices x))
noncomputable def lift_computes : PolyComputes lift :=
  (id_computes.pair indices_computes).comp (mapWith_computes row_computes)
theorem lift_context (A : Finset (Pair n)) (w : Pair n → ℤ) :
    lift (context A w) = RationalMatrix.encode (BinaryPerfectParameters.matrix (liftedWeight A w)) := by
  simp only [lift,indices_context,mapWith_ofFn,row_context]
  rw [liftMatrix_eq]
  rfl

noncomputable def prepared (x : Word) : Word :=
  pairBits (lift (extractPrefix x),BinaryRational.encode (value (discardPrefix x):ℚ))
noncomputable def prepared_computes : PolyComputes prepared :=
  (extractPrefix_computes.comp lift_computes).pair (RatOps.nat discardPrefix_computes)
theorem prepared_input (A : Finset (Pair n)) (w : Pair n → ℤ) (k : ℕ) :
    prepared (thresholdInput A w k) = BinaryPerfectParameters.input (liftedWeight A w) (k:ℤ) := by
  simp only [prepared,thresholdInput,extractPrefix_pairBits,discardPrefix_pairBits,
    lift_context,value_bits,BinaryPerfectParameters.input,Int.cast_natCast]

noncomputable def run (sepWord : Word → Word) (x : Word) : Word :=
  if 2 ≤ (order (extractPrefix x)).length then BinaryPerfectParameters.run sepWord (prepared x)
  else [decide (value (discardPrefix x)=0)]
noncomputable def run_computes {sepWord : Word → Word} (hs : PolyComputes sepWord) :
    PolyComputes (run sepWord) := by
  have hp := NatOps.le (const_computes (2:ℕ).bits)
    ((extractPrefix_computes.comp order_computes).comp lengthBits_computes)
  have h := hp.cond (prepared_computes.comp (BinaryPerfectParameters.run_computes hs))
    (NatOps.zero discardPrefix_computes)
  unfold run
  simpa only [Function.comp_def,value_bits,lengthBits_eq,decide_eq_true_eq] using h

theorem run_input (sepWord : Word → Word) (A : Finset (Pair n)) (w : Pair n → ℤ) (k : ℕ)
    (hs : ∀ (he : Even (n+n)) (hn : 4 ≤ n+n),
      BinaryOracleEllipsoidStep.Represents sepWord
        (BinaryMatchingContext.code (WeightedPerfectParameters.epsilon (liftedWeight A w))
          (liftedWeight A w) (k:ℤ))
        (MatchingOracleEllipsoid.constraints (WeightedPerfectParameters.epsilon (liftedWeight A w))
          (liftedWeight A w) (k:ℤ) he (by omega))) :
    run sepWord (thresholdInput A w k) = [OptionalMatchingValue.decideThreshold A w (k:ℤ)] := by
  simp only [run,thresholdInput,extractPrefix_pairBits,order_context,List.length_replicate]
  by_cases hn : 2 ≤ n
  · simp only [hn,ite_true,OptionalMatchingValue.decideThreshold,dite_true]
    rw [show pairBits (context A w,k.bits)=thresholdInput A w k from rfl,prepared_input]
    exact BinaryPerfectParameters.run_input sepWord _ _ (OptionalMatchingValue.doubled_even n)
      (by omega) (hs _ (by omega))
  · simp only [hn,ite_false,OptionalMatchingValue.decideThreshold,dite_false,
      discardPrefix_pairBits,value_bits]
    have hk : ((k:ℤ) ≤ 0) ↔ k=0 := by omega
    simp only [hk]

end UnifiedPSD.BinaryOptionalLift
