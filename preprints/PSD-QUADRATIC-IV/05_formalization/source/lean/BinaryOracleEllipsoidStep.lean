import OracleEllipsoid
import OAI.Combinatorics.KMedianRecovery.Encoding.OptionEncode

/-! # Binary ellipsoid update driven by a contextual separator

The separator returns at most one row. The existing verified binary
ellipsoid update scans that singleton and performs its rational update.
The interface is instantiated by the concrete matching separator later;
no exponentially large list of valid constraints is constructed here.
-/

namespace UnifiedPSD.BinaryOracleEllipsoidStep

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open OAI.MetricKMedianRecovery.RationalLinearFeasibility
open OAI.MetricKMedianRecovery.Ellipsoid

abbrev Word := List Bool

attribute [local irreducible] BinaryEllipsoidAdvance.run WordList.Find.run WordList.mapWith
  RationalMatrix.getEntry

variable {n : ℕ}

/-- Same state layout as the checked finite-row updater, with its row-list
field replaced by the unchanged separator context. -/
def pack (ctx : Word) (D : ℕ) (S : State n) : Word :=
  pairBits (n.bits,pairBits (D.bits,pairBits (ctx,BinaryEllipsoidAdvance.stateEncode S)))

@[simp] theorem projections_pack (ctx : Word) (D : ℕ) (S : State n) :
    BinaryEllipsoidAdvance.dim (pack ctx D S) = n.bits ∧
    BinaryEllipsoidAdvance.precision (pack ctx D S) = D.bits ∧
    BinaryEllipsoidAdvance.rows (pack ctx D S) = ctx ∧
    BinaryEllipsoidAdvance.stored (pack ctx D S) = BinaryEllipsoidAdvance.stateEncode S ∧
    BinaryEllipsoidAdvance.center (pack ctx D S) = RationalMatrix.rowEncode S.center := by
  simp only [pack,BinaryEllipsoidAdvance.dim,BinaryEllipsoidAdvance.precision,
    BinaryEllipsoidAdvance.rows,BinaryEllipsoidAdvance.stored,BinaryEllipsoidAdvance.center,
    BinaryEllipsoidAdvance.rest,BinaryEllipsoidAdvance.rest₂,BinaryEllipsoidAdvance.stateEncode,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,and_self]

def singletonRows (x : Word) : Word := if x = [] then [] else WordList.cons x.tail []
noncomputable def singletonRows_computes : PolyComputes singletonRows := by
  have h := isEmpty_computes.cond (const_computes [])
    (WordList.cons_computes WordOperations.tail_computes (const_computes []))
  unfold singletonRows
  simpa only [decide_eq_true_eq] using h

theorem singletonRows_option (o : Option (Row n)) :
    singletonRows (Find.optionEncode (o.map BinaryRow.encode)) = BinaryRow.rowsEncode o.toList := by
  cases o <;> simp [singletonRows,Find.optionEncode,BinaryRow.rowsEncode,WordList.encode]

noncomputable def found (sepWord : Word → Word) (x : Word) : Word :=
  sepWord (pairBits (BinaryEllipsoidAdvance.rows x,BinaryEllipsoidAdvance.center x))
noncomputable def found_computes {sepWord : Word → Word} (hsep : PolyComputes sepWord) :
    PolyComputes (found sepWord) :=
  (BinaryEllipsoidAdvance.rows_computes.pair BinaryEllipsoidAdvance.center_computes).comp hsep

noncomputable def localInput (sepWord : Word → Word) (x : Word) : Word :=
  pairBits (BinaryEllipsoidAdvance.dim x,pairBits (BinaryEllipsoidAdvance.precision x,
    pairBits (singletonRows (found sepWord x),BinaryEllipsoidAdvance.stored x)))
noncomputable def localInput_computes {sepWord : Word → Word} (hsep : PolyComputes sepWord) :
    PolyComputes (localInput sepWord) :=
  BinaryEllipsoidAdvance.dim_computes.pair (BinaryEllipsoidAdvance.precision_computes.pair
    (((found_computes hsep).comp singletonRows_computes).pair BinaryEllipsoidAdvance.stored_computes))

noncomputable def nextState (sepWord : Word → Word) : Word → Word :=
  BinaryEllipsoidAdvance.stored ∘ BinaryEllipsoidAdvance.run ∘ localInput sepWord
noncomputable def nextState_computes {sepWord : Word → Word} (hsep : PolyComputes sepWord) :
    PolyComputes (nextState sepWord) :=
  ((localInput_computes hsep).comp BinaryEllipsoidAdvance.run_computes).comp
    BinaryEllipsoidAdvance.stored_computes

noncomputable def step (sepWord : Word → Word) (x : Word) : Word :=
  pairBits (BinaryEllipsoidAdvance.dim x,pairBits (BinaryEllipsoidAdvance.precision x,
    pairBits (BinaryEllipsoidAdvance.rows x,nextState sepWord x)))
noncomputable def step_computes {sepWord : Word → Word} (hsep : PolyComputes sepWord) :
    PolyComputes (step sepWord) :=
  BinaryEllipsoidAdvance.dim_computes.pair (BinaryEllipsoidAdvance.precision_computes.pair
    (BinaryEllipsoidAdvance.rows_computes.pair (nextState_computes hsep)))

/-- Encoding contract for the contextual separator. -/
def Represents (sepWord : Word → Word) (ctx : Word) (C : OracleEllipsoid.Constraints n) : Prop :=
  ∀ center, sepWord (pairBits (ctx,RationalMatrix.rowEncode center)) =
    Find.optionEncode ((C.separate center).map BinaryRow.encode)

theorem found_pack (sepWord : Word → Word) (ctx : Word) (C : OracleEllipsoid.Constraints n)
    (hs : Represents sepWord ctx C) (D : ℕ) (S : State n) :
    found sepWord (pack ctx D S) = Find.optionEncode ((C.separate S.center).map BinaryRow.encode) := by
  rw [found,(projections_pack ctx D S).2.2.1,(projections_pack ctx D S).2.2.2.2,hs]

theorem localInput_pack (sepWord : Word → Word) (ctx : Word) (C : OracleEllipsoid.Constraints n)
    (hs : Represents sepWord ctx C) (D : ℕ) (S : State n) :
    localInput sepWord (pack ctx D S) = BinaryEllipsoidAdvance.pack D (C.separate S.center).toList S := by
  rw [localInput,(projections_pack ctx D S).1,(projections_pack ctx D S).2.1,
    (projections_pack ctx D S).2.2.2.1,found_pack sepWord ctx C hs,singletonRows_option]
  rfl

theorem singleton_advance (C : OracleEllipsoid.Constraints n) (D : ℕ) (S : State n) :
    Ellipsoid.advance D (C.separate S.center).toList S = OracleEllipsoid.advance D C S := by
  unfold OracleEllipsoid.advance OracleEllipsoid.badRow
  cases ho : C.separate S.center with
  | none => rfl
  | some r =>
    have hb := (C.some_spec S.center r ho).2
    simp only [Option.toList_some,Ellipsoid.advance,Ellipsoid.badRow,List.find?_cons,
      hb,decide_true]

theorem nextState_pack (sepWord : Word → Word) (ctx : Word) (C : OracleEllipsoid.Constraints n)
    (hs : Represents sepWord ctx C) (D : ℕ) (S : State n) :
    nextState sepWord (pack ctx D S) =
      BinaryEllipsoidAdvance.stateEncode (OracleEllipsoid.advance D C S) := by
  simp only [nextState,Function.comp_apply]
  rw [localInput_pack sepWord ctx C hs,BinaryEllipsoidAdvance.run_pack,
    BinaryEllipsoidAdvance.stored_pack,singleton_advance]

theorem step_pack (sepWord : Word → Word) (ctx : Word) (C : OracleEllipsoid.Constraints n)
    (hs : Represents sepWord ctx C) (D : ℕ) (S : State n) :
    step sepWord (pack ctx D S) = pack ctx D (OracleEllipsoid.advance D C S) := by
  rw [step,(projections_pack ctx D S).1,(projections_pack ctx D S).2.1,
    (projections_pack ctx D S).2.2.1,nextState_pack sepWord ctx C hs]
  rfl

theorem iterate_pack (sepWord : Word → Word) (ctx : Word) (C : OracleEllipsoid.Constraints n)
    (hs : Represents sepWord ctx C) (D : ℕ) (S : State n) (t : ℕ) :
    (step sepWord)^[t] (pack ctx D S) = pack ctx D (OracleEllipsoid.iterate D C S t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,step_pack sepWord ctx C hs]; rfl

end UnifiedPSD.BinaryOracleEllipsoidStep
