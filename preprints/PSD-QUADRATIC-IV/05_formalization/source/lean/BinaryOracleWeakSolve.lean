import BinaryOracleEllipsoidIteration
import MatchingEllipsoidHeight
import OAI.Combinatorics.KMedianRecovery.Recovery.Pack8

/-! # Binary weak feasibility with an implicit polynomial separator

Initialization, the exact iteration budget, the precision grid, every
rational update and final acceptance are computed from binary input.
Matching instantiates the normal-height bound by its existing parameters.
-/

namespace UnifiedPSD.BinaryOracleWeakSolve

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.UnaryResources
open OAI.MetricKMedianRecovery.RationalLinearFeasibility
open OAI.MetricKMedianRecovery.Ellipsoid OAI.MetricKMedianRecovery.RationalHeight
open BinaryOracleEllipsoidStep (Word Represents)

attribute [local irreducible] BinaryOracleEllipsoidIteration.run
  BinaryEllipsoidInitial.run WordList.mapWith BoundedIteration.run

/-- Unary dimension and precision exponents, binary radius, separator context. -/
def input (ctx : Word) (n p s R : ℕ) : Word :=
  pairBits (List.replicate n true,pairBits (List.replicate p true,
    pairBits (List.replicate s true,pairBits (R.bits,ctx))))

theorem projections_input (ctx : Word) (n p s R : ℕ) :
    BinaryWeakSolve.nword (input ctx n p s R) = List.replicate n true ∧
    BinaryWeakSolve.pword (input ctx n p s R) = List.replicate p true ∧
    BinaryWeakSolve.sword (input ctx n p s R) = List.replicate s true ∧
    BinaryWeakSolve.radius (input ctx n p s R) = R.bits ∧
    BinaryWeakSolve.rows (input ctx n p s R) = ctx := by
  simp only [input,BinaryWeakSolve.nword,BinaryWeakSolve.pword,BinaryWeakSolve.sword,
    BinaryWeakSolve.radius,BinaryWeakSolve.rows,BinaryWeakSolve.rest₁,BinaryWeakSolve.rest₂,
    BinaryWeakSolve.rest₃,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,and_self]

theorem budgetWord_input (ctx : Word) (n p s R : ℕ) :
    BinaryWeakSolve.budgetWord (input ctx n p s R) =
      List.replicate (OracleEllipsoid.iterationBudget n p s) true := by
  obtain ⟨hn,hp,hs,_,_⟩ := projections_input ctx n p s R
  simp only [BinaryWeakSolve.budgetWord,BinaryWeakSolve.blocks,BinaryWeakSolve.twice,
    hn,hp,hs,←List.replicate_add,copies_replicate,List.length_replicate]
  change RepeatedAppend.copies (n+n)
    (List.replicate (n*n+(n+n)*(p+s)) true ++ List.replicate 1 true) = _
  rw [←List.replicate_add,copies_replicate]
  congr 1
  unfold OracleEllipsoid.iterationBudget OracleEllipsoid.iterationBlocks
  ring

theorem dimBits_input (ctx : Word) (n p s R : ℕ) :
    BinaryWeakSolve.dimBits (input ctx n p s R) = n.bits := by
  rw [BinaryWeakSolve.dimBits,Function.comp_apply,lengthBits_eq,
    (projections_input ctx n p s R).1,List.length_replicate]

theorem gridWords_input (ctx : Word) (n p s R : ℕ) :
    BinaryWeakSolve.gridWords (input ctx n p s R) =
      (gridDenominator n (OracleEllipsoid.iterationBudget n p s)).bits := by
  simp only [BinaryWeakSolve.gridWords,BinaryWeakSolve.cubeWords,dimBits_input,
    BinaryWeakSolve.powerWords,budgetWord_input,threePower_eq,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,value_bits]
  congr 1
  unfold gridDenominator
  ring

theorem shapeWords_input (ctx : Word) (n p s R : ℕ) :
    BinaryWeakSolve.shapeWords (input ctx n p s R) =
      RationalMatrix.encode (initialState n (R:ℚ)).shape := by
  obtain ⟨hn,_,_,hR,_⟩ := projections_input ctx n p s R
  simp only [BinaryWeakSolve.shapeWords,BinaryWeakSolve.radiusSquare,hn,hR,value_bits]
  change BinaryEllipsoidInitial.run (BinaryEllipsoidInitial.pack n ((R:ℚ)*(R:ℚ))) = _
  rw [BinaryEllipsoidInitial.run_pack]
  simp only [Ellipsoid.initialState,pow_two]

theorem centerWords_input (ctx : Word) (n p s R : ℕ) :
    BinaryWeakSolve.centerWords (input ctx n p s R) =
      RationalMatrix.rowEncode (initialState n (R:ℚ)).center := by
  rw [BinaryWeakSolve.centerWords,(projections_input ctx n p s R).1,
    BinaryEllipsoidInitial.zeroVector_replicate]
  rfl

theorem advanceInput_input (ctx : Word) (n p s R : ℕ) :
    BinaryWeakSolve.advanceInput (input ctx n p s R) =
      BinaryOracleEllipsoidStep.pack ctx (gridDenominator n (OracleEllipsoid.iterationBudget n p s))
        (initialState n (R:ℚ)) := by
  simp only [BinaryWeakSolve.advanceInput,dimBits_input,gridWords_input,
    (projections_input ctx n p s R).2.2.2.2,shapeWords_input,centerWords_input,
    BinaryOracleEllipsoidStep.pack,BinaryEllipsoidAdvance.stateEncode]

theorem prepared_input (ctx : Word) (n p s R : ℕ) :
    BinaryWeakSolve.prepared (input ctx n p s R) =
      BinaryOracleEllipsoidIteration.pack ctx n (OracleEllipsoid.iterationBudget n p s) R := by
  simp only [BinaryWeakSolve.prepared,budgetWord_input,
    (projections_input ctx n p s R).2.2.2.1,advanceInput_input,BinaryOracleEllipsoidIteration.pack]

noncomputable def iterated (sepWord : Word → Word) : Word → Word :=
  BinaryOracleEllipsoidIteration.run sepWord ∘ BinaryWeakSolve.prepared
noncomputable def iterated_computes {sepWord : Word → Word} (hs : PolyComputes sepWord) :
    PolyComputes (iterated sepWord) :=
  BinaryWeakSolve.prepared_computes.comp (BinaryOracleEllipsoidIteration.run_computes hs)

theorem precision_le_budget (n p s : ℕ) (hn : 1≤n) :
    p ≤ OracleEllipsoid.iterationBudget n p s := by
  have hp : p ≤ 2*n*(p+s) :=
    (Nat.le_add_right p s).trans (Nat.le_mul_of_pos_left _ (by omega))
  unfold OracleEllipsoid.iterationBudget OracleEllipsoid.iterationBlocks
  exact (hp.trans (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem iterated_input (sepWord : Word → Word) (ctx : Word) (n p s R : ℕ)
    (C : OracleEllipsoid.Constraints n) (hs : Represents sepWord ctx C)
    (hn : 2≤n) (hR : 1≤R) (hrows : ∀ r∈C,∀ i,Height (r.coeff i) p) :
    iterated sepWord (input ctx n p s R) =
      BinaryOracleEllipsoidStep.pack ctx (gridDenominator n (OracleEllipsoid.iterationBudget n p s))
        (OracleEllipsoid.iterate (gridDenominator n (OracleEllipsoid.iterationBudget n p s)) C
          (initialState n (R:ℚ)) (OracleEllipsoid.iterationBudget n p s)) := by
  rw [iterated,Function.comp_apply,prepared_input]
  exact BinaryOracleEllipsoidIteration.run_pack_of_budget sepWord ctx n _ R C hs hn hR
    (fun r hr i => (hrows r hr i).mono (precision_le_budget n p s (by omega)))

noncomputable def result (sepWord : Word → Word) (x : Word) : Word :=
  if BinaryOracleEllipsoidStep.found sepWord x = [] then
    true :: BinaryEllipsoidAdvance.center x else []
noncomputable def result_computes {sepWord : Word → Word} (hs : PolyComputes sepWord) :
    PolyComputes (result sepWord) := by
  have h := ((BinaryOracleEllipsoidStep.found_computes hs).comp isEmpty_computes).cond
    (BinaryEllipsoidAdvance.center_computes.comp (prefix_computes true)) (const_computes [])
  unfold result
  simpa only [Function.comp_def,decide_eq_true_eq] using h

noncomputable def run (sepWord : Word → Word) : Word → Word := result sepWord ∘ iterated sepWord
noncomputable def run_computes {sepWord : Word → Word} (hs : PolyComputes sepWord) :
    PolyComputes (run sepWord) := (iterated_computes hs).comp (result_computes hs)

theorem run_input (sepWord : Word → Word) (ctx : Word) (n p s R : ℕ)
    (C : OracleEllipsoid.Constraints n) (hs : Represents sepWord ctx C)
    (hn : 2≤n) (hR : 1≤R) (hrows : ∀ r∈C,∀ i,Height (r.coeff i) p) :
    run sepWord (input ctx n p s R) = WordList.Find.optionEncode
      ((OracleEllipsoid.weakSolve C (R:ℚ) p s).map RationalMatrix.rowEncode) := by
  rw [run,Function.comp_apply,iterated_input sepWord ctx n p s R C hs hn hR hrows]
  simp only [result,BinaryOracleEllipsoidStep.found_pack sepWord ctx C hs,
    (BinaryOracleEllipsoidStep.projections_pack ctx _ _).2.2.2.2,
    OracleEllipsoid.weakSolve,OracleEllipsoid.badRow]
  rcases Option.eq_none_or_eq_some (C.separate (OracleEllipsoid.iterate
    (gridDenominator n (OracleEllipsoid.iterationBudget n p s)) C
    (Ellipsoid.initialState n (R:ℚ)) (OracleEllipsoid.iterationBudget n p s)).center) with ho | ⟨r,ho⟩ <;>
      simp [ho,WordList.Find.optionEncode]

open OAI.BinaryMatching RationalMatchingCoordinates WeightedPerfectParameters

/-- The matching precision exponent already bounds every returned normal. -/
theorem weightHeight_le_radiusBits (w : Pair n → ℤ) (hn : 1≤n) :
    MatchingEllipsoidHeight.weightHeight w ≤ radiusBits w := by
  unfold MatchingEllipsoidHeight.weightHeight radiusBits
  apply Nat.size_le_size
  rw [inverseRadiusBound_formula]
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- Exact adapter to the previously verified weighted perfect-matching
feasibility algorithm. The concrete separator is substituted at the final
machine assembly, so the represented constraint family is not enumerated. -/
theorem run_matching (sepWord : Word → Word) (ctx : Word) (w : Pair n → ℤ) (K : ℤ)
    (heven : Even n) (hn : 4≤n)
    (hs : Represents sepWord ctx
      (MatchingOracleEllipsoid.constraints (epsilon w) w K heven (by omega))) :
    run sepWord (input ctx (dimension n) (radiusBits w) (dimension n) (dimension n)) =
      WordList.Find.optionEncode
        ((WeightedPerfectDecision.solution w K heven hn).map RationalMatrix.rowEncode) := by
  have hd : 2≤dimension n := dimension_ge_two (by omega)
  apply run_input sepWord ctx (dimension n) (radiusBits w) (dimension n) (dimension n)
    (MatchingOracleEllipsoid.constraints (epsilon w) w K heven (by omega)) hs hd (by omega)
  intro r hr i
  exact (MatchingEllipsoidHeight.valid_row_height (epsilon w) w K r hr i).mono
    (weightHeight_le_radiusBits w (by omega))

end UnifiedPSD.BinaryOracleWeakSolve
