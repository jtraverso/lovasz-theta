import BinaryOracleEllipsoidStep
import OracleEllipsoidHeight
import OAI.Combinatorics.KMedianRecovery.Recovery.Pack7

/-! # Polynomial binary iteration of the implicit-row ellipsoid

The iteration count is a unary ruler computed by the later weak-solve
initializer. Rounded shape and additive center-height bounds prove that
the bounded machine's truncation is inactive on every represented input.
-/

namespace UnifiedPSD.BinaryOracleEllipsoidIteration

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.RationalLinearFeasibility
open OAI.MetricKMedianRecovery.Ellipsoid OAI.MetricKMedianRecovery.RationalHeight
open BinaryOracleEllipsoidStep (Word Represents)

attribute [local irreducible] BoundedIteration.run BinaryOracleEllipsoidStep.step
  BinaryEllipsoidIteration.run

def pack (ctx : Word) (n T R : ℕ) : Word :=
  pairBits (List.replicate T true,pairBits (R.bits,
    BinaryOracleEllipsoidStep.pack ctx (gridDenominator n T) (initialState n (R:ℚ))))

theorem pack_length (ctx : Word) (n T R : ℕ) :
    (pack ctx n T R).length = 2*T+2*R.bits.length+
      (BinaryOracleEllipsoidStep.pack ctx (gridDenominator n T) (initialState n (R:ℚ))).length+2 := by
  simp only [pack,pairBits_length,List.length_replicate]
  omega

theorem state_pack_length {n : ℕ} (ctx : Word) (D : ℕ) (S : State n) :
    (BinaryOracleEllipsoidStep.pack ctx D S).length =
      2*n.bits.length+2*D.bits.length+2*ctx.length+
        2*(RationalMatrix.encode S.shape).length+(RationalMatrix.rowEncode S.center).length+4 := by
  simp only [BinaryOracleEllipsoidStep.pack,BinaryEllipsoidAdvance.stateEncode,pairBits_length]
  omega

theorem input_bounds (ctx : Word) (n T R : ℕ) :
    let L := (pack ctx n T R).length
    n≤L ∧ T≤L ∧ R≤2^L ∧
      2*n.bits.length+2*(gridDenominator n T).bits.length+2*ctx.length+4≤L := by
  dsimp only
  have hl := pack_length ctx n T R
  have hp := state_pack_length ctx (gridDenominator n T) (initialState n (R:ℚ))
  have hn := RationalMatrix.dimension_bound (initialState n (R:ℚ)).shape
  have hR : R≤2^(pack ctx n T R).length := by
    apply Nat.le_of_lt
    apply Nat.size_le.mp
    rw [←Nat.size_eq_bits_len]
    omega
  exact ⟨by omega,by omega,hR,by omega⟩

theorem iterate_length_bound (ctx : Word) (n T R : ℕ) (C : OracleEllipsoid.Constraints n)
    (hn : 2≤n) (hR : 1≤R)
    (hrows : ∀ r∈C,∀ i,Height (r.coeff i) (pack ctx n T R).length)
    (t : ℕ) (ht : t≤T) :
    (BinaryOracleEllipsoidStep.pack ctx (gridDenominator n T)
      (OracleEllipsoid.iterate (gridDenominator n T) C (initialState n (R:ℚ)) t)).length ≤
        BinaryEllipsoidIteration.storagePoly.eval (pack ctx n T R).length := by
  let L := (pack ctx n T R).length
  obtain ⟨hnL,hTL,hRL,hstatic⟩ := input_bounds ctx n T R
  change n≤L at hnL
  change T≤L at hTL
  change R≤2^L at hRL
  change _≤L at hstatic
  change ∀ r∈C,∀ i,Height (r.coeff i) L at hrows
  have hs := OracleEllipsoid.iterate_shape_Height n T R L C hn hR hRL t ht
  have hc := OracleEllipsoid.iterate_center_height n T R L L C hn hR hRL hrows t ht
  have hm : storedShapeHeight n T L ≤ BinaryEllipsoidIteration.shapePoly.eval L := by
    rw [BinaryEllipsoidIteration.shapePoly_eval]
    exact BinaryEllipsoidIteration.shape_mono hnL hTL le_rfl
  have hcm : t*(incrementHeight n (storedShapeHeight n T L) L+1) ≤
      BinaryEllipsoidIteration.centerPoly.eval L := by
    rw [BinaryEllipsoidIteration.centerPoly_eval]
    exact Nat.mul_le_mul (ht.trans hTL) (Nat.add_le_add_right
      (BinaryEllipsoidIteration.increment_mono hnL
        (BinaryEllipsoidIteration.shape_mono hnL hTL le_rfl) le_rfl) 1)
  have hshape := RationalMatrix.encode_height
    (OracleEllipsoid.iterate (gridDenominator n T) C (initialState n (R:ℚ)) t).shape
    (fun i j => (hs i j).mono hm)
  have hcenter := BinaryEllipsoidIteration.vector_encode_height
    (OracleEllipsoid.iterate (gridDenominator n T) C (initialState n (R:ℚ)) t).center
    (fun i => (hc i).mono hcm)
  have hsm : n*(2*(n*(6*BinaryEllipsoidIteration.shapePoly.eval L+14))+2) ≤
      L*(2*(L*(6*BinaryEllipsoidIteration.shapePoly.eval L+14))+2) := by gcongr
  have hcn : n*(6*BinaryEllipsoidIteration.centerPoly.eval L+14) ≤
      L*(6*BinaryEllipsoidIteration.centerPoly.eval L+14) := Nat.mul_le_mul_right _ hnL
  rw [state_pack_length,BinaryEllipsoidIteration.storagePoly_eval]
  change _ ≤ 10*(L+1)+2*L*(2*(L*(6*BinaryEllipsoidIteration.shapePoly.eval L+14))+2)+
    L*(6*BinaryEllipsoidIteration.centerPoly.eval L+14)
  have ha := hshape.trans hsm
  have hb := hcenter.trans hcn
  simp only [Nat.mul_assoc]
  omega

noncomputable def run (sepWord : Word → Word) : Word → Word :=
  BoundedIteration.run (BinaryOracleEllipsoidStep.step sepWord) ∘ BinaryEllipsoidIteration.prepared
noncomputable def run_computes {sepWord : Word → Word} (hs : PolyComputes sepWord) :
    PolyComputes (run sepWord) :=
  BinaryEllipsoidIteration.prepared_computes.comp
    (BoundedIteration.run_computes (BinaryOracleEllipsoidStep.step_computes hs))

theorem run_pack (sepWord : Word → Word) (ctx : Word) (n T R : ℕ)
    (C : OracleEllipsoid.Constraints n) (hs : Represents sepWord ctx C)
    (hn : 2≤n) (hR : 1≤R)
    (hrows : ∀ r∈C,∀ i,Height (r.coeff i) (pack ctx n T R).length) :
    run sepWord (pack ctx n T R) = BinaryOracleEllipsoidStep.pack ctx (gridDenominator n T)
      (OracleEllipsoid.iterate (gridDenominator n T) C (initialState n (R:ℚ)) T) := by
  simp only [run,Function.comp_apply,BinaryEllipsoidIteration.prepared,pack,
    extractPrefix_pairBits,discardPrefix_pairBits]
  rw [BoundedIteration.run_eq]
  · simp only [List.length_replicate,BinaryOracleEllipsoidStep.iterate_pack sepWord ctx C hs]
  · intro j hj
    simp only [List.length_replicate] at hj
    rw [BinaryOracleEllipsoidStep.iterate_pack sepWord ctx C hs,
      BinaryEllipsoidIteration.boundCounter.word_length]
    exact iterate_length_bound ctx n T R C hn hR hrows j hj

theorem run_pack_of_budget (sepWord : Word → Word) (ctx : Word) (n T R : ℕ)
    (C : OracleEllipsoid.Constraints n) (hs : Represents sepWord ctx C)
    (hn : 2≤n) (hR : 1≤R) (hrows : ∀ r∈C,∀ i,Height (r.coeff i) T) :
    run sepWord (pack ctx n T R) = BinaryOracleEllipsoidStep.pack ctx (gridDenominator n T)
      (OracleEllipsoid.iterate (gridDenominator n T) C (initialState n (R:ℚ)) T) :=
  run_pack sepWord ctx n T R C hs hn hR
    (fun r hr i => (hrows r hr i).mono (input_bounds ctx n T R).2.1)

end UnifiedPSD.BinaryOracleEllipsoidIteration
