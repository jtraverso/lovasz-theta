import RationalBlockAdapter
import RationalCompactSamples
import GraphCommonBlockTheorem

/-! # Rational local laws at the sharp factors in Corollary 5.3

The factors at exponent two, normalized local squares and local pair masses
are all rational. The local laws are transported to the shared pair table.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalRankTwoRecipe

open GraphAllocation GraphBlockGraphs GraphBlockEdgePartition
  GraphCommonBlockModels GraphCommonBlockTheorem GraphPoweredRetention
  GraphPoissonAllocation GraphPairCapacity RationalBlockAdapter
  RationalNormalization RationalCompactSamples RationalPairLaws
  PoissonRankTwo GeneralPairCapacity EdgeLawTransport

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def factorTwo (model : Model G) : ℚ :=
  match model with
  | .book m _ => if m = 0 then 1 else 1 / 3
  | .pentagon _ => 1
  | .width _ _ _ => 7 / 8

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem factorTwo_nonneg (model : Model G) : 0 ≤ factorTwo model := by
  cases model with
  | book m _ => simp only [factorTwo]; split <;> norm_num
  | pentagon _ => norm_num [factorTwo]
  | width _ _ _ => norm_num [factorTwo]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem factorTwo_le_one (model : Model G) : factorTwo model ≤ 1 := by
  cases model with
  | book m _ => simp only [factorTwo]; split <;> norm_num
  | pentagon _ => norm_num [factorTwo]
  | width _ _ _ => norm_num [factorTwo]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem factorTwo_cast (model : Model G) : (factorTwo model : ℝ) = model.factor 2 := by
  cases model with
  | book m _ => simp only [factorTwo, Model.factor]; split <;> norm_num
  | pentagon _ => norm_num [factorTwo, Model.factor]
  | width _ _ _ => simpa [factorTwo, Model.factor] using GraphC4.kappa_square_two.symm

variable (G)

def localMarginals (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (B : BlockIndex G) :
    (blockGraph G B.val).edgeSet → ℚ := fun e =>
  factorTwo (models B) * normalizedSquares (data.piece B)
    (edgeLeft (blockGraph G B.val) e) (edgeRight (blockGraph G B.val) e)

omit [DecidableRel G.Adj] in
theorem localMarginals_nonneg (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (B : BlockIndex G)
    (e : (blockGraph G B.val).edgeSet) : 0 ≤ localMarginals G models data B e := by
  apply mul_nonneg (factorTwo_nonneg _)
  have h : (0 : ℝ) ≤ normalizedSquares (data.piece B)
      (edgeLeft (blockGraph G B.val) e) (edgeRight (blockGraph G B.val) e) := by
    rw [← data.normalized_squares]
    exact sq_nonneg _
  exact_mod_cast h

omit [DecidableRel G.Adj] in
theorem localMarginals_cast (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (B : BlockIndex G)
    (e : (blockGraph G B.val).edgeSet) :
    (localMarginals G models data B e : ℝ) =
      localFactor G models 2 B.val *
        poweredEdge (blockGraph G B.val) (data.realization B) 2 e := by
  have hf : (factorTwo (models B) : ℝ) = localFactor G models 2 B.val := by
    rw [factorTwo_cast]
    simp [localFactor, B.property]
  dsimp [localMarginals, poweredEdge]
  rw [Rat.cast_mul, hf, ← data.normalized_squares]
  rw [Real.rpow_two, sq_abs]
  rfl

theorem localMarginals_admissible (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (B : BlockIndex G) :
    PoissonAdmissible (blockGraph G B.val)
      (fun e => (localMarginals G models data B e : ℝ)) := by
  have ht0 : 0 ≤ localFactor G models 2 B.val := by
    rw [localFactor_eq_kappa G models 2 (by norm_num) B.val B.property]
    exact kappa_nonneg _ _
  have ht1 : localFactor G models 2 B.val ≤ 1 := by
    rw [localFactor_eq_kappa G models 2 (by norm_num) B.val B.property]
    exact kappa_le_one _ _
  have ht : localFactor G models 2 B.val ≤ kappa (blockGraph G B.val) 2 :=
    (localFactor_eq_kappa G models 2 (by norm_num) B.val B.property).le
  have h := (le_kappa_iff (blockGraph G B.val) 2 _ ht0 ht1).mp ht
    (data.realization B) (data.supported B)
  simpa only [localMarginals_cast] using h

def extendedMarginals (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (B : BlockIndex G) : G.edgeSet → ℝ :=
  extendByZero (blockEdgeToGlobal G B) (fun e => (localMarginals G models data B e : ℝ))

theorem exists_rational_local_law (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (B : BlockIndex G) :
    ∃ law : FinitePoissonLaw (sampleState G) (extendedMarginals G models data B),
      ∀ s, ∃ q : ℚ, law.weight s = (q : ℝ) := by
  have hnu := blocks_matchingNumber_le_two G models B.val B.property
  have hm := (graph_poisson_iff_pair_capacities (blockGraph G B.val) hnu
    (fun e => (localMarginals G models data B e : ℝ))
    (fun e => by exact_mod_cast localMarginals_nonneg G models data B e)).mp
    (localMarginals_admissible G models data B)
  obtain ⟨law, hq⟩ := exists_rational_pair_law (EdgeCompatible (blockGraph G B.val))
    (fun _ _ h => edgeCompatible_symm _ h) (no_compatible_triangle _ hnu)
    (localMarginals G models data B) (localMarginals_nonneg G models data B) hm
  exact ⟨liftLocalLaw G B _ law, liftLocalLaw_rational G B _ law hq⟩

theorem extendedMarginals_nonowner (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (B : BlockIndex G) (e : G.edgeSet)
    (hB : B ≠ edgeOwner G e) : extendedMarginals G models data B e = 0 := by
  apply extendByZero_eq_zero
  rintro ⟨f, hf⟩
  have ho := owner_blockEdge G B f
  rw [hf] at ho
  exact hB ho.symm

theorem extendedMarginals_owner (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (e : G.edgeSet) :
    extendedMarginals G models data (edgeOwner G e) e =
      ((factorTwo (models (edgeOwner G e)) *
        normalizedSquares (data.piece (edgeOwner G e)) (edgeLeft G e) (edgeRight G e) : ℚ) : ℝ) := by
  let f := (globalEdgeToBlock G e).2
  have he : blockEdgeToGlobal G (edgeOwner G e) f = e := by
    apply Subtype.ext
    rfl
  change extendByZero _ _ e = _
  have h := extendByZero_apply (blockEdgeToGlobal G (edgeOwner G e))
    (fun a => (localMarginals G models data (edgeOwner G e) a : ℝ)) f
  rw [he] at h
  exact h

def sharpMarginal (models : Models G) (M : Matrix V V ℝ) (e : G.edgeSet) : ℝ :=
  (factorTwo (models (edgeOwner G e)) : ℝ) * (M (edgeLeft G e) (edgeRight G e)) ^ 2

theorem allocated_marginal_eq_sharp (models : Models G) {M : Matrix V V ℝ}
    (data : RationalBlockData G M) (e : G.edgeSet) :
    (∑ B : BlockIndex G,
      (data.piece B (edgeLeft G e) (edgeLeft G e) : ℝ) *
      (data.piece B (edgeRight G e) (edgeRight G e) : ℝ) *
      extendedMarginals G models data B e) = sharpMarginal G models M e := by
  rw [Finset.sum_eq_single (edgeOwner G e)]
  · rw [extendedMarginals_owner]
    obtain ⟨hu, hv⟩ := edgeOwner_contains G e
    rw [sharpMarginal, data.factorization (edgeOwner G e) _ hu _ hv (edge_ne G e)]
    push_cast
    ring
  · intro B _ hB
    rw [extendedMarginals_nonowner G models data B e hB]
    simp
  · simp

end

end UnifiedPSD.RationalRankTwoRecipe
