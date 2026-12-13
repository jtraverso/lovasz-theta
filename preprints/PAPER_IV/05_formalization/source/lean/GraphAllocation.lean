import AllocationPrinciple
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# A concrete supported-correlation realization of categorical allocation

Every categorical assignment produces a PSD matrix with diagonal one and
the required graph zeros. Its squared edge coordinates have the barycenter
proved in AllocationPrinciple. No global graph decomposition is assumed.
This supplies the realization half of the common principle for a supplied
family of supported correlation matrices and vertex budgets.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphAllocation

open BlockComposition AllocationPrinciple MatchingGenerating PoissonRankTwo

noncomputable section

variable {B V E : Type*} [Fintype B] [Fintype V] [Fintype E]
  [DecidableEq B] [DecidableEq V] [DecidableEq E]

def SupportedCorrelation (G : SimpleGraph V) (R : Matrix V V ℝ) : Prop :=
  R.PosSemidef ∧ (∀ v, R v v = 1) ∧
    ∀ u v, u ≠ v → ¬ G.Adj u v → R u v = 0

def allocatedMatrix (R : B → Matrix V V ℝ) (choice : V → Option B) : Matrix V V ℝ :=
  fun u v => if u = v then 1 else
    match choice u, choice v with
    | some b, some c => if b = c then R b u v else 0
    | _, _ => 0

def maskMatrix (choice : V → Option B) (b : B) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => if choice v = some b then 1 else 0)

/-- Explicit diagonal masking proves positive semidefiniteness. -/
theorem allocatedMatrix_decomposition (R : B → Matrix V V ℝ)
    (hdiag : ∀ b v, R b v v = 1) (choice : V → Option B) :
    allocatedMatrix R choice =
      Matrix.diagonal (fun v => if choice v = none then 1 else 0) +
        ∑ b, maskMatrix choice b * R b * (maskMatrix choice b).conjTranspose := by
  classical
  ext u v
  by_cases huv : u = v
  · subst v
    cases hu : choice u <;>
      simp [allocatedMatrix, maskMatrix, hu, hdiag,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply]
  · cases hu : choice u <;> cases hv : choice v <;>
      simp [allocatedMatrix, maskMatrix, huv, hu, hv,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply]
    split <;> simp_all

theorem allocatedMatrix_supported (G : SimpleGraph V) (R : B → Matrix V V ℝ)
    (hR : ∀ b, SupportedCorrelation G (R b)) (choice : V → Option B) :
    SupportedCorrelation G (allocatedMatrix R choice) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [allocatedMatrix_decomposition R (fun b => (hR b).2.1) choice]
    apply Matrix.PosSemidef.add
    · apply Matrix.PosSemidef.diagonal
      intro v
      change (0 : ℝ) ≤ if choice v = none then 1 else 0
      split <;> norm_num
    · apply Matrix.posSemidef_sum
      intro b _
      exact (hR b).1.mul_mul_conjTranspose_same (maskMatrix choice b)
  · intro v
    simp [allocatedMatrix]
  · intro u v huv hnonedge
    have hz : ∀ b, R b u v = 0 := fun b => (hR b).2.2 u v huv hnonedge
    cases hu : choice u <;> cases hv : choice v <;>
      simp [allocatedMatrix, huv, hu, hv, hz]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Exclusivity of vertex labels removes cross terms when squaring entries. -/
theorem allocatedMatrix_sq (R : B → Matrix V V ℝ) (choice : V → Option B)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) (e : E) :
    (allocatedMatrix R choice (left e) (right e)) ^ 2 =
      allocatedCoordinate (fun b e => (R b (left e) (right e)) ^ 2)
        left right choice e := by
  classical
  cases hu : choice (left e) <;> cases hv : choice (right e) <;>
    simp [allocatedMatrix, allocatedCoordinate, hdistinct e, hu, hv]
  split <;> simp_all

omit [Fintype E] [DecidableEq E] in
theorem allocatedMatrix_barycenter (R : B → Matrix V V ℝ) (α : V → B → ℝ)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) (e : E) :
    (∑ choice : V → Option B,
      independentWeight (fun v => categoricalWeight (α v)) choice *
        (allocatedMatrix R choice (left e) (right e)) ^ 2) =
      targetCoordinate α (fun b e => (R b (left e) (right e)) ^ 2) left right e := by
  simp_rw [allocatedMatrix_sq R _ left right hdistinct]
  exact allocated_barycenter α _ left right hdistinct e

omit [DecidableEq E] in
/-- A signed objective is dominated by an actual feasible correlation matrix,
not just by an abstract coordinate vector. -/
theorem exists_supported_signed_selection (G : SimpleGraph V)
    (R : B → Matrix V V ℝ) (hR : ∀ b, SupportedCorrelation G (R b))
    (α : V → B → ℝ) (hα : ∀ v b, 0 ≤ α v b)
    (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) (w : E → ℝ) :
    ∃ T : Matrix V V ℝ, SupportedCorrelation G T ∧
      (∑ e, w e * targetCoordinate α
        (fun b e => (R b (left e) (right e)) ^ 2) left right e) ≤
      ∑ e, w e * (T (left e) (right e)) ^ 2 := by
  obtain ⟨choice, hchoice⟩ := allocated_signed_selection α
    (fun b e => (R b (left e) (right e)) ^ 2) left right hdistinct hα hbudget w
  refine ⟨allocatedMatrix R choice, allocatedMatrix_supported G R hR choice, ?_⟩
  simpa only [allocatedMatrix_sq R choice left right hdistinct] using hchoice

/-- The concrete common principle: the same supplied correlation matrices and
vertex budgets yield a feasible signed selection and a Poisson matching law.
The graph-to-family decomposition is not a hypothesis hidden as a value identity. -/
theorem supported_common_budget_principle {S : Type*} [Fintype S]
    (G : SimpleGraph V) (R : B → Matrix V V ℝ)
    (hR : ∀ b, SupportedCorrelation G (R b))
    (α : V → B → ℝ) (hα : ∀ v b, 0 ≤ α v b)
    (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e)
    (states : B → S → Finset E)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ states b s))
    (ρ : B → ℝ)
    (laws : ∀ b, FinitePoissonLaw (states b)
      (fun e => ρ b * (R b (left e) (right e)) ^ 2)) (w : E → ℝ) :
    (∃ T : Matrix V V ℝ, SupportedCorrelation G T ∧
      (∑ e, w e * targetCoordinate α
        (fun b e => (R b (left e) (right e)) ^ 2) left right e) ≤
        ∑ e, w e * (T (left e) (right e)) ^ 2) ∧
    Nonempty (FinitePoissonLaw
      (fun ω : (V → Option B) × (B → S) =>
        gluedState states (fun e => {left e, right e}) ω.1 ω.2)
      (targetCoordinate α (fun b e => ρ b * (R b (left e) (right e)) ^ 2) left right)) ∧
    (∀ ω : (V → Option B) × (B → S),
      matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
        (fun e => e ∈ gluedState states (fun e => {left e, right e}) ω.1 ω.2)) := by
  refine ⟨exists_supported_signed_selection G R hR α hα hbudget left right hdistinct w,
    ⟨?_, ?_⟩⟩
  · exact ⟨allocatedPoissonLaw α hα hbudget states left right hdistinct hmatch _ laws⟩
  · intro ω
    exact gluedState_matching states (fun e => {left e, right e}) hmatch ω.1 ω.2

end

end UnifiedPSD.GraphAllocation
