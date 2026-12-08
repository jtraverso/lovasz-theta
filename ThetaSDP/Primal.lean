module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The trace-one SDP, independently developed from Mathlib.
The compactness proof uses a Gram factorization and entrywise bounds. -/

noncomputable section

open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V]

def objective (X : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, X i j

def Feasible (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ i j, G.Adj i j → X i j = 0

def feasibleSet (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {X | Feasible G X}

def theta (G : SimpleGraph V) : ℝ :=
  sSup (objective '' feasibleSet G)

def allOnes : Matrix V V ℝ := fun _ _ => 1

theorem objective_smul (a : ℝ) (X : Matrix V V ℝ) :
    objective (a • X) = a * objective X := by
  simp [objective, Finset.mul_sum]

theorem objective_nonneg {X : Matrix V V ℝ} (hX : X.PosSemidef) :
    0 ≤ objective X := by
  simpa [objective, Matrix.mulVec, dotProduct] using
    hX.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))

/-- Every entry of a trace-one PSD matrix is in the compact interval [-1,1].
This bound does not require the graph constraints or a nonempty index type. -/
theorem entry_mem_Icc {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (ht : X.trace = 1) (i j : V) : X i j ∈ Set.Icc (-1 : ℝ) 1 := by
  classical
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have he (a b : V) : X a b = ∑ k, M k a * M k b := by
    rw [hM]
    simp [Matrix.mul_apply]
  have hd (a : V) : X a a ≤ 1 := by
    have h := Finset.single_le_sum
      (f := fun k : V => X k k) (fun k _ => hX.diag_nonneg (i := k))
      (Finset.mem_univ a)
    change X a a ≤ X.trace at h
    simpa [ht] using h
  have hu : (∑ k : V, 2 * (M k i * M k j)) ≤
      ∑ k : V, (M k i * M k i + M k j * M k j) := by
    apply Finset.sum_le_sum
    intro k _
    nlinarith [sq_nonneg (M k i - M k j)]
  have hl : (∑ k : V, (-2 : ℝ) * (M k i * M k j)) ≤
      ∑ k : V, (M k i * M k i + M k j * M k j) := by
    apply Finset.sum_le_sum
    intro k _
    nlinarith [sq_nonneg (M k i + M k j)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← he i j, ← he i i, ← he j j] at hu hl
  exact ⟨by linarith [hd i, hd j], by linarith [hd i, hd j]⟩

theorem feasible_isClosed (G : SimpleGraph V) : IsClosed (feasibleSet G) := by
  let T : Set (Matrix V V ℝ) := {X | X.trace = 1}
  let E : Set (Matrix V V ℝ) :=
    ⋂ (i : V) (j : V) (_h : G.Adj i j), {X | X i j = 0}
  have hT : IsClosed T := isClosed_eq continuous_id.matrix_trace continuous_const
  have hE : IsClosed E :=
    isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.matrix_elem i j) continuous_const
  have heq : feasibleSet G = {X | X.PosSemidef} ∩ T ∩ E := by
    ext X
    simp [feasibleSet, Feasible, T, E, and_assoc]
  rw [heq]
  exact (Matrix.posSemidef_is_closed.inter hT).inter hE

theorem feasible_isCompact (G : SimpleGraph V) : IsCompact (feasibleSet G) := by
  have hbox : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set (Matrix V V ℝ)) :=
    isCompact_Icc.matrix
  apply hbox.of_isClosed_subset (feasible_isClosed G)
  intro X hX
  change ∀ i j, X i j ∈ Set.Icc (-1 : ℝ) 1
  exact entry_mem_Icc hX.1 hX.2.1

theorem objective_continuous : Continuous (objective : Matrix V V ℝ → ℝ) := by
  unfold objective
  fun_prop

/-- A single diagonal unit gives a feasible point of objective one. -/
theorem exists_feasible_unit [Nonempty V] (G : SimpleGraph V) :
    ∃ X, Feasible G X ∧ objective X = 1 := by
  classical
  let v : V := Classical.choice (inferInstance : Nonempty V)
  let d : V → ℝ := fun i => if i = v then 1 else 0
  let X := Matrix.diagonal d
  have hd : 0 ≤ d := by
    intro i
    dsimp [d]
    split <;> norm_num
  have hrow (i : V) : (∑ j, X i j) = d i := by
    simp [X, Matrix.diagonal_apply]
  refine ⟨X, ⟨Matrix.PosSemidef.diagonal hd, ?_, ?_⟩, ?_⟩
  · simp [X, Matrix.trace, d]
  · intro i j hij
    simp [X, Matrix.diagonal_apply, hij.ne]
  · simp [objective, hrow, d]

theorem feasible_nonempty [Nonempty V] (G : SimpleGraph V) :
    (feasibleSet G).Nonempty := by
  obtain ⟨X, hX, _⟩ := exists_feasible_unit G
  exact ⟨X, hX⟩

theorem objective_bddAbove (G : SimpleGraph V) :
    BddAbove (objective '' feasibleSet G) :=
  (feasible_isCompact G).bddAbove_image objective_continuous.continuousOn

theorem objective_le_theta {G : SimpleGraph V} {X : Matrix V V ℝ}
    (hX : Feasible G X) : objective X ≤ theta G :=
  le_csSup (objective_bddAbove G) ⟨X, hX, rfl⟩

theorem one_le_theta [Nonempty V] (G : SimpleGraph V) : 1 ≤ theta G := by
  obtain ⟨X, hX, hobj⟩ := exists_feasible_unit G
  simpa [hobj] using objective_le_theta hX

theorem exists_theta_maximizer [Nonempty V] (G : SimpleGraph V) :
    ∃ X, Feasible G X ∧ objective X = theta G := by
  obtain ⟨X, hX, hmax⟩ := (feasible_isCompact G).exists_isMaxOn
    (feasible_nonempty G) objective_continuous.continuousOn
  refine ⟨X, hX, le_antisymm (objective_le_theta hX) ?_⟩
  apply csSup_le ((feasible_nonempty G).image objective)
  rintro _ ⟨Y, hY, rfl⟩
  exact hmax hY

end ThetaSDP
