import PentagonScalar
import GraphReciprocal
import Mathlib.Analysis.Matrix.PosDef

/-! # Extracting all pentagon constraints from an arbitrary supported PSD matrix

Three- and four-vertex principal determinants give the adjacent budgets and
path-minor inequalities used in PentagonScalar. No Gram realization or
matching-polytope membership is assumed as a hypothesis.
-/

open scoped BigOperators Matrix

namespace UnifiedPSD.PentagonPSD

open GraphAllocation GraphReciprocal PentagonScalar

noncomputable section

def pentagon : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩

instance : DecidableRel pentagon.Adj := fun i j =>
  inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))

def squaredEdges (R : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) : ℝ := R i (i + 1) ^ 2

theorem path3_det (a b : ℝ) :
    Matrix.det !![(1 : ℝ), a, 0; a, 1, b; 0, b, 1] = 1 - a ^ 2 - b ^ 2 := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem path4_det (a b c : ℝ) :
    Matrix.det !![(1 : ℝ), a, 0, 0; a, 1, b, 0; 0, b, 1, c; 0, 0, c, 1] =
      1 - a ^ 2 - b ^ 2 - c ^ 2 + a ^ 2 * c ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem path3_submatrix (R : Matrix (Fin 5) (Fin 5) ℝ) (hR : SupportedCorrelation pentagon R)
    (i : Fin 5) :
    R.submatrix (fun j : Fin 3 => i + Fin.castLE (by decide) j) (fun j : Fin 3 => i + Fin.castLE (by decide) j) =
      !![(1 : ℝ), R i (i + 1), 0; R i (i + 1), 1, R (i + 1) (i + 2); 0, R (i + 1) (i + 2), 1] := by
  ext j k
  fin_cases j <;> fin_cases k
  all_goals norm_num [Matrix.submatrix_apply]
  all_goals first
    | exact hR.2.1 _
    | rfl
    | exact supported_symmetric pentagon R hR _ _
    | apply hR.2.2 <;> fin_cases i <;> decide

theorem path4_submatrix (R : Matrix (Fin 5) (Fin 5) ℝ) (hR : SupportedCorrelation pentagon R)
    (i : Fin 5) :
    R.submatrix (fun j : Fin 4 => i + Fin.castLE (by decide) j) (fun j : Fin 4 => i + Fin.castLE (by decide) j) =
      !![(1 : ℝ), R i (i + 1), 0, 0;
        R i (i + 1), 1, R (i + 1) (i + 2), 0;
        0, R (i + 1) (i + 2), 1, R (i + 2) (i + 3);
        0, 0, R (i + 2) (i + 3), 1] := by
  ext j k
  fin_cases j <;> fin_cases k
  all_goals norm_num [Matrix.submatrix_apply]
  all_goals first
    | exact hR.2.1 _
    | rfl
    | exact supported_symmetric pentagon R hR _ _
    | apply hR.2.2 <;> fin_cases i <;> decide

/-- Every arbitrary supported correlation matrix supplies all scalar
constraints; these were not additional assumptions on the input matrix. -/
theorem squaredEdges_constraints (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation pentagon R) : Constraints (squaredEdges R) := by
  refine ⟨fun i => sq_nonneg _, ?_, ?_⟩
  · intro i
    have h := (hR.1.submatrix (fun j : Fin 3 => i + Fin.castLE (by decide) j)).det_nonneg
    rw [path3_submatrix R hR i, path3_det] at h
    dsimp [squaredEdges]
    have he : i + 1 + 1 = i + 2 := by norm_num [add_assoc]
    rw [he]
    linarith
  · intro i
    have h := (hR.1.submatrix (fun j : Fin 4 => i + Fin.castLE (by decide) j)).det_nonneg
    rw [path4_submatrix R hR i, path4_det] at h
    dsimp [squaredEdges]
    have h1 : i + 1 + 1 = i + 2 := by norm_num [add_assoc]
    have h2 : i + 2 + 1 = i + 3 := by norm_num [add_assoc]
    rw [h1, h2]
    exact h

end

end UnifiedPSD.PentagonPSD
