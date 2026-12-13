import BookOracleEvaluation

/-! The two exact book examples printed after Proposition 3.2, including
actual supported PSD optimizers and every displayed squared coordinate. -/

namespace UnifiedPSD.BookExactExamples
open BookOracleEvaluation BookRealOracle BookRationalOracle BookGraphCoordinates
  BookGraphReduction BookPairImages GraphAllocation GraphRationality
  RationalOracleBounds PairRationalOracle TriangleRationalOracle TriangleSupportScalar

noncomputable section

def triangleWeight : (@bookGraph (Fin 1)).edgeSet → ℝ :=
  graphWeight (fun _ => 1) (fun _ => 1) (-1)

def diamondA : Fin 2 → ℚ := ![1, 0]
def diamondB : Fin 2 → ℚ := ![0, 1]

def diamondWeight : (@bookGraph (Fin 2)).edgeSet → ℝ :=
  graphWeight (fun i => (diamondA i : ℝ)) (fun i => (diamondB i : ℝ)) 1

theorem triangle_pair_bound (i j : BookVertex (Fin 1)) (hij : i ≠ j) :
    ((pairOracle (liftLeafRat (fun _ => 1) i) (liftLeafRat (fun _ => 1) j)
      (liftLeafRat (fun _ => 1) i) (liftLeafRat (fun _ => 1) j) (-1)).value : ℝ) ≤ 5 / 4 := by
  rcases i with (i | i) <;> rcases j with (j | j)
  all_goals fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | norm_num [liftLeafRat, pairOracle, triangleOracle,
      bestRationalRadius, bestRationalParameter, bestRationalValue, signQ]

theorem diamond_pair_bound (i j : BookVertex (Fin 2)) (hij : i ≠ j) :
    ((pairOracle (liftLeafRat diamondA i) (liftLeafRat diamondA j)
      (liftLeafRat diamondB i) (liftLeafRat diamondB j) 1).value : ℝ) ≤ 9 / 4 := by
  rcases i with (i | i) <;> rcases j with (j | j)
  all_goals fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | norm_num [liftLeafRat, diamondA, diamondB,
      pairOracle, triangleOracle, bestRationalRadius, bestRationalParameter,
      bestRationalValue, signQ]

theorem triangle_optimizer :
    ∃ R : Matrix (BookVertex (Fin 1)) (BookVertex (Fin 1)) ℝ,
      SupportedCorrelation bookGraph R ∧
      R firstHub (.inr 0) ^ 2 = 3 / 4 ∧
      R secondHub (.inr 0) ^ 2 = 3 / 4 ∧
      R firstHub secondHub ^ 2 = 1 / 4 ∧
      objective bookGraph triangleWeight R = 5 / 4 := by
  obtain ⟨R, hR, he⟩ := oracle_pair_realization
    (ι := Fin 1) (.inr 0) (.inl false) (by simp) 1 1 (-1)
  have hs : rawSquares R = pairImage (.inr 0) (.inl false) (oracleTriple 1 1 (-1)) := he
  have h1 := congrFun hs (some (.inl 0))
  have h2 := congrFun hs (some (.inr 0))
  have hc := congrFun hs none
  norm_num [rawSquares, pairImage, oracleTriple, triangleOracle,
    bestRationalRadius, bestRationalParameter, bestRationalValue] at h1 h2 hc
  refine ⟨R, hR, h1, h2, hc, ?_⟩
  rw [triangleWeight, graph_objective _ _ _ R hR, bookLinear_apply]
  norm_num [rawSquares, h1, h2, hc]

theorem diamond_optimizer :
    ∃ R : Matrix (BookVertex (Fin 2)) (BookVertex (Fin 2)) ℝ,
      SupportedCorrelation bookGraph R ∧
      R firstHub (.inr 0) ^ 2 = 3 / 4 ∧
      R firstHub (.inr 1) ^ 2 = 1 / 4 ∧
      R secondHub (.inr 0) ^ 2 = 1 / 4 ∧
      R secondHub (.inr 1) ^ 2 = 3 / 4 ∧
      R firstHub secondHub ^ 2 = 3 / 4 ∧
      objective bookGraph diamondWeight R = 9 / 4 := by
  obtain ⟨R, hR, he⟩ := oracle_pair_realization
    (ι := Fin 2) (.inr 0) (.inr 1) (by simp) 1 (-1) 1
  have hs : rawSquares R = pairImage (.inr 0) (.inr 1) (oracleTriple 1 (-1) 1) := he
  have h1 := congrFun hs (some (.inl 0))
  have h2 := congrFun hs (some (.inl 1))
  have h3 := congrFun hs (some (.inr 0))
  have h4 := congrFun hs (some (.inr 1))
  have hc := congrFun hs none
  norm_num [rawSquares, pairImage, oracleTriple, triangleOracle,
    bestRationalRadius, bestRationalParameter, bestRationalValue] at h1 h2 h3 h4 hc
  refine ⟨R, hR, h1, h2, h3, h4, hc, ?_⟩
  rw [diamondWeight, graph_objective _ _ _ R hR, bookLinear_apply]
  norm_num [diamondA, diamondB, Fin.sum_univ_two, rawSquares, h1, h2, h3, h4, hc]

theorem triangle_phi : phi (@bookGraph (Fin 1)) triangleWeight = 5 / 4 := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := optimal_pair (fun _ : Fin 1 => 1) (fun _ => 1) (-1)
    change phi bookGraph (graphWeight _ _ _) ≤ _
    rw [hP]
    have he := pairValue_eq_oracle (fun _ : Fin 1 => 1) (fun _ => 1) (-1) P
    norm_num only [Rat.cast_one, Rat.cast_neg] at he
    rw [he]
    exact triangle_pair_bound P.val.1 P.val.2 (pair_ne P)
  · obtain ⟨R, hR, _, _, _, hv⟩ := triangle_optimizer
    rw [← hv]
    exact objective_le_phi _ _ R hR

theorem diamond_phi : phi (@bookGraph (Fin 2)) diamondWeight = 9 / 4 := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := optimal_pair
      (fun i => (diamondA i : ℝ)) (fun i => (diamondB i : ℝ)) 1
    change phi bookGraph (graphWeight _ _ _) ≤ _
    rw [hP]
    have he := pairValue_eq_oracle diamondA diamondB 1 P
    norm_num only [Rat.cast_one] at he
    rw [he]
    exact diamond_pair_bound P.val.1 P.val.2 (pair_ne P)
  · obtain ⟨R, hR, _, _, _, _, _, hv⟩ := diamond_optimizer
    rw [← hv]
    exact objective_le_phi _ _ R hR

end
end UnifiedPSD.BookExactExamples
