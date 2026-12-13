import BookRealOracle
import PairRationalOracle

/-! The real support functions of the book formula agree with the actual
executable rational evaluator. This identifies the computed outputs with
the mathematical maximum, including every zero and boundary branch. -/

namespace UnifiedPSD.BookOracleEvaluation
open TrianglePlanarHull TriangleRealSupport TriangleRationalOracle
  RationalOracleBounds RationalOracleRealization PairRationalOracle
  BookRealOracle BookGraphCoordinates BookGraphReduction BookRationalOracle
  BookPairImages

noncomputable section

def oracleTriple (a b c : ℚ) : Triple :=
  ![((triangleOracle a b c).r : ℝ), ((triangleOracle a b c).s : ℝ),
    ((triangleOracle a b c).t : ℝ)]

theorem oracleTriple_planar (a b c : ℚ) : oracleTriple a b c ∈ planar := by
  obtain ⟨w, hr, hs, ht, _⟩ := triangleOracle_realized a b c
  refine ⟨w.x, w.y, w.z, w.x_unit, w.y_unit, w.z_unit, ?_⟩
  ext i
  fin_cases i <;> simp [oracleTriple, triple, w.xy, w.xz, w.yz, hr, hs, ht]

theorem support_eq_oracle (a b c : ℚ) :
    support (a : ℝ) (b : ℝ) (c : ℝ) = ((triangleOracle a b c).value : ℝ) := by
  obtain ⟨w, _, _, _, hv⟩ := triangleOracle_realized a b c
  rw [← hv]
  apply le_antisymm
  · obtain ⟨p, ⟨x, y, z, hx, hy, hz, rfl⟩, he⟩ := planar_support_attained a b c
    rw [← he]
    exact w.maximal x y z hx hy hz
  · have h := score_le_support (a : ℝ) b c (triple w.x w.y w.z)
      (planar_subset ⟨w.x, w.y, w.z, w.x_unit, w.y_unit, w.z_unit, rfl⟩)
    change triangleObjective a b c w.x w.y w.z ≤ _ at h
    simpa only [w.attained] using h

theorem pair_formula_eq_oracle (a₁ a₂ b₁ b₂ c : ℚ) :
    ((a₁ : ℝ) + a₂ + b₁ + b₂ + c +
      support ((a₁ : ℝ) - a₂) ((b₁ : ℝ) - b₂) c) / 2 =
      ((pairOracle a₁ a₂ b₁ b₂ c).value : ℝ) := by
  rw [← Rat.cast_sub, ← Rat.cast_sub, support_eq_oracle]
  simp only [pairOracle]
  push_cast
  rfl

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem oracle_pair_realization (i j : Coordinate (ι := ι)) (hij : i ≠ j)
    (a b c : ℚ) : pairImage i j (oracleTriple a b c) ∈ rawImage :=
  planar_pairImage_raw i j hij _ (oracleTriple_planar a b c)

omit [LinearOrder ι] in
theorem pairValue_eq_oracle (a b : ι → ℚ) (c : ℚ) (P : Pair (ι := ι)) :
    pairValue (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c P =
      ((pairOracle (liftLeafRat a P.val.1) (liftLeafRat a P.val.2)
        (liftLeafRat b P.val.1) (liftLeafRat b P.val.2) c).value : ℝ) := by
  have ha := cast_liftLeafRat a
  have hb := cast_liftLeafRat b
  dsimp [pairValue]
  rw [← ha, ← hb]
  exact pair_formula_eq_oracle _ _ _ _ _

end
end UnifiedPSD.BookOracleEvaluation
