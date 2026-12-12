import HouseGramCoordinates
import GraphRationality
import GraphTriangle

/-! # The exact irrational optimum of the actual house graph

Every supported PSD matrix is bounded via its Gram representation and the
proved coordinate reduction. The existing exact coordinate witness is
lifted to a supported Gram matrix and evaluated by the graph objective.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphHouse

open GraphAllocation GraphGramCut GraphReciprocal GraphTriangle GraphRationality
open HouseScalar HouseGramCoordinates HouseCoordinateMaximum

noncomputable section

def house : SimpleGraph (Fin 5) where
  Adj i j := s(i, j) ∈ ({s(0, 1), s(0, 3), s(1, 2), s(2, 3), s(0, 4), s(1, 4)} : Finset (Sym2 (Fin 5)))
  symm := ⟨by intro i j h; simpa only [show s(j, i) = s(i, j) from Sym2.eq_swap] using h⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩

instance : DecidableRel house.Adj := fun i j =>
  inferInstanceAs (Decidable (s(i, j) ∈ ({s(0, 1), s(0, 3), s(1, 2), s(2, 3), s(0, 4), s(1, 4)} : Finset (Sym2 (Fin 5)))))

def ends : Fin 6 → Fin 5 × Fin 5 := ![(0, 3), (1, 2), (0, 1), (2, 3), (0, 4), (1, 4)]

def edgeLabel (i : Fin 6) : house.edgeSet :=
  ⟨s((ends i).1, (ends i).2), by fin_cases i <;> decide⟩

theorem edgeLabel_injective : Function.Injective edgeLabel := by
  intro i j h
  have he := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> norm_num [edgeLabel, ends, Sym2.eq_iff] at *

theorem edgeLabel_surjective : Function.Surjective edgeLabel := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i i j
  have h := house.mem_edgeSet.mp he
  fin_cases i <;> fin_cases j <;> simp [house] at h
  all_goals solve
    | refine ⟨0, ?_⟩; apply Subtype.ext; dsimp [edgeLabel, ends] <;> decide
    | refine ⟨1, ?_⟩; apply Subtype.ext; dsimp [edgeLabel, ends] <;> decide
    | refine ⟨2, ?_⟩; apply Subtype.ext; dsimp [edgeLabel, ends] <;> decide
    | refine ⟨3, ?_⟩; apply Subtype.ext; dsimp [edgeLabel, ends] <;> decide
    | refine ⟨4, ?_⟩; apply Subtype.ext; dsimp [edgeLabel, ends] <;> decide
    | refine ⟨5, ?_⟩; apply Subtype.ext; dsimp [edgeLabel, ends] <;> decide

def edgeEquiv : Fin 6 ≃ house.edgeSet :=
  Equiv.ofBijective edgeLabel ⟨edgeLabel_injective, edgeLabel_surjective⟩

def weightVector : Fin 6 → ℚ := ![1, 1, -1, 0, 2, 2]
def weight (e : house.edgeSet) : ℚ := weightVector (edgeEquiv.symm e)

def matrixScore (R : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  -(R 0 1) ^ 2 + (R 0 3) ^ 2 + (R 1 2) ^ 2 + 2 * (R 0 4) ^ 2 + 2 * (R 1 4) ^ 2

theorem edgeLabel_value (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation house R) (i : Fin 6) :
    R (edgeLeft house (edgeLabel i)) (edgeRight house (edgeLabel i)) =
      R (ends i).1 (ends i).2 :=
  edgeOfAdj_value house R hR (by fin_cases i <;> decide)

theorem objective_eq_matrixScore (R : Matrix (Fin 5) (Fin 5) ℝ)
    (hR : SupportedCorrelation house R) :
    GraphRationality.objective house (fun e => (weight e : ℝ)) R = matrixScore R := by
  unfold GraphRationality.objective
  change (∑ e, (weight e : ℝ) * (R (edgeLeft house e) (edgeRight house e)) ^ 2) = _
  rw [← edgeEquiv.sum_comp]
  have hw (i : Fin 6) : weight (edgeEquiv i) = weightVector i := by
    simp only [weight, Equiv.symm_apply_apply]
  simp_rw [hw]
  change (∑ i : Fin 6, (weightVector i : ℝ) * (R (edgeLeft house (edgeLabel i))
    (edgeRight house (edgeLabel i))) ^ 2) = _
  simp_rw [edgeLabel_value R hR]
  norm_num [Fin.sum_univ_succ, weightVector, ends, matrixScore]
  ring

/-- Every matrix in the sparse elliptope satisfies the exact global upper bound. -/
theorem matrixScore_le (R : Matrix (Fin 5) (Fin 5) ℝ) (hR : SupportedCorrelation house R) :
    matrixScore R ≤ houseV := by
  obtain ⟨U, rfl⟩ := exists_gram_realization R hR.1
  have hn (i : Fin 5) : ‖U i‖ = 1 := by
    have hd := hR.2.1 i
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hd
    nlinarith [norm_nonneg (U i)]
  have h02 := hR.2.2 0 2 (by decide) (by decide)
  have h13 := hR.2.2 1 3 (by decide) (by decide)
  have h24 := hR.2.2 2 4 (by decide) (by decide)
  have h34 := hR.2.2 3 4 (by decide) (by decide)
  exact gram_upper (U 0) (U 1) (U 2) (U 3) (U 4) (hn 0) (hn 1) (hn 2) (hn 3) (hn 4)
    h02 h13 h24 h34

def tripleVector (u : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u.1, u.2.1, u.2.2]

theorem tripleVector_inner (u v : ℝ × ℝ × ℝ) : inner ℝ (tripleVector u) (tripleVector v) = houseDot u v := by
  simp [tripleVector, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ, houseDot]
  ring

theorem houseDot_comm (u v : ℝ × ℝ × ℝ) : houseDot u v = houseDot v u := by
  unfold houseDot
  ring

def witnessRaw : Fin 5 → ℝ × ℝ × ℝ := ![houseU1, houseU2, houseU3, houseU4, houseU5]
def witnessFamily (i : Fin 5) : EuclideanSpace ℝ (Fin 3) := tripleVector (witnessRaw i)
def witnessMatrix : Matrix (Fin 5) (Fin 5) ℝ := Matrix.gram ℝ witnessFamily

theorem witnessMatrix_entry (i j : Fin 5) : witnessMatrix i j = houseDot (witnessRaw i) (witnessRaw j) :=
  tripleVector_inner _ _

theorem witnessMatrix_supported : SupportedCorrelation house witnessMatrix := by
  refine ⟨Matrix.posSemidef_gram ℝ witnessFamily, ?_, ?_⟩
  · intro i
    obtain ⟨h1, h2, h3, h4, h5⟩ := house_coordinate_unit_norms
    fin_cases i <;> simp_all [witnessMatrix_entry, witnessRaw]
  · intro i j hij hn
    obtain ⟨h02, h13, h24, h34⟩ := house_coordinate_nonedges
    have h20 := (houseDot_comm houseU3 houseU1).trans h02
    have h31 := (houseDot_comm houseU4 houseU2).trans h13
    have h42 := (houseDot_comm houseU5 houseU3).trans h24
    have h43 := (houseDot_comm houseU5 houseU4).trans h34
    fin_cases i <;> fin_cases j <;>
      simp_all [house, witnessMatrix_entry, witnessRaw]

theorem witnessMatrix_score : matrixScore witnessMatrix = houseV := by
  simpa [matrixScore, witnessMatrix_entry, witnessRaw] using house_coordinate_objective


/-- Proposition 3.6: the graph optimum for the explicit integer weights is
exactly 20−12√2, with both the bound and attaining matrix fully derived. -/
theorem phi_integer_witness : phi house (fun e => (weight e : ℝ)) = 20 - 12 * Real.sqrt 2 := by
  calc
    _ = GraphRationality.objective house (fun e => (weight e : ℝ)) witnessMatrix :=
      phi_eq_of_maximizer house _ witnessMatrix witnessMatrix_supported (by
        intro R hR
        rw [objective_eq_matrixScore R hR,
          objective_eq_matrixScore witnessMatrix witnessMatrix_supported, witnessMatrix_score]
        exact matrixScore_le R hR)
    _ = 20 - 12 * Real.sqrt 2 := by
      rw [objective_eq_matrixScore witnessMatrix witnessMatrix_supported, witnessMatrix_score]
      rfl

theorem not_universallyRational : ¬ UniversallyRational house := by
  intro h
  obtain ⟨q, hq⟩ := h weight
  rw [phi_integer_witness] at hq
  exact houseV_irrational ⟨q, hq.symm⟩

end

end UnifiedPSD.GraphHouse
