import GraphPoweredRetention
import GraphTriangle
import EdgeLawTransport
import UnifiedPSD.C4Gram
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # The actual square graph and its finite seven-state companion

This module supplies the graph-to-state equivalence, so the existing scalar
and Gram proofs give statements about κ of a graph with all its matchings.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphC4

open PoissonRankTwo GraphAllocation GraphPairCapacity GraphPoweredRetention
open GraphReciprocal GraphTriangle EdgeLawTransport GeneralPairCapacity C4Gram

noncomputable section

def square : SimpleGraph (Fin 4) where
  Adj i j := (i.val + j.val) % 2 = 1
  symm := ⟨by intro i j h; simpa only [Nat.add_comm] using h⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩

instance : DecidableRel square.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + j.val) % 2 = 1))

theorem square_eq_cycleGraph : square = SimpleGraph.cycleGraph 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def edgeLabel (i : Fin 4) : square.edgeSet :=
  ⟨s(i, i + 1), by fin_cases i <;> decide⟩

theorem edgeLabel_injective : Function.Injective edgeLabel := by
  intro i j h
  have he := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> norm_num [edgeLabel, Sym2.eq_iff] at *

theorem edgeLabel_surjective : Function.Surjective edgeLabel := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i i j
  have h := square.mem_edgeSet.mp he
  fin_cases i <;> fin_cases j <;> simp [square] at h
  all_goals solve
    | refine ⟨0, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide
    | refine ⟨1, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide
    | refine ⟨2, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide
    | refine ⟨3, ?_⟩; apply Subtype.ext; dsimp [edgeLabel] <;> decide

def edgeEquiv : Fin 4 ≃ square.edgeSet :=
  Equiv.ofBijective edgeLabel ⟨edgeLabel_injective, edgeLabel_surjective⟩

theorem edgeLabel_compatible (i j : Fin 4) :
    EdgeCompatible square (edgeLabel i) (edgeLabel j) ↔ C4Compatible i j := by
  fin_cases i <;> fin_cases j <;> decide

def stateFromSeven (ω : Fin 7) : MatchingState square :=
  ⟨(c4State ω).map edgeEquiv.toEmbedding, by
    intro e he f hf hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hf
    exact (edgeLabel_compatible i j).mpr
      (c4State_is_matching ω i hi j hj (fun hij => hne (congrArg edgeLabel hij)))⟩

theorem restricted_is_c4_matching (s : MatchingState square) :
    C4IsMatching (restrictState edgeEquiv.toEmbedding s.val) := by
  intro i hi j hj hij
  exact (edgeLabel_compatible i j).mp
    (s.property ((mem_restrictState _ _ _).mp hi) ((mem_restrictState _ _ _).mp hj)
      (fun h => hij (edgeLabel_injective h)))

def stateToSeven (s : MatchingState square) : Fin 7 :=
  Classical.choose (c4State_complete _ (restricted_is_c4_matching s))

theorem stateToSeven_spec (s : MatchingState square) :
    c4State (stateToSeven s) = restrictState edgeEquiv.toEmbedding s.val :=
  Classical.choose_spec (c4State_complete _ (restricted_is_c4_matching s))

/-- Exact equivalence with laws on all actual square matchings. -/
theorem poisson_iff_seven (z : Fin 4 → ℝ) :
    PoissonAdmissible square (fun e => z (edgeEquiv.symm e)) ↔
      Nonempty (FinitePoissonLaw c4State z) := by
  constructor
  · rintro ⟨law⟩
    have hlaw := restrictLaw edgeEquiv.toEmbedding (fun s : MatchingState square => s.val)
      (fun e => z (edgeEquiv.symm e)) law
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hlaw
    exact ⟨pushforwardLaw _ c4State stateToSeven stateToSeven_spec z hlaw⟩
  · rintro ⟨law⟩
    have hlaw := mapLaw edgeEquiv.toEmbedding c4State z law
    have hz : extendByZero edgeEquiv.toEmbedding z = fun e => z (edgeEquiv.symm e) := by
      funext e
      obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
      change extendByZero edgeEquiv.toEmbedding z (edgeEquiv.toEmbedding i) =
        z (edgeEquiv.symm (edgeEquiv i))
      rw [extendByZero_apply, Equiv.symm_apply_apply]
    rw [hz] at hlaw
    exact ⟨pushforwardLaw _ (fun s : MatchingState square => s.val)
      stateFromSeven (fun _ => rfl) _ hlaw⟩

theorem edgeLabel_value (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : SupportedCorrelation square R) (i : Fin 4) :
    R (edgeLeft square (edgeLabel i)) (edgeRight square (edgeLabel i)) = R i (i + 1) := by
  have hadj : square.Adj i (i + 1) := by fin_cases i <;> decide
  exact edgeOfAdj_value square R hR hadj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gram_supported (U : Fin 4 → H) (hU : ∀ i, ‖U i‖ = 1)
    (h02 : inner ℝ (U 0) (U 2) = 0) (h13 : inner ℝ (U 1) (U 3) = 0) :
    SupportedCorrelation square (Matrix.gram ℝ U) := by
  refine ⟨Matrix.posSemidef_gram ℝ U, ?_, ?_⟩
  · intro i
    simp [Matrix.gram_apply, hU]
  · intro i j hij hnon
    have h20 : inner ℝ (U 2) (U 0) = 0 := by rw [real_inner_comm, h02]
    have h31 : inner ℝ (U 3) (U 1) = 0 := by rw [real_inner_comm, h13]
    fin_cases i <;> fin_cases j <;>
      simp_all [square, Matrix.gram_apply]

theorem poweredEdge_two_gram (U : Fin 4 → H)
    (hU : SupportedCorrelation square (Matrix.gram ℝ U)) (i : Fin 4) :
    poweredEdge square (Matrix.gram ℝ U) 2 (edgeLabel i) = c4GramSquares U i := by
  unfold poweredEdge
  rw [edgeLabel_value _ hU, Real.rpow_two, sq_abs]
  fin_cases i <;> simp [Matrix.gram_apply, c4GramSquares]

theorem gram_poisson_iff_seven (U : Fin 4 → H)
    (hU : SupportedCorrelation square (Matrix.gram ℝ U)) (t : ℝ) :
    PoissonAdmissible square (fun e => t * poweredEdge square (Matrix.gram ℝ U) 2 e) ↔
      Nonempty (FinitePoissonLaw c4State (fun i => t * c4GramSquares U i)) := by
  have heq : (fun e => t * poweredEdge square (Matrix.gram ℝ U) 2 e) =
      (fun e => t * c4GramSquares U (edgeEquiv.symm e)) := by
    funext e
    obtain ⟨i, rfl⟩ := edgeEquiv.surjective e
    rw [Equiv.symm_apply_apply]
    congr 1
    exact poweredEdge_two_gram U hU i
  rw [heq]
  exact poisson_iff_seven (fun i => t * c4GramSquares U i)

theorem kappa_square_two_lower : 7 / 8 ≤ kappa square 2 := by
  apply (le_kappa_iff square 2 (7 / 8) (by norm_num) (by norm_num)).mpr
  intro R hR
  obtain ⟨U, rfl⟩ := GraphGramCut.exists_gram_realization R hR.1
  have hU : ∀ i, ‖U i‖ = 1 := by
    intro i
    have hd := hR.2.1 i
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hd
    nlinarith [norm_nonneg (U i)]
  have h02 := hR.2.2 0 2 (by decide) (by decide)
  have h13 := hR.2.2 1 3 (by decide) (by decide)
  rw [Matrix.gram_apply] at h02 h13
  exact (gram_poisson_iff_seven U hR (7 / 8)).mpr
    (c4_gram_seven_eighths_poisson U hU h02 h13)

/-- Theorem 4.6 on the actual sparse PSD image, with the attained supremum. -/
theorem kappa_square_two : kappa square 2 = 7 / 8 := by
  apply le_antisymm _ kappa_square_two_lower
  by_contra hn
  have ht : 7 / 8 < kappa square 2 := lt_of_not_ge hn
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he : ‖e‖ = 1 := by simp [e]
  have hf : ‖f‖ = 1 := by simp [f]
  have hef : inner ℝ e f = 0 := by simp [e, f, EuclideanSpace.inner_single_left]
  obtain ⟨U, hU, h02, h13, _, hbad⟩ := c4_sharp_gram_witness e f he hf hef
  have hR := gram_supported U hU h02 h13
  have hlaw := (mem_powered_retentionFactors_iff square 2 (kappa square 2)).mp
    (kappa_mem square 2) |>.2.2 (Matrix.gram ℝ U) hR
  exact hbad (kappa square 2) ht (kappa_le_one square 2)
    ((gram_poisson_iff_seven U hR (kappa square 2)).mp hlaw)

end

end UnifiedPSD.GraphC4
