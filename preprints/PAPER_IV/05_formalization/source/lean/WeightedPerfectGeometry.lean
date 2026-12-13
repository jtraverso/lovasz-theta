import OAI.Combinatorics.PerfectMatching.FeasibilityRepair

/-!
# A quantitative integer gap for complete-graph matching

The exact-box, relaxed-degree and relaxed-odd-cut system used by the
separation algorithm has a controlled error. Its acceptance is turned into
an actual perfect matching with the required integer weight. Conversely,
an actual matching supplies an explicit neighborhood of feasible points by
mixing its indicator with the uniform perfect-matching marginal vector.

The matrix repair theorem is reused from the pinned openai/math source.
No optimal matching, polyhedral separation oracle or interior point is an
input to the eventual decision procedure.
-/

open scoped BigOperators

namespace UnifiedPSD.WeightedPerfectGeometry

open OAI.BinaryMatching OAI.MatchingEntropy

noncomputable section

variable {n : ℕ}

def score (w : Pair n → ℤ) (x : Pair n → ℝ) : ℝ :=
  ∑ e, (w e : ℝ) * x e

def matchingScore (w : Pair n → ℤ) (M : (completeGraph n).Matching) : ℤ :=
  ∑ e ∈ M.val, w e

def weightMass (w : Pair n → ℤ) : ℝ := ∑ e, |(w e : ℝ)|

def weightBound (w : Pair n → ℤ) : ℝ := 1 + weightMass w

theorem weightMass_nonneg (w : Pair n → ℤ) : 0 ≤ weightMass w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem weightBound_pos (w : Pair n → ℤ) : 0 < weightBound w := by
  have := weightMass_nonneg w
  dsimp [weightBound]
  linarith

theorem one_le_weightBound (w : Pair n → ℤ) : 1 ≤ weightBound w := by
  have := weightMass_nonneg w
  dsimp [weightBound]
  linarith

theorem score_add_smul (w : Pair n → ℤ) (x y : Pair n → ℝ) (a b : ℝ) :
    score w (a • x + b • y) = a * score w x + b * score w y := by
  simp [score, Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_left_comm]

theorem score_indicator (w : Pair n → ℤ) (M : (completeGraph n).Matching) :
    score w ((completeGraph n).indicator M) = (matchingScore w M : ℝ) := by
  simp [score, matchingScore, LooplessGraph.indicator, mul_ite]

theorem score_distance (w : Pair n → ℤ) (x y : Pair n → ℝ)
    (d : ℝ) (h : ∀ e, |x e - y e| ≤ d) :
    |score w x - score w y| ≤ d * weightMass w := by
  have he : score w x - score w y = ∑ e, (w e : ℝ) * (x e - y e) := by
    simp [score, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ e, |(w e : ℝ) * (x e - y e)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, |(w e : ℝ)| * d := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h e) (abs_nonneg _)
    _ = d * weightMass w := by rw [← Finset.sum_mul]; unfold weightMass; ring

theorem score_bound_on_hull (w : Pair n → ℤ) (b : ℝ)
    (hM : ∀ M : (completeGraph n).Matching, (matchingScore w M : ℝ) ≤ b)
    (x : Pair n → ℝ) (hx : x ∈ (completeGraph n).polytope) : score w x ≤ b := by
  have hc : Convex ℝ {x : Pair n → ℝ | score w x ≤ b} := by
    intro x hx y hy a c ha hc hac
    change score w (a • x + c • y) ≤ b
    rw [score_add_smul]
    calc
      _ ≤ a * b + c * b := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
      _ = b := by rw [← add_mul, hac, one_mul]
  apply convexHull_min (s := Set.range ((completeGraph n).indicator)) ?_ hc hx
  rintro _ ⟨M, rfl⟩
  simpa only [Set.mem_ofPred_eq, score_indicator] using hM M

/-- The precise feasibility system queried by the algorithm. Nonnegativity
and the upper coordinate bounds are exact; only degrees and odd cuts are
relaxed. Thus every call to minimum odd cut has nonnegative capacities. -/
def RelaxedFeasible (w : Pair n → ℤ) (K : ℤ) (ε : ℝ) (x : Pair n → ℝ) : Prop :=
  (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v, |(completeGraph n).degree x v - 1| ≤ ε) ∧
  (∀ S : Finset (Fin n), Odd S.card → 1 - ε ≤ (completeGraph n).cutMass x S) ∧
  (K : ℝ) - 1 / 4 ≤ score w x

/-- The integer objective cannot hide inside the quantitative repair error.
The conclusion is an actual finite perfect matching, not just LP feasibility. -/
theorem integer_gap (hn : 4 ≤ n) (heven : Even n)
    (w : Pair n → ℤ) (K : ℤ) (ε : ℝ) (hε : 0 ≤ ε)
    (herror : (2 + 10 * (n : ℝ) ^ 2) * ε * weightMass w ≤ 1 / 4)
    (x : Pair n → ℝ) (hx : RelaxedFeasible w K ε x) :
    ∃ M : (completeGraph n).Matching, K ≤ matchingScore w M := by
  obtain ⟨y, hy, hclose⟩ := feasibility_repair hn heven hx.1 hε hx.2.1 hx.2.2.1
  have hd := (abs_le.mp (score_distance w y x _ hclose)).1
  have hl : (K : ℝ) - 1 / 2 ≤ score w y := by linarith [hx.2.2.2]
  by_contra hm
  push Not at hm
  have hb : score w y ≤ (K : ℝ) - 1 := by
    apply score_bound_on_hull w _ ?_ y hy
    intro M
    have hi : matchingScore w M ≤ K - 1 := by have := hm M; omega
    exact_mod_cast hi
  linarith

def center (M : (completeGraph n).Matching) (ε : ℝ) : Pair n → ℝ :=
  (1 - ε) • (completeGraph n).indicator M + ε • uniform n

theorem center_mem (hn : 4 ≤ n) (heven : Even n)
    (M : (completeGraph n).Matching) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    center M ε ∈ (completeGraph n).polytope := by
  apply (convex_convexHull ℝ (Set.range ((completeGraph n).indicator)))
    (subset_convexHull ℝ _ (Set.mem_range_self M)) (uniform_feasible hn heven)
    (sub_nonneg.mpr hε1) hε
  ring

theorem center_bounds (hn : 4 ≤ n) (M : (completeGraph n).Matching)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (e : Pair n) :
    ε / (n : ℝ) ≤ center M ε e ∧ center M ε e ≤ 1 - ε / 2 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hu : 1 / (n : ℝ) ≤ uniform n e := by
    unfold uniform
    exact one_div_le_one_div_of_le hnm (by linarith)
  have hu2 : uniform n e ≤ 1 / 2 := by
    unfold uniform
    apply (div_le_iff₀ hnm).mpr
    linarith
  have hx0 := (completeGraph n).indicator_nonneg M e
  have hx1 := (completeGraph n).indicator_le_one M e
  have ht : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  change ε / (n : ℝ) ≤ (1 - ε) * (completeGraph n).indicator M e + ε * uniform n e ∧
    (1 - ε) * (completeGraph n).indicator M e + ε * uniform n e ≤ 1 - ε / 2
  constructor
  · have hh := mul_le_mul_of_nonneg_left hu hε
    have hz := mul_nonneg ht hx0
    rw [mul_one_div] at hh
    linarith
  · have ha := mul_le_mul_of_nonneg_left hx1 ht
    have hb := mul_le_mul_of_nonneg_left hu2 hε
    linarith

theorem center_distance (hn : 4 ≤ n) (M : (completeGraph n).Matching)
    (ε : ℝ) (hε : 0 ≤ ε) (e : Pair n) :
    |center M ε e - (completeGraph n).indicator M e| ≤ ε := by
  have he : center M ε e - (completeGraph n).indicator M e =
      ε * (uniform n e - (completeGraph n).indicator M e) := by
    simp only [center, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, abs_mul, abs_of_nonneg hε]
  have hb : |uniform n e - (completeGraph n).indicator M e| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(uniform_box hn e).1, (uniform_box hn e).2,
      (completeGraph n).indicator_nonneg M e, (completeGraph n).indicator_le_one M e]
  simpa using mul_le_mul_of_nonneg_left hb hε

/-- A whole coordinate cube around the mixed indicator is feasible for the
relaxed system. This supplies the signed coordinate diameters required by
the ellipsoid theorem, with an explicitly bounded inverse radius. -/
theorem neighborhood_feasible (hn : 4 ≤ n) (heven : Even n)
    (w : Pair n → ℤ) (K : ℤ) (M : (completeGraph n).Matching)
    (hM : K ≤ matchingScore w M) (ε ρ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hρ : 0 ≤ ρ) (hρcoord : ρ ≤ ε / (2 * (n : ℝ)))
    (hρcut : (n : ℝ) ^ 2 * ρ ≤ ε)
    (hscore : (ε + ρ) * weightMass w ≤ 1 / 4)
    (x : Pair n → ℝ) (hx : ∀ e, |x e - center M ε e| ≤ ρ) :
    RelaxedFeasible w K ε x := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hc : center M ε ∈ (completeGraph n).constraintPolytope := by
    rw [← (completeGraph n).polytope_eq_constraints (by simpa using heven)]
    exact center_mem hn heven M ε hε.le hε1
  have hρn : ρ ≤ ε / (n : ℝ) := hρcoord.trans
    (div_le_div_of_nonneg_left hε.le hnpos (by nlinarith))
  have hρhalf : ρ ≤ ε / 2 := hρcoord.trans
    (div_le_div_of_nonneg_left hε.le (by norm_num) (by nlinarith))
  have hcard : (Fintype.card (Pair n) : ℝ) * ρ ≤ ε := by
    have hb : (Fintype.card (Pair n) : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (q_le_square (n := n))
    exact (mul_le_mul_of_nonneg_right hb hρ).trans hρcut
  have hcut (S : Finset (Fin n)) :
      |(completeGraph n).cutMass x S - (completeGraph n).cutMass (center M ε) S| ≤ ε := by
    have he : x = fun e => center M ε e + (x e - center M ε e) := by ext e; ring
    have hb := cut_bound hρ hx S
    rw [he, cut_add, add_sub_cancel_left]
    exact hb.trans hcard
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    have hb := center_bounds hn M ε hε.le hε1 e
    have hd := abs_le.mp (hx e)
    exact ⟨by linarith, by linarith⟩
  · intro v
    have hh := hcut {v}
    simpa only [LooplessGraph.cutMass_singleton, hc.2.1 v] using hh
  · intro S hS
    have hh := (abs_le.mp (hcut S)).1
    linarith [hc.2.2 S hS]
  · have ha := (abs_le.mp (score_distance w x (center M ε) ρ hx)).1
    have hb := (abs_le.mp (score_distance w (center M ε)
      ((completeGraph n).indicator M) ε (center_distance hn M ε hε.le))).1
    rw [score_indicator] at hb
    have hm : (K : ℝ) ≤ (matchingScore w M : ℝ) := by exact_mod_cast hM
    nlinarith

end
end UnifiedPSD.WeightedPerfectGeometry
