module

public import MatchingPolytope.PSDConsequences

/-! Real-power extension of the PSD matching theorem. Coordinates are
defined using the square image, so unordered edges require no new quotient. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem matchingPolytope_downward {x y : G.edgeSet → ℝ}
    (hx : x ∈ matchingPolytope G) (hy : ∀ e, 0 ≤ y e)
    (hle : ∀ e, y e ≤ x e) : y ∈ matchingPolytope G := by
  refine ⟨hy,?_,?_⟩
  · intro v
    exact (Finset.sum_le_sum fun e _ => hle e).trans (hx.2.1 v)
  · intro S hS
    exact (Finset.sum_le_sum fun e _ => hle e).trans (hx.2.2 S hS)

theorem matchingPolytope_coordinate_le_one {x : G.edgeSet → ℝ}
    (hx : x ∈ matchingPolytope G) (e : G.edgeSet) : x e ≤ 1 := by
  classical
  obtain ⟨i,j,hij⟩ := Multi.exists_pair (e : Sym2 V)
  have he := e.2
  rw [hij] at he
  have hadj := (SimpleGraph.mem_edgeSet G).1 he
  have hmem : e ∈ cutEdges G {i} := by
    rw [← gcut_eq_cutEdges G]
    rw [Multi.mem_gcut_singleton (valid_edgeSet G) (Finset.Subset.rfl)]
    exact ⟨Finset.mem_univ _,by simp [edgeEnds,hij]⟩
  exact (Finset.single_le_sum (fun f _ => hx.1 f) hmem).trans (hx.2.1 i)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem matchingVectors_binary {x : G.edgeSet → ℝ}
    (hx : x ∈ matchingVectors G) (e : G.edgeSet) : x e = 0 ∨ x e = 1 := by
  classical
  obtain ⟨M,_,rfl⟩ := hx
  by_cases h : (e : Sym2 V) ∈ M.edgeSet <;> simp [incidence,h]

/-- Real powers of absolute edge values, expressed as powers of squares. -/
def powerVectors (r : ℝ) : Set (G.edgeSet → ℝ) :=
  {x | ∃ y ∈ psdSquareVectors G, x = fun e => y e ^ (r/2)}

theorem square_rpow_eq_abs_rpow (t r : ℝ) :
    (t^2) ^ (r/2) = |t| ^ r := by
  have hsq : |t| ^ (2:ℝ) = t^2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [← hsq, ← Real.rpow_mul (abs_nonneg t)]
  congr 1
  ring

theorem binary_fixed_by_power (r : ℝ) (hr : 0 < r) (t : ℝ)
    (ht : t = 0 ∨ t = 1) : t ^ (r/2) = t := by
  rcases ht with rfl|rfl
  · exact Real.zero_rpow (by linarith)
  · exact Real.one_rpow _

omit [DecidableRel G.Adj] in
theorem matchingVectors_subset_powerVectors (r : ℝ) (hr : 0 < r) :
    matchingVectors G ⊆ powerVectors G r := by
  intro x hx
  refine ⟨x,matchingVectors_subset_psdSquares G hx,?_⟩
  funext e
  exact (binary_fixed_by_power r hr (x e) (matchingVectors_binary G hx e)).symm

theorem powerVectors_subset_matchingPolytope (hG : NoTriangle G)
    (r : ℝ) (hr : 2 ≤ r) : powerVectors G r ⊆ matchingPolytope G := by
  rintro x ⟨y,hy,rfl⟩
  have hm : y ∈ matchingPolytope G :=
    convex_psdSquares_subset G hG (subset_convexHull ℝ (psdSquareVectors G) hy)
  apply matchingPolytope_downward G hm
  · intro e
    exact Real.rpow_nonneg (hm.1 e) _
  · intro e
    have h := Real.rpow_le_rpow_of_exponent_ge' (hm.1 e)
      (matchingPolytope_coordinate_le_one G hm e) (show (0:ℝ) ≤ 1 by norm_num)
      (show 1 ≤ r/2 by linarith)
    simpa only [Real.rpow_one] using h

theorem power_convexHull_eq_matchingPolytope (hG : NoTriangle G)
    (r : ℝ) (hr : 2 ≤ r) :
    convexHull ℝ (powerVectors G r) = matchingPolytope G := by
  apply le_antisymm
  · exact convexHull_min (powerVectors_subset_matchingPolytope G hG r hr)
      (convex_matchingPolytope G)
  · rw [← edmonds_matching_polytope G]
    exact convexHull_mono (matchingVectors_subset_powerVectors G r (by linarith))

theorem power_convexHull_eq_iff (r : ℝ) (hr : 2 ≤ r) :
    convexHull ℝ (powerVectors G r) = matchingPolytope G ↔ NoTriangle G := by
  constructor
  · intro h a b c hab hbc hca
    obtain ⟨x,hx,hbin,hn⟩ := triangle_binary_witness G a b c hab hbc hca
    have hp : x ∈ powerVectors G r := by
      refine ⟨x,hx,?_⟩
      funext e
      exact (binary_fixed_by_power r (by linarith) (x e) (hbin e)).symm
    apply hn
    rw [← h]
    exact subset_convexHull ℝ (powerVectors G r) hp
  · intro hG
    exact power_convexHull_eq_matchingPolytope G hG r hr

/-- Exact scalar obstruction used by the two-leaf star. -/
theorem half_power_mass_gt_one (r : ℝ) (_hlo : 0 < r) (hhi : r < 2) :
    1 < 2 * (1/2:ℝ) ^ (r/2) := by
  have h := Real.rpow_lt_rpow_of_exponent_gt
    (show (0:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)
    (show r/2 < (1:ℝ) by linarith)
  rw [Real.rpow_one] at h
  linarith

end PSDEdmonds
