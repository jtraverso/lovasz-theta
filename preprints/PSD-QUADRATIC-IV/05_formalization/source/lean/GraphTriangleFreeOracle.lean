import MatchingPolytope.PSDPowers
import GraphRationality
import GraphReciprocal
import GraphRationalOptimizer

/-! Transport of the checked Paper II theorem to the correlation-matrix
domain of Paper IV, including an attained rational quadratic optimizer. -/

open scoped BigOperators
namespace UnifiedPSD.GraphTriangleFreeOracle
open GraphAllocation GraphReciprocal GraphRationality GraphPoweredRetention

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def squaredVector (R : Matrix V V ℝ) : G.edgeSet → ℝ :=
  fun e => (R (edgeLeft G e) (edgeRight G e)) ^ 2

def rawImage : Set (G.edgeSet → ℝ) :=
  {x | ∃ R, SupportedCorrelation G R ∧ x = squaredVector G R}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem noTriangle_of_cliqueFree (hG : G.CliqueFree 3) : PSDEdmonds.NoTriangle G := by
  intro i j k hij hjk hki
  exact (G.isIndepSet_neighborSet_of_triangleFree hG j hij.symm hjk hki.ne.symm) hki.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem correction_data (R : Matrix V V ℝ) (hR : SupportedCorrelation G R) :
    (R - 1).IsHermitian ∧ (1 + (R - 1)).PosSemidef ∧ PSDEdmonds.Supported G (R - 1) := by
  refine ⟨hR.1.isHermitian.sub Matrix.isHermitian_one, ?_, ?_⟩
  · convert hR.1 using 1; abel
  · intro i j hn
    by_cases hij : i = j
    · subst j; simp [hR.2.1]
    · simp [Matrix.sub_apply, hij, hR.2.2 i j hij hn]

omit [Fintype V] [DecidableRel G.Adj] in
theorem correlation_of_correction (A : Matrix V V ℝ)
    (hP : (1 + A).PosSemidef) (hs : PSDEdmonds.Supported G A) :
    SupportedCorrelation G (1 + A) := by
  refine ⟨hP, ?_, ?_⟩
  · intro i
    have hd : A i i = 0 := hs i i (fun h => h.ne rfl)
    simp [hd]
  · intro i j hij hn
    simp [Matrix.add_apply, hij, hs i j hn]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edgeSquare_eq (A : Matrix V V ℝ) (hA : A.IsHermitian) (e : G.edgeSet) :
    PSDEdmonds.edgeSquare G A hA e = A (edgeLeft G e) (edgeRight G e) ^ 2 := by
  unfold PSDEdmonds.edgeSquare
  rw [← edge_rep G e]
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem correction_edgeSquare (R : Matrix V V ℝ) (hR : SupportedCorrelation G R)
    (e : G.edgeSet) :
    PSDEdmonds.edgeSquare G (R - 1) (correction_data G R hR).1 e = squaredVector G R e := by
  rw [edgeSquare_eq]
  simp [squaredVector, Matrix.sub_apply, edge_endpoints_distinct G e]

omit [Fintype V] [DecidableRel G.Adj] in
theorem added_edgeSquare (A : Matrix V V ℝ) (hA : A.IsHermitian) (e : G.edgeSet) :
    squaredVector G (1 + A) e = PSDEdmonds.edgeSquare G A hA e := by
  rw [edgeSquare_eq]
  simp [squaredVector, Matrix.add_apply, edge_endpoints_distinct G e]

omit [Fintype V] [DecidableRel G.Adj] in
theorem rawImage_eq_paperII : rawImage G = PSDEdmonds.psdSquareVectors G := by
  ext x
  constructor
  · rintro ⟨R, hR, rfl⟩
    have hd := correction_data G R hR
    exact ⟨R - 1, hd.1, hd.2.1, hd.2.2, funext fun e => (correction_edgeSquare G R hR e).symm⟩
  · rintro ⟨A, hA, hP, hs, rfl⟩
    exact ⟨1 + A, correlation_of_correction G A hP hs,
      funext fun e => (added_edgeSquare G A hA e).symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem poweredImage_eq_paperII (r : ℝ) :
    poweredImage G r = PSDEdmonds.powerVectors G r := by
  ext x
  constructor
  · rintro ⟨R, hR, rfl⟩
    refine ⟨squaredVector G R, (rawImage_eq_paperII G) ▸ ⟨R, hR, rfl⟩, ?_⟩
    funext e
    exact (PSDEdmonds.square_rpow_eq_abs_rpow _ r).symm
  · rintro ⟨y, hy, rfl⟩
    rw [← rawImage_eq_paperII G] at hy
    obtain ⟨R, hR, rfl⟩ := hy
    refine ⟨R, hR, ?_⟩
    funext e
    exact (PSDEdmonds.square_rpow_eq_abs_rpow _ r).symm

/-- The exact powered convex-hull identity needed for arbitrary triangle-free
local inputs, including the convexified square domain. -/
theorem powered_convexHull_eq_matchingPolytope (hG : G.CliqueFree 3)
    (r : ℝ) (hr : 2 ≤ r) :
    convexHull ℝ (poweredImage G r) = MatchingPolytope.matchingPolytope G := by
  rw [poweredImage_eq_paperII]
  exact PSDEdmonds.power_convexHull_eq_matchingPolytope G (noTriangle_of_cliqueFree G hG) r hr

/-- Exact signed rational optimization on every actual triangle-free PSD domain.
The optimizer has binary edge squares, supplied by a true matching. -/
theorem rational_maximum (hG : G.CliqueFree 3) (w : G.edgeSet → ℚ) :
    ∃ R : Matrix V V ℝ, SupportedCorrelation G R ∧
      ∃ z : G.edgeSet → ℚ, ∃ q : ℚ,
        (∀ e, squaredVector G R e = (z e : ℝ)) ∧
        (∀ e, z e = 0 ∨ z e = 1) ∧
        objective G (fun e => (w e : ℝ)) R = (q : ℝ) ∧
        phi G (fun e => (w e : ℝ)) = (q : ℝ) := by
  obtain ⟨x, hx, hp, _, hm⟩ := PSDEdmonds.exists_common_weighted_optimizer G
    (noTriangle_of_cliqueFree G hG) (fun e => (w e : ℝ))
  rw [← rawImage_eq_paperII G] at hp
  obtain ⟨R, hR, rfl⟩ := hp
  let z : G.edgeSet → ℚ := fun e => if squaredVector G R e = 1 then 1 else 0
  have hz (e : G.edgeSet) : squaredVector G R e = (z e : ℝ) := by
    rcases PSDEdmonds.matchingVectors_binary G hx e with he | he <;> simp [z, he]
  let q : ℚ := ∑ e, w e * z e
  have hval : objective G (fun e => (w e : ℝ)) R = (q : ℝ) := by
    dsimp [objective, q]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    rw [← hz e]
    rfl
  refine ⟨R, hR, z, q, hz, ?_, hval, ?_⟩
  · intro e
    dsimp [z]
    split <;> simp
  · calc
      phi G (fun e => (w e : ℝ)) = objective G (fun e => (w e : ℝ)) R := by
        apply phi_eq_of_maximizer G _ R hR
        intro T hT
        have ht : squaredVector G T ∈ PSDEdmonds.psdSquareVectors G :=
          (rawImage_eq_paperII G) ▸ ⟨T, hT, rfl⟩
        exact hm _ ht
      _ = (q : ℝ) := hval

theorem universallyRational (hG : G.CliqueFree 3) : GraphRationality.UniversallyRational G := by
  intro w
  obtain ⟨_, _, _, q, _, _, _, hq⟩ := rational_maximum G hG w
  exact ⟨q, hq⟩

theorem rationalOptimizers (hG : G.CliqueFree 3) :
    GraphRationalOptimizer.RationalOptimizers G := by
  intro w
  obtain ⟨R, hR, z, q, hz, _, hv, hp⟩ := rational_maximum G hG w
  refine ⟨R, hR, GraphRationalOptimizer.rationalSquares_of_edges R hR ?_, hv.trans hp.symm⟩
  intro e
  exact ⟨z e, hz e⟩

end
end UnifiedPSD.GraphTriangleFreeOracle
