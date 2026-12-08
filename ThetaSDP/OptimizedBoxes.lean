module

public import ThetaSDP.ElementaryBounds

/-! Optimize the trace-one perturbation box over its diagonal center.
The weighted envelope has an exact linear trace budget; its row-sum
Laplacian provides a universal feasible witness. -/

@[expose] public section
noncomputable section

open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted row-sum Laplacians are PSD. No graph or connectivity is needed. -/
theorem weighted_laplacian_psd (W : Matrix V V ℝ)
    (hW : W.IsHermitian) (hn : ∀ i j, 0 ≤ W i j) :
    (Matrix.diagonal (fun i => ∑ j,W i j)-W).PosSemidef := by
  classical
  have hH : (Matrix.diagonal (fun i => ∑ j,W i j)-W).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    have hs : W j i = W i j := by simpa using hW.apply i j
    by_cases he : i=j
    · subst j
      rfl
    · simp [Matrix.diagonal_apply,he,Ne.symm he,hs]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH,?_⟩
  intro v
  rw [star_trivial,← pairing_vecMulVec,pairing_sub_left,pairing_diagonal_left]
  have ht (i j : V) : W i j*(v i*v j) ≤
      W i j*v i^2/2 + W i j*v j^2/2 := by
    nlinarith only [mul_nonneg (hn i j) (sq_nonneg (v i-v j))]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => ht i j))
  have hs : (∑ i : V, ∑ j : V, W i j*v j^2) =
      ∑ i : V, ∑ j : V, W i j*v i^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show W j i = W i j by simpa using hW.apply i j]
  simp_rw [Finset.sum_add_distrib,← Finset.sum_div] at hsum
  rw [hs] at hsum
  have he : (∑ i : V, (∑ j : V,W i j) * Matrix.vecMulVec v v i i) =
      ∑ i : V, ∑ j : V, W i j*v i^2 := by
    simp [Matrix.vecMulVec,pow_two,Finset.sum_mul]
  rw [he]
  change 0 ≤ (∑ i : V, ∑ j : V,W i j*v i^2) -
    ∑ i : V, ∑ j : V,W i j*(v i*v j)
  linarith only [hsum]

/-- Sum of entries of a diagonal matrix. -/
theorem objective_diagonal (d : V → ℝ) :
    objective (Matrix.diagonal d) = ∑ i,d i := by
  simp [objective,Matrix.diagonal_apply]

/-- An arbitrary trace budget for a diagonal center. The weighted envelope
is feasible iff its sum of entries fits the budget. -/
theorem weighted_diagonal_box_budget_iff [Nonempty V]
    (W : Matrix V V ℝ) (hW : W.IsHermitian) (hn : ∀ i j, 0 ≤ W i j) (B : ℝ) :
    (∃ d : V → ℝ, (∑ i,d i) = B ∧
      ∀ Z : Matrix V V ℝ, Z.IsHermitian → (∀ i j, |Z i j| ≤ W i j) →
        (Matrix.diagonal d+Z).PosSemidef) ↔ objective W ≤ B := by
  classical
  constructor
  · rintro ⟨d,hd,hbox⟩
    have hp := (robust_diagonal_center_psd_iff d W hW hn).mp hbox
    have h := objective_nonneg hp
    rw [show Matrix.diagonal d-W = Matrix.diagonal d+(-1 : ℝ) • W by
      rw [neg_smul,one_smul,sub_eq_add_neg],
      objective_add,objective_smul,objective_diagonal,hd] at h
    linarith
  · intro h
    let n : ℝ := Fintype.card V
    have hn' : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
    let r := (B-objective W)/n
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h) hn'.le
    let d : V → ℝ := fun i => (∑ j,W i j)+r
    have hnr : n*r = B-objective W := by
      dsimp [r]
      field_simp
    have hd : (∑ i,d i) = B := by
      change (∑ i : V, ((∑ j : V, W i j) + r)) = B
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change objective W+n*r = B
      linarith only [hnr]
    refine ⟨d,hd,(robust_diagonal_center_psd_iff d W hW hn).mpr ?_⟩
    have hp := (weighted_laplacian_psd W hW hn).add
      (Matrix.PosSemidef.diagonal (show 0 ≤ (fun _ : V => r) from fun _ => hr))
    have he : (Matrix.diagonal (fun i : V => ∑ j,W i j)-W)+
      Matrix.diagonal (fun _ : V => r) = Matrix.diagonal d-W := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [Matrix.diagonal_apply,d]
        <;> ring
      · simp [Matrix.diagonal_apply,d,hij]
    rwa [he] at hp

/-- At full budget the diagonal is uniquely determined by the row sums. -/
theorem diagonal_center_eq_rows_of_full_budget
    (W : Matrix V V ℝ) (d : V → ℝ)
    (hp : (Matrix.diagonal d-W).PosSemidef)
    (hbudget : ∑ i,d i = objective W) :
    ∀ i, d i = ∑ j,W i j := by
  classical
  let S := Matrix.diagonal d-W
  have hobj : objective S = 0 := by
    change objective (Matrix.diagonal d-W) = 0
    rw [show Matrix.diagonal d-W = Matrix.diagonal d+(-1 : ℝ) • W by
      rw [neg_smul,one_smul,sub_eq_add_neg],objective_add,objective_smul,
      objective_diagonal,hbudget]
    ring
  let v : V → ℝ := fun _ => 1
  have hz : star v ⬝ᵥ (S *ᵥ v) = 0 := by
    simpa [v,objective,Matrix.mulVec,dotProduct] using hobj
  have hker := hp.dotProduct_mulVec_zero_iff.mp hz
  intro i
  have h := congrFun hker i
  change (S *ᵥ v) i = 0 at h
  have hx : (S *ᵥ v) i = d i-∑ j,W i j := by
    simp [S,v,Matrix.sub_mulVec,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
  rw [hx] at h
  linarith

variable [Nonempty V]

/-- Exact graph box budget when the diagonal is allowed to adapt to the
degree sequence. Off-edge entries remain zero. -/
theorem graph_adaptive_box_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (∃ d : V → ℝ, (∑ i,d i) = 1 ∧
      ∀ u : V → V → ℝ, (∀ i j, |u i j| ≤ δ) →
        (Matrix.diagonal d+edgePart G u).PosSemidef) ↔
    2*(G.edgeFinset.card : ℝ)*δ ≤ 1 := by
  classical
  let W := adjacencyEnvelope G δ
  have hW : W.IsHermitian := by
    have he : W = edgePart G (fun _ _ => δ) := by
      ext i j
      by_cases hij : G.Adj i j <;> simp [W,adjacencyEnvelope,edgePart,hij] <;> ring
    rw [he]
    exact edgePart_hermitian G _
  have hn (i j : V) : 0 ≤ W i j := by
    by_cases he : G.Adj i j <;> simp [W,adjacencyEnvelope,he,hδ]
  have hsum : objective W = 2*(G.edgeFinset.card : ℝ)*δ := by
    change objective (adjacencyEnvelope G δ) = _
    rw [adjacencyEnvelope_eq_smul,objective_smul,graphAdjacency_sum]
    ring
  constructor
  · rintro ⟨d,hd,hbox⟩
    have h := hbox (fun _ _ => -δ) (by intro i j; rw [abs_neg,abs_of_nonneg hδ])
    have he : edgePart G (fun _ _ => -δ) = -W := by
      ext i j
      by_cases hij : G.Adj i j <;> simp [W,adjacencyEnvelope,edgePart,hij] <;> ring
    rw [he] at h
    have hp : (Matrix.diagonal d-W).PosSemidef := by simpa [sub_eq_add_neg] using h
    have hb := (weighted_diagonal_box_budget_iff W hW hn 1).mp
      ⟨d,hd,(robust_diagonal_center_psd_iff d W hW hn).mpr hp⟩
    rwa [hsum] at hb
  · intro h
    have hb : objective W ≤ 1 := hsum.trans_le h
    obtain ⟨d,hd,hbox⟩ := (weighted_diagonal_box_budget_iff W hW hn 1).mpr hb
    refine ⟨d,hd,fun u hu => hbox _ (edgePart_hermitian G u) ?_⟩
    intro i j
    by_cases he : G.Adj i j
    · have ha := hu i j
      have hb' := hu j i
      simp only [W,adjacencyEnvelope,edgePart,he,if_true,abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hab := abs_add_le (u i j) (u j i)
      linarith
    · simp [W,adjacencyEnvelope,edgePart,he]

/-- Largest admissible radius for any fixed diagonal of trace one. -/
theorem graph_adaptive_sharp_radius (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 0 < G.edgeFinset.card) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∃ d : V → ℝ, (∑ i,d i) = 1 ∧
      ∀ u : V → V → ℝ, (∀ i j, |u i j| ≤ δ) →
        (Matrix.diagonal d+edgePart G u).PosSemidef) ↔
    δ ≤ 1/(2*(G.edgeFinset.card : ℝ)) := by
  rw [graph_adaptive_box_iff G δ hδ]
  have hm' : 0 < (G.edgeFinset.card : ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity : 0 < 2*(G.edgeFinset.card : ℝ)),mul_comm δ]

/-- The optimized radius dominates the scalar-center radius. -/
theorem scalar_radius_le_adaptive_radius (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 0 < G.edgeFinset.card) :
    1/((Fintype.card V : ℝ)*graphSpectralRadius G) ≤
      1/(2*(G.edgeFinset.card : ℝ)) := by
  have hm' : 0 < (G.edgeFinset.card : ℝ) := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (by positivity) (twice_edges_le_card_spectralRadius G)

end ThetaSDP
