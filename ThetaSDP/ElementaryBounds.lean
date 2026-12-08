module

public import ThetaSDP.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Entrywise bounds for supported dual corrections, comparison with the
spectral perturbation estimate, and a local version of the box argument. -/

@[expose] public section
noncomputable section

open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Entry bound valid without trace normalization. -/
theorem psd_abs_entry_le_diag_mean {X : Matrix V V ℝ} (hX : X.PosSemidef)
    (i j : V) : |X i j| ≤ (X i i + X j j)/2 := by
  classical
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have he (a b : V) : X a b = ∑ k, M k a * M k b := by
    rw [hM]
    simp [Matrix.mul_apply]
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
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The elementary bound for a general symmetric matrix objective. -/
theorem edge_dual_abs_entry_le (G : SimpleGraph V) (C Y : Matrix V V ℝ)
    (t : ℝ) (hY : ∀ i j, ¬ G.Adj i j → Y i j = 0)
    (hPSD : (t • (1 : Matrix V V ℝ) - C + Y).PosSemidef)
    (i j : V) (he : G.Adj i j) :
    |Y i j| ≤ |C i j| + t - (C i i+C j j)/2 := by
  classical
  let S : Matrix V V ℝ := t • 1-C+Y
  have hd (a : V) : S a a = t-C a a := by
    simp [S,Matrix.one_apply,hY a a G.irrefl]
  have hS : S i j = Y i j-C i j := by
    simp [S,Matrix.one_apply,he.ne]
    <;> ring
  have h := psd_abs_entry_le_diag_mean (show S.PosSemidef from hPSD) i j
  rw [hd,hd,hS] at h
  have ht := abs_add_le (Y i j-C i j) (C i j)
  rw [sub_add_cancel] at ht
  linarith only [h,ht]

/-- A global lower bound on the trace-one PSD slice gives a scalar PSD
majorant for the correction itself. -/
theorem edgeCorrection_psd_of_global_lower (G : SimpleGraph V)
    (C Y : Matrix V V ℝ) (t L : ℝ) (hC : C.IsHermitian)
    (hPSD : (t • (1 : Matrix V V ℝ)-C+Y).PosSemidef)
    (hL : ∀ X : Matrix V V ℝ, X.PosSemidef → X.trace = 1 → L ≤ pairing C X) :
    ((t-L) • (1 : Matrix V V ℝ)+Y).PosSemidef := by
  classical
  have hH : (C-L • (1 : Matrix V V ℝ)).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    change C j i-L*(1 : Matrix V V ℝ) j i = C i j-L*(1 : Matrix V V ℝ) i j
    rw [show C j i = C i j by simpa using hC.apply i j]
    by_cases he : i=j
    · subst j
      rfl
    · simp [Matrix.one_apply,he,Ne.symm he]
  have hC' : (C-L • (1 : Matrix V V ℝ)).PosSemidef := by
    apply psd_of_nonneg_on_trace_one hH
    intro X hX htr
    rw [pairing_sub_left,pairing_smul_left,pairing_one_left,htr,mul_one]
    exact sub_nonneg.mpr (hL X hX htr)
  have h := hPSD.add hC'
  have he : (t • (1 : Matrix V V ℝ)-C+Y)+(C-L • 1) = (t-L) • 1+Y := by
    rw [sub_smul]
    abel
  rwa [he] at h

/-- All supported corrections with a global lower objective bound satisfy
the same uniform entry bound, for arbitrary symmetric objectives. -/
theorem edgeCorrection_abs_le_of_global_lower (G : SimpleGraph V)
    (C Y : Matrix V V ℝ) (t L : ℝ) (hC : C.IsHermitian)
    (hY : ∀ i j, ¬ G.Adj i j → Y i j = 0)
    (hPSD : (t • (1 : Matrix V V ℝ)-C+Y).PosSemidef)
    (hL : ∀ X : Matrix V V ℝ, X.PosSemidef → X.trace = 1 → L ≤ pairing C X)
    (i j : V) (he : G.Adj i j) : |Y i j| ≤ t-L := by
  have h := edgeCorrection_psd_of_global_lower G C Y t L hC hPSD hL
  let S : Matrix V V ℝ := (t-L) • 1+Y
  have hd (a : V) : S a a = t-L := by
    simp [S,Matrix.one_apply,hY a a G.irrefl]
  have ho : S i j = Y i j := by simp [S,Matrix.one_apply,he.ne]
  have hh := psd_abs_entry_le_diag_mean (show S.PosSemidef from h) i j
  rw [hd,hd,ho] at hh
  linarith only [hh]

/-- Summing a constant bound on all oriented edges. -/
theorem supported_l1_le_edge_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Matrix V V ℝ) (a : ℝ) (hY : ∀ i j, ¬ G.Adj i j → Y i j = 0)
    (hbound : ∀ i j, G.Adj i j → |Y i j| ≤ a) :
    (∑ i, ∑ j, |Y i j|) ≤ 2*(G.edgeFinset.card : ℝ)*a := by
  classical
  have hr (i : V) : (∑ j, |Y i j|) ≤ (G.degree i : ℝ)*a := by
    calc
      (∑ j, |Y i j|) = ∑ j ∈ G.neighborFinset i, |Y i j| := by
        rw [G.neighborFinset_eq_filter,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : G.Adj i j <;> simp [he,hY]
      _ ≤ ∑ _j ∈ G.neighborFinset i, a := by
        apply Finset.sum_le_sum
        intro j hj
        exact hbound i j (by simpa using hj)
      _ = _ := by simp [G.card_neighborFinset_eq_degree]
  calc
    (∑ i, ∑ j, |Y i j|) ≤ ∑ i, (G.degree i : ℝ)*a :=
      Finset.sum_le_sum (fun i _ => hr i)
    _ = 2*(G.edgeFinset.card : ℝ)*a := by
      rw [← Finset.sum_mul,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges]
      push_cast
      ring

theorem edge_dual_l1_bound_global_elementary (G : SimpleGraph V) [DecidableRel G.Adj]
    (C Y : Matrix V V ℝ) (t L : ℝ) (hC : C.IsHermitian)
    (hY : ∀ i j, ¬ G.Adj i j → Y i j = 0)
    (hPSD : (t • (1 : Matrix V V ℝ)-C+Y).PosSemidef)
    (hL : ∀ X : Matrix V V ℝ, X.PosSemidef → X.trace = 1 → L ≤ pairing C X) :
    (∑ i, ∑ j, |Y i j|) ≤ 2*(G.edgeFinset.card : ℝ)*(t-L) :=
  supported_l1_le_edge_count G Y (t-L) hY
    (edgeCorrection_abs_le_of_global_lower G C Y t L hC hY hPSD hL)

/-- The elementary theta bound applies to every feasible supported correction. -/
theorem theta_dual_l1_edge_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Matrix V V ℝ)
    (hY : ∀ i j, ¬ G.Adj i j → Y i j = 0)
    (hPSD : (theta G • (1 : Matrix V V ℝ)-allOnes+Y).PosSemidef) :
    (∑ i, ∑ j, |Y i j|) ≤ 2*(G.edgeFinset.card : ℝ)*theta G := by
  have hL (X : Matrix V V ℝ) (hX : X.PosSemidef) (_ : X.trace = 1) :
      0 ≤ pairing allOnes X := by
    rw [pairing_allOnes_left]
    exact objective_nonneg hX
  simpa using edge_dual_l1_bound_global_elementary G allOnes Y (theta G) 0
    posSemidef_allOnes.isHermitian hY hPSD hL

theorem exists_theta_dual_edge_count_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ Y : Matrix V V ℝ, (∀ i j, ¬ G.Adj i j → Y i j = 0) ∧
      (theta G • (1 : Matrix V V ℝ)-allOnes+Y).PosSemidef ∧
      (∑ i, ∑ j, |Y i j|) ≤ 2*(G.edgeFinset.card : ℝ)*theta G := by
  obtain ⟨Y,hY,hPSD⟩ := exists_dual_certificate G
  exact ⟨Y,hY,hPSD,theta_dual_l1_edge_count G Y hY hPSD⟩

theorem graphAdjacency_eq_mathlib (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphAdjacency G = G.adjMatrix ℝ := by
  classical
  ext i j
  by_cases he : G.Adj i j <;> simp [graphAdjacency,adjacencyEnvelope,SimpleGraph.adjMatrix_apply,he]

theorem graphAdjacency_row_sum (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (∑ j, graphAdjacency G i j) = (G.degree i : ℝ) := by
  rw [graphAdjacency_eq_mathlib]
  have h := G.adjMatrix_mulVec_apply i (fun _ : V => (1:ℝ))
  simpa [Matrix.mulVec,dotProduct,G.card_neighborFinset_eq_degree] using h

theorem graphAdjacency_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    objective (graphAdjacency G) = 2*(G.edgeFinset.card : ℝ) := by
  unfold objective
  simp_rw [graphAdjacency_row_sum]
  rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges]
  push_cast
  <;> ring

theorem spectralRadiusReal_nonneg (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    0 ≤ spectralRadiusReal A hA := by
  obtain ⟨i,hi⟩ := exists_abs_eigenvalue_eq_radius A hA
  rw [← hi]
  exact abs_nonneg _

/-- The spectral radius dominates the mean degree, including edgeless graphs. -/
theorem twice_edges_le_card_spectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    2*(G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ)*graphSpectralRadius G := by
  let A := graphAdjacency G
  let ρ := graphSpectralRadius G
  have hp : (ρ • (1 : Matrix V V ℝ)-A).PosSemidef := by
    have h := (nonneg_envelope_psd_iff_radius A (graphAdjacency_hermitian G)
      (graphAdjacency_nonneg G) ρ 1 zero_le_one).mpr (by simp [ρ,graphSpectralRadius])
    simpa using h
  have hh := objective_nonneg hp
  rw [show ρ • (1 : Matrix V V ℝ)-A = ρ • 1 + (-1 : ℝ) • A by
    rw [neg_smul,one_smul,sub_eq_add_neg]] at hh
  rw [objective_add,objective_smul,objective_smul] at hh
  have hone : objective (1 : Matrix V V ℝ) = (Fintype.card V : ℝ) := by
    simp [objective,Matrix.one_apply]
  rw [hone,show objective A = 2*(G.edgeFinset.card : ℝ) from graphAdjacency_sum G] at hh
  linarith only [hh]

/-- Equality in the mean-degree spectral bound forces constant degree. -/
theorem regular_of_twice_edges_eq_card_spectralRadius (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (heq : 2*(G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ)*graphSpectralRadius G) :
    ∃ d : ℕ, G.IsRegularOfDegree d := by
  let A := graphAdjacency G
  let ρ := graphSpectralRadius G
  let S : Matrix V V ℝ := ρ • 1-A
  have hp : S.PosSemidef := by
    have h := (nonneg_envelope_psd_iff_radius A (graphAdjacency_hermitian G)
      (graphAdjacency_nonneg G) ρ 1 zero_le_one).mpr (by simp [ρ,graphSpectralRadius])
    simpa [S] using h
  have hobj : objective S = 0 := by
    change objective (ρ • (1 : Matrix V V ℝ)-A) = 0
    rw [show ρ • (1 : Matrix V V ℝ)-A = ρ • 1+(-1:ℝ) • A by
      rw [neg_smul,one_smul,sub_eq_add_neg]]
    rw [objective_add,objective_smul,objective_smul]
    have hone : objective (1 : Matrix V V ℝ) = (Fintype.card V : ℝ) := by
      simp [objective,Matrix.one_apply]
    rw [hone,show objective A = 2*(G.edgeFinset.card : ℝ) from graphAdjacency_sum G]
    change 2*(G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ)*ρ at heq
    linarith only [heq]
  let v : V → ℝ := fun _ => 1
  have hz : star v ⬝ᵥ (S *ᵥ v) = 0 := by
    simpa [v,objective,Matrix.mulVec,dotProduct] using hobj
  have hker := hp.dotProduct_mulVec_zero_iff.mp hz
  have hdeg (i : V) : (G.degree i : ℝ) = ρ := by
    have h := congrFun hker i
    change (S *ᵥ v) i = 0 at h
    have hx : (S *ᵥ v) i = ρ - (G.degree i : ℝ) := by
      have ha : (A *ᵥ v) i = (G.degree i : ℝ) := by
        simpa [v,Matrix.mulVec,dotProduct,A] using graphAdjacency_row_sum G i
      simp [S,Matrix.sub_mulVec,Matrix.smul_mulVec,v,ha]
    rw [hx] at h
    linarith
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  refine ⟨G.degree i,fun j => ?_⟩
  exact_mod_cast (hdeg j).trans (hdeg i).symm

/-- Comparison of the two certified global objective-bound estimates. -/
theorem global_elementary_le_spectral (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : ℝ) (ha : 0 ≤ a) :
    2*(G.edgeFinset.card : ℝ)*a ≤
      (Fintype.card V : ℝ)*graphSpectralRadius G*a :=
  mul_le_mul_of_nonneg_right (twice_edges_le_card_spectralRadius G) ha

/-- The box proof needs only an objective lower bound on the explicit
perturbation family, rather than on every trace-one PSD matrix. -/
theorem edge_dual_l1_bound_local (G : SimpleGraph V) (C Y : Matrix V V ℝ)
    (t L δ : ℝ) (hδ : 0 < δ) (hC : C.IsHermitian)
    (hY : ∀ i j, ¬ G.Adj i j → Y i j = 0)
    (hPSD : (t • (1 : Matrix V V ℝ) - C + Y).PosSemidef)
    (hbox : ((1/(Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) -
      adjacencyEnvelope G δ).PosSemidef)
    (hL : ∀ u : V → V → ℝ, (∀ i j, |u i j| ≤ δ) →
      L ≤ pairing C ((1/(Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) + edgePart G u)) :
    (∑ i, ∑ j, |Y i j|) ≤ (t-L)/δ := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hYH := edgeCorrection_hermitian C Y t hC hPSD
  let u : V → V → ℝ := fun i j => if 0 ≤ Y i j then -δ else δ
  have hu (i j : V) : |u i j| ≤ δ := by
    by_cases he : 0 ≤ Y i j <;> simp [u,he,abs_of_pos hδ]
  have hsym (i j : V) : u j i = u i j := by
    have he : Y j i = Y i j := by simpa using hYH.apply i j
    simp [u,he]
  let Z := edgePart G u
  let X : Matrix V V ℝ := (1/n) • 1 + Z
  have hX : X.PosSemidef :=
    (edge_box_psd_iff G (1/n) δ hδ.le).mpr hbox u hu
  have htr : X.trace = 1 := by
    have hz : Z.trace = 0 := by simp [Z,edgePart,Matrix.trace]
    rw [show X = (1/n) • (1 : Matrix V V ℝ) + Z from rfl,
      Matrix.trace_add,Matrix.trace_smul,hz,add_zero]
    simp [Matrix.trace,n,hn.ne',div_mul_cancel₀]
  have hterm (i j : V) : Y i j * X i j = -δ * |Y i j| := by
    by_cases he : G.Adj i j
    · have hx : X i j = u i j := by
        simp [X,Z,edgePart,he,Matrix.one_apply,he.ne,hsym]
        <;> ring
      rw [hx]
      by_cases h : 0 ≤ Y i j
      · simp [u,h,abs_of_nonneg h] <;> ring
      · simp [u,h,abs_of_neg (lt_of_not_ge h)] <;> ring
    · simp [hY i j he]
  have hpair : pairing Y X = -δ * ∑ i, ∑ j, |Y i j| := by
    unfold pairing
    simp_rw [hterm,← Finset.mul_sum]
  have hnonneg : 0 ≤ pairing (t • (1 : Matrix V V ℝ) - C + Y) X :=
    objective_nonneg (hPSD.hadamard hX)
  rw [pairing_add_left,pairing_sub_left,pairing_smul_left,pairing_one_left,
    htr,mul_one,hpair] at hnonneg
  apply (le_div_iff₀ hδ).mpr
  linarith only [hnonneg,hL u hu]


end ThetaSDP
