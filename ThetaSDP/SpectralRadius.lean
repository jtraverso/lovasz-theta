module

public import ThetaSDP.MatrixSlater
public import ThetaSDP.QuantitativeEdge

/-! Spectral form of the exact graph perturbation radius. The largest
absolute eigenvalue of a nonnegative symmetric envelope is its largest
eigenvalue; the robust PSD criterion proves the needed negative-side bound. -/

@[expose] public section

noncomputable section
open Matrix Finset Set
open scoped BigOperators Pointwise

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Scalar spectral shifts, including zero scale. -/
theorem scalar_sub_smul_psd_iff (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (c d : ℝ) :
    (c • (1 : Matrix V V ℝ) - d • A).PosSemidef ↔
      ∀ i : V, d * hA.eigenvalues i ≤ c := by
  classical
  have hH : (c • (1 : Matrix V V ℝ) - d • A).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    change c * (1 : Matrix V V ℝ) j i - d * A j i =
      c * (1 : Matrix V V ℝ) i j - d * A i j
    have h : A j i = A i j := by simpa using hA.apply i j
    rw [h]
    by_cases he : i=j
    · subst j
      rfl
    · simp [Matrix.one_apply,he,Ne.symm he]
  have hn : (spectrum ℝ A).Nonempty := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.range_nonempty _
  have hs : spectrum ℝ (c • (1 : Matrix V V ℝ) - d • A) =
      ({c} : Set ℝ) - d • Set.range hA.eigenvalues := by
    rw [← Algebra.algebraMap_eq_smul_one,← spectrum.singleton_sub_eq,
      spectrum.smul_eq_smul d A hn,hA.spectrum_real_eq_range_eigenvalues]
  rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
  constructor
  · rintro ⟨_,h⟩ i
    have hm : c-d*hA.eigenvalues i ∈ spectrum ℝ (c • (1 : Matrix V V ℝ)-d • A) := by
      rw [hs]
      exact Set.mem_sub.mpr ⟨c,rfl,d*hA.eigenvalues i,
        Set.mem_smul_set.mpr ⟨hA.eigenvalues i,⟨i,rfl⟩,rfl⟩,rfl⟩
    exact sub_nonneg.mp (h hm)
  · intro h
    refine ⟨hH,?_⟩
    intro t ht
    rw [hs] at ht
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_sub.mp ht
    obtain ⟨v,⟨i,rfl⟩,rfl⟩ := Set.mem_smul_set.mp hb
    have ha' : a = c := ha
    subst a
    exact sub_nonneg.mpr (h i)

/-- Largest absolute real eigenvalue, the usual real spectral radius of a
symmetric matrix. Nonempty vertex types ensure the maximum is defined. -/
def spectralRadiusReal (A : Matrix V V ℝ) (hA : A.IsHermitian) : ℝ :=
  (Finset.univ.image fun i : V => |hA.eigenvalues i|).max'
    (by obtain ⟨i⟩ := (inferInstance : Nonempty V)
        exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

theorem abs_eigenvalue_le_radius (A : Matrix V V ℝ) (hA : A.IsHermitian) (i : V) :
    |hA.eigenvalues i| ≤ spectralRadiusReal A hA := by
  unfold spectralRadiusReal
  apply Finset.le_max' (Finset.univ.image (fun j : V => |hA.eigenvalues j|))
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

theorem exists_abs_eigenvalue_eq_radius (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    ∃ i : V, |hA.eigenvalues i| = spectralRadiusReal A hA := by
  have hm : spectralRadiusReal A hA ∈ Finset.univ.image (fun i : V => |hA.eigenvalues i|) := by
    unfold spectralRadiusReal
    exact Finset.max'_mem _ _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact ⟨i,hi⟩

/-- A symmetric, entrywise nonnegative matrix has a positive radius unless
it is zero. This uses the exact spectral theorem, not numerical eigenvalues. -/
theorem spectralRadiusReal_pos_of_ne_zero (A : Matrix V V ℝ)
    (hA : A.IsHermitian) (hne : A ≠ 0) : 0 < spectralRadiusReal A hA := by
  by_contra! h
  have hz : hA.eigenvalues = 0 := by
    funext i
    have hi := (abs_eigenvalue_le_radius A hA i).trans h
    have he : |hA.eigenvalues i| = 0 := le_antisymm hi (abs_nonneg _)
    exact abs_eq_zero.mp he
  exact hne (hA.eigenvalues_eq_zero_iff.mp hz)

/-- For a nonnegative symmetric matrix, the robust interval test
is equivalent to a scalar inequality involving the largest absolute
eigenvalue. The negative eigenvalues are controlled by testing +d A
in the interval around c I. -/
theorem nonneg_envelope_psd_iff_radius (A : Matrix V V ℝ)
    (hA : A.IsHermitian) (hn : ∀ i j, 0 ≤ A i j)
    (c d : ℝ) (hd : 0 ≤ d) :
    (c • (1 : Matrix V V ℝ) - d • A).PosSemidef ↔
      d * spectralRadiusReal A hA ≤ c := by
  classical
  constructor
  · intro h
    have hpos := (scalar_sub_smul_psd_iff A hA c d).mp h
    have hW : (d • A).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      change d * A j i = d * A i j
      rw [show A j i = A i j by simpa using hA.apply i j]
    have hWn (i j : V) : 0 ≤ (d • A) i j := mul_nonneg hd (hn i j)
    have hab (i j : V) : |(d • A) i j| ≤ (d • A) i j := by
      rw [abs_of_nonneg (hWn i j)]
    have hplus := (robust_diagonal_psd_iff c (d • A) hW hWn).mpr h (d • A) hW hab
    have hminus : (c • (1 : Matrix V V ℝ) - (-d) • A).PosSemidef := by
      simpa [neg_smul,sub_neg_eq_add] using hplus
    have hneg := (scalar_sub_smul_psd_iff A hA c (-d)).mp hminus
    obtain ⟨i,hi⟩ := exists_abs_eigenvalue_eq_radius A hA
    rw [← hi]
    by_cases he : 0 ≤ hA.eigenvalues i
    · simpa [abs_of_nonneg he] using hpos i
    · rw [abs_of_neg (lt_of_not_ge he)]
      linarith only [hneg i]
  · intro h
    apply (scalar_sub_smul_psd_iff A hA c d).mpr
    intro i
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_eigenvalue_le_radius A hA i)) hd).trans h

def graphAdjacency (G : SimpleGraph V) : Matrix V V ℝ :=
  adjacencyEnvelope G 1

theorem graphAdjacency_hermitian (G : SimpleGraph V) : (graphAdjacency G).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial]
  by_cases he : G.Adj i j
  · simp [graphAdjacency,adjacencyEnvelope,he,he.symm]
  · have hn : ¬G.Adj j i := fun h => he h.symm
    simp [graphAdjacency,adjacencyEnvelope,he,hn]

theorem graphAdjacency_nonneg (G : SimpleGraph V) (i j : V) :
    0 ≤ graphAdjacency G i j := by
  classical
  by_cases he : G.Adj i j <;> simp [graphAdjacency,adjacencyEnvelope,he]

theorem adjacencyEnvelope_eq_smul (G : SimpleGraph V) (δ : ℝ) :
    adjacencyEnvelope G δ = δ • graphAdjacency G := by
  classical
  ext i j
  by_cases he : G.Adj i j <;> simp [adjacencyEnvelope,graphAdjacency,he]

def graphSpectralRadius (G : SimpleGraph V) : ℝ :=
  spectralRadiusReal (graphAdjacency G) (graphAdjacency_hermitian G)

theorem graphSpectralRadius_pos_of_edge (G : SimpleGraph V) (i j : V) (h : G.Adj i j) :
    0 < graphSpectralRadius G := by
  apply spectralRadiusReal_pos_of_ne_zero
  intro hz
  have hh := congrArg (fun X : Matrix V V ℝ => X i j) hz
  simp [graphAdjacency,adjacencyEnvelope,h] at hh

/-- Exact spectral criterion for the entire edge-coordinate box. -/
theorem edge_box_psd_iff_spectralRadius (G : SimpleGraph V) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ u : V → V → ℝ, (∀ i j, |u i j| ≤ δ) →
      ((1/(Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) + edgePart G u).PosSemidef) ↔
    δ * graphSpectralRadius G ≤ 1/(Fintype.card V : ℝ) := by
  rw [edge_box_psd_iff G _ δ hδ,adjacencyEnvelope_eq_smul]
  exact nonneg_envelope_psd_iff_radius _ (graphAdjacency_hermitian G)
    (graphAdjacency_nonneg G) _ δ hδ

/-- At the sharp spectral radius the inequality is attained; no numerical
approximation or conservative replacement of the radius is needed. -/
theorem edge_box_sharp_radius (G : SimpleGraph V) (hρ : 0 < graphSpectralRadius G)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ u : V → V → ℝ, (∀ i j, |u i j| ≤ δ) →
      ((1/(Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) + edgePart G u).PosSemidef) ↔
    δ ≤ 1/((Fintype.card V : ℝ)*graphSpectralRadius G) := by
  rw [edge_box_psd_iff_spectralRadius G δ hδ]
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [show (1/((Fintype.card V : ℝ)*graphSpectralRadius G)) =
    (1/(Fintype.card V : ℝ))/graphSpectralRadius G by rw [div_div]]
  exact (le_div_iff₀ hρ).symm

/-- Sharp spectral multiplier bound for every finite nonempty graph with
an edge: an optimal correction has l1 norm at most n rho(A) theta(G). -/
theorem exists_theta_dual_spectral_bound (G : SimpleGraph V)
    (hρ : 0 < graphSpectralRadius G) :
    ∃ Y : Matrix V V ℝ, (∀ i j, ¬ G.Adj i j → Y i j = 0) ∧
      (theta G • (1 : Matrix V V ℝ) - allOnes + Y).PosSemidef ∧
      (∑ i, ∑ j, |Y i j|) ≤
        (Fintype.card V : ℝ)*graphSpectralRadius G*theta G := by
  classical
  let n : ℝ := Fintype.card V
  let ρ := graphSpectralRadius G
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  let δ : ℝ := 1/(n*ρ)
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos one_pos (mul_pos hn hρ)
  have hbox : ((1/n) • (1 : Matrix V V ℝ) - adjacencyEnvelope G δ).PosSemidef := by
    apply (edge_box_psd_iff G (1/n) δ hδ.le).mp
    exact (edge_box_sharp_radius G hρ δ hδ.le).mpr le_rfl
  obtain ⟨Y,hY,hPSD,hbound⟩ := exists_theta_dual_l1_bound G δ hδ hbox
  refine ⟨Y,hY,hPSD,?_⟩
  have he : theta G / δ = n*ρ*theta G := by
    dsimp [δ]
    rw [div_div_eq_mul_div,mul_comm (theta G),div_one]
  exact hbound.trans_eq he

end ThetaSDP
