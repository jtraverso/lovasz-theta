module

public import ThetaSDP.GeneralObjective
public import ThetaSDP.RobustPSD

/-! A graph-specific quantitative dual certificate bound.
The test matrix has the opposite signs of the dual correction on each edge.
No choice of a particular separating functional is needed. -/

@[expose] public section
noncomputable section

open Matrix Finset Set
open scoped BigOperators

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- A graph-supported dual correction in an attained certificate is symmetric
when the objective is symmetric. -/
theorem edgeCorrection_hermitian (C Y : Matrix V V ℝ) (t : ℝ)
    (hC : C.IsHermitian)
    (hPSD : (t • (1 : Matrix V V ℝ) - C + Y).PosSemidef) :
    Y.IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial]
  have h := hPSD.isHermitian.apply i j
  rw [star_trivial] at h
  change t * (1 : Matrix V V ℝ) j i - C j i + Y j i =
    t * (1 : Matrix V V ℝ) i j - C i j + Y i j at h
  have hc : C j i = C i j := by simpa using hC.apply i j
  rw [hc] at h
  have hi : (1 : Matrix V V ℝ) j i = (1 : Matrix V V ℝ) i j := by
    by_cases he : i=j
    · subst j
      rfl
    · simp [Matrix.one_apply,he,Ne.symm he]
  rw [hi] at h
  linarith

/-- The entrywise l1 norm of every supported correction at a feasible
dual value t is bounded by (t-L)/delta. The exact robust matrix criterion
is the hypothesis on delta, not a conservative radius. -/
theorem edge_dual_l1_bound (G : SimpleGraph V) (C Y : Matrix V V ℝ)
    (t L δ : ℝ) (hδ : 0 < δ) (hC : C.IsHermitian)
    (hY : ∀ i j, ¬ G.Adj i j → Y i j = 0)
    (hPSD : (t • (1 : Matrix V V ℝ) - C + Y).PosSemidef)
    (hL : ∀ X : Matrix V V ℝ, X.PosSemidef → X.trace = 1 → L ≤ pairing C X)
    (hbox : ((1/(Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) -
      adjacencyEnvelope G δ).PosSemidef) :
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
  linarith only [hnonneg,hL X hX htr]

/-- An attained theta certificate has a bounded l1 edge correction at every
positive admissible radius. In particular any sharp spectral radius is
permitted once its robust matrix inequality is supplied. -/
theorem exists_theta_dual_l1_bound (G : SimpleGraph V) (δ : ℝ) (hδ : 0 < δ)
    (hbox : ((1/(Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) -
      adjacencyEnvelope G δ).PosSemidef) :
    ∃ Y : Matrix V V ℝ, (∀ i j, ¬ G.Adj i j → Y i j = 0) ∧
      (theta G • (1 : Matrix V V ℝ) - allOnes + Y).PosSemidef ∧
      (∑ i, ∑ j, |Y i j|) ≤ theta G/δ := by
  classical
  obtain ⟨Y,hY,hPSD⟩ := exists_dual_certificate G
  have hC : (allOnes : Matrix V V ℝ).IsHermitian := posSemidef_allOnes.isHermitian
  have hL (X : Matrix V V ℝ) (hX : X.PosSemidef) (_ : X.trace = 1) :
      0 ≤ pairing allOnes X := by
    rw [pairing_allOnes_left]
    exact objective_nonneg hX
  refine ⟨Y,hY,hPSD,?_⟩
  simpa using edge_dual_l1_bound G allOnes Y (theta G) 0 δ hδ hC hY hPSD hL hbox

end ThetaSDP
