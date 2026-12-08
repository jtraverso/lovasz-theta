module

public import ThetaSDP.ConicSlater
public import ThetaSDP.GeneralObjective
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

/-! Slater duality for arbitrary finite systems of real symmetric matrix
equalities. The cone has interior in the symmetric subspace, not in the
space of all matrices. No independence assumption on the equality rows. -/

@[expose] public section

noncomputable section
open Matrix Finset Set
open scoped BigOperators Matrix.Norms.Elementwise Pointwise

namespace ThetaSDP

variable {V : Type*} [Fintype V]

/-- Work in the symmetric subspace to express the correct relative Slater condition. -/
def symmetricSpace (V : Type*) : Submodule ℝ (Matrix V V ℝ) where
  carrier := {X | ∀ i j, X i j = X j i}
  zero_mem' := by intro i j; rfl
  add_mem' := by
    intro X Y hX hY i j
    change X i j + Y i j = X j i + Y j i
    rw [hX i j,hY i j]
  smul_mem' := by
    intro r X hX i j
    change r * X i j = r * X j i
    rw [hX i j]

theorem mem_symmetricSpace_iff (X : Matrix V V ℝ) :
    X ∈ symmetricSpace V ↔ X.IsHermitian := by
  constructor
  · intro h
    apply Matrix.IsHermitian.ext
    intro i j
    simpa using h j i
  · intro h i j
    simpa using h.apply j i

def symmetricPSD (V : Type*) : Set (symmetricSpace V) :=
  {X | (X : Matrix V V ℝ).PosSemidef}

theorem symmetricPSD_convex : Convex ℝ (symmetricPSD V) := by
  intro X hX Y hY a b ha hb _
  change (a • (X : Matrix V V ℝ) + b • (Y : Matrix V V ℝ)).PosSemidef
  exact ((show (X : Matrix V V ℝ).PosSemidef from hX).smul ha).add
    ((show (Y : Matrix V V ℝ).PosSemidef from hY).smul hb)

theorem symmetricPSD_zero : (0 : symmetricSpace V) ∈ symmetricPSD V :=
  Matrix.PosSemidef.zero

theorem symmetricPSD_scale (X : symmetricSpace V) (hX : X ∈ symmetricPSD V)
    (r : ℝ) (hr : 0 ≤ r) : r • X ∈ symmetricPSD V := by
  exact (show (X : Matrix V V ℝ).PosSemidef from hX).smul hr

/-- A positive definite real matrix has a positive scalar spectral margin. -/
theorem posDef_has_scalar_margin [DecidableEq V] [Nonempty V]
    {X : Matrix V V ℝ} (hX : X.PosDef) :
    ∃ η : ℝ, 0 < η ∧ (X - η • (1 : Matrix V V ℝ)).PosSemidef := by
  classical
  let S : Finset ℝ := Finset.univ.image hX.isHermitian.eigenvalues
  have hn : S.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact ⟨hX.isHermitian.eigenvalues v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  let η := S.min' hn
  have hη : 0 < η := by
    have hm : η ∈ S := Finset.min'_mem S hn
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    rw [← hi]
    exact hX.eigenvalues_pos i
  have heig (i : V) : η ≤ hX.isHermitian.eigenvalues i :=
    Finset.min'_le S _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨η,hη,Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr ⟨?_,?_⟩⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    change X j i - η * (1 : Matrix V V ℝ) j i =
      X i j - η * (1 : Matrix V V ℝ) i j
    have he : X j i = X i j := by simpa using hX.isHermitian.apply i j
    rw [he]
    by_cases hij : i=j
    · subst j
      rfl
    · simp [Matrix.one_apply,hij,Ne.symm hij]
  · intro t ht
    have hs : spectrum ℝ (X - η • (1 : Matrix V V ℝ)) = spectrum ℝ X - {η} := by
      rw [spectrum.sub_singleton_eq,Algebra.algebraMap_eq_smul_one]
    rw [hs,hX.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨a,⟨i,rfl⟩,z,hz,rfl⟩ := Set.mem_sub.mp ht
    have hz' : z = η := hz
    subst z
    exact sub_nonneg.mpr (heig i)

/-- The scalar margin plus the elementwise perturbation estimate gives an
open PSD neighborhood inside the symmetric subspace. -/
theorem posDef_mem_symmetricPSD_interior [Nonempty V] (X : symmetricSpace V)
    (hX : (X : Matrix V V ℝ).PosDef) : X ∈ interior (symmetricPSD V) := by
  classical
  obtain ⟨η,hη,hmargin⟩ := posDef_has_scalar_margin hX
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  let ε := η/n
  have hε : 0 < ε := div_pos hη hn
  have hscale : ε * n ≤ η := by
    change η/n*n ≤ η
    rw [div_mul_cancel₀ _ hn.ne']
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Metric.ball_mem_nhds X hε)
  intro Y hY
  let Z : Matrix V V ℝ := (Y : Matrix V V ℝ) - (X : Matrix V V ℝ)
  have hzH : Z.IsHermitian := (mem_symmetricSpace_iff Z).mp ((symmetricSpace V).sub_mem Y.property X.property)
  have hnorm : ‖Z‖ < ε := by
    have h := (Metric.mem_ball.mp hY)
    rw [dist_eq_norm] at h
    change ‖((Y-X : symmetricSpace V) : Matrix V V ℝ)‖ < ε at h
    exact h
  have hbound (i j : V) : |Z i j| ≤ ε := by
    have h := Matrix.norm_apply_le_norm Z (i := i) (j := j)
    rw [Real.norm_eq_abs] at h
    exact h.trans hnorm.le
  have hp := psd_diagonal_add_of_entry_bound hε.le hscale hzH hbound
  have hsum := hmargin.add hp
  change (Y : Matrix V V ℝ).PosSemidef
  convert hsum using 1 <;> dsimp [Z] <;> abel

/-- Pairing with a matrix defines a linear functional in the symmetric subspace. -/
def symmetricObjective (C : Matrix V V ℝ) : symmetricSpace V →ₗ[ℝ] ℝ where
  toFun X := pairing C X
  map_add' X Y := pairing_add_right C X Y
  map_smul' r X := pairing_smul_right r C X

variable {I : Type*} [Fintype I]

/-- The equality map and its explicit matrix adjoint, for arbitrary rows. -/
def matrixEqualities (D : I → Matrix V V ℝ) : symmetricSpace V →ₗ[ℝ] (I → ℝ) where
  toFun X i := pairing (D i) X
  map_add' X Y := by
    funext i
    exact pairing_add_right (D i) X Y
  map_smul' r X := by
    funext i
    exact pairing_smul_right r (D i) X

def matrixAdjoint (D : I → Matrix V V ℝ) (y : I → ℝ) : Matrix V V ℝ :=
  ∑ i, y i • D i

theorem matrixAdjoint_pairing (D : I → Matrix V V ℝ) (y : I → ℝ) (X : Matrix V V ℝ) :
    pairing (matrixAdjoint D y) X = ∑ i, y i * pairing (D i) X := by
  classical
  unfold matrixAdjoint
  change pairing (∑ i ∈ (Finset.univ : Finset I), y i • D i) X =
    ∑ i ∈ (Finset.univ : Finset I), y i * pairing (D i) X
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,pairing_add_left,pairing_smul_left,ih]

theorem linear_coordinate_eval (l : (I → ℝ) →ₗ[ℝ] ℝ) (u : I → ℝ) :
    ∃ y : I → ℝ, ∀ v : I → ℝ, l v = ∑ i, y i * v i := by
  classical
  refine ⟨fun i => l (Pi.single i 1),?_⟩
  intro v
  have he : v = ∑ i : I, v i • Pi.single i (1:ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- Attained SDP duality for arbitrary finite symmetric equality rows, with
compact feasible section and one positive definite feasible matrix. The
dual slack is an explicit matrix and the primal and dual values coincide. -/
theorem attained_matrix_slater [Nonempty V]
    (C : Matrix V V ℝ) (hC : C.IsHermitian)
    (D : I → Matrix V V ℝ) (hD : ∀ i, (D i).IsHermitian) (b : I → ℝ)
    (X0 : symmetricSpace V) (hX0 : (X0 : Matrix V V ℝ).PosDef)
    (hb : matrixEqualities D X0 = b)
    (hcompact : IsCompact {X : symmetricSpace V |
      X ∈ symmetricPSD V ∧ matrixEqualities D X = b}) :
    ∃ X : symmetricSpace V, X ∈ symmetricPSD V ∧ matrixEqualities D X = b ∧
      ∃ y : I → ℝ, (matrixAdjoint D y - C).PosSemidef ∧
        (∑ i, y i * b i) = pairing C X := by
  classical
  obtain ⟨X,hX,hAX,l,hl,hcert⟩ :=
    attained_conic_dual (symmetricPSD V) symmetricPSD_convex symmetricPSD_zero
      symmetricPSD_scale (matrixEqualities D) (symmetricObjective C) b X0
      (posDef_mem_symmetricPSD_interior X0 hX0) hb hcompact
  obtain ⟨y,hy⟩ := linear_coordinate_eval l b
  refine ⟨X,hX,hAX,y,?_,?_⟩
  · have hHerm : (matrixAdjoint D y - C).IsHermitian := by
      apply (mem_symmetricSpace_iff _).mp
      refine (symmetricSpace V).sub_mem ?_ ((mem_symmetricSpace_iff C).mpr hC)
      exact (symmetricSpace V).sum_mem (fun i _ =>
        (symmetricSpace V).smul_mem (y i) ((mem_symmetricSpace_iff (D i)).mpr (hD i)))
    apply psd_of_nonneg_on_trace_one hHerm
    intro Z hZ _
    let Z' : symmetricSpace V := ⟨Z,(mem_symmetricSpace_iff Z).mpr hZ.isHermitian⟩
    have h := hcert Z' hZ
    change pairing C Z ≤ l (matrixEqualities D Z') at h
    rw [hy] at h
    change pairing C Z ≤ ∑ i, y i * pairing (D i) Z at h
    rw [pairing_sub_left,matrixAdjoint_pairing]
    linarith
  · rw [← hy b]
    exact hl

end ThetaSDP
