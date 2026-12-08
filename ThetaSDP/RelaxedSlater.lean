module

public import ThetaSDP.MatrixSlater

/-! Dual attainment without compactness or primal attainment. Only the
equality-coordinate space is finite dimensional; the primal space may be
any real normed vector space with a linear objective. -/

@[expose] public section
noncomputable section
open Set
open scoped BigOperators

namespace ThetaSDP

section Normed

variable {M E : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The continuous local lift needs no finite-dimensionality of the domain. -/
theorem conic_slater_local_lift
    (K : Set M) (A : M →ₗ[ℝ] E) (hA : Function.Surjective A)
    (c : M →ₗ[ℝ] ℝ) (b : E)
    (X0 : M) (hX0 : X0 ∈ interior K) (hb : A X0 = b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Metric.ball (0 : E) ε,
      ∃ X ∈ K, A X = b+u ∧ c X0-1 ≤ c X := by
  classical
  let basis := Module.Basis.ofVectorSpace ℝ E
  choose g hg using fun i => hA (basis i)
  let B : E →ₗ[ℝ] M := basis.constr ℝ g
  have hcomp : A.comp B = LinearMap.id := by
    apply basis.ext
    intro i
    change A (B (basis i)) = basis i
    rw [show B (basis i) = g i from basis.constr_basis ℝ g i]
    exact hg i
  have hB (u : E) : A (B u) = u := DFunLike.congr_fun hcomp u
  let T : E → M := fun u => X0+B u
  have hT : Continuous T := continuous_const.add B.continuous_of_finiteDimensional
  let U : Set E := {u | T u ∈ interior K ∧ c X0-1 < c (T u)}
  have hcT : Continuous (fun u : E => c (T u)) := by
    have he : (fun u : E => c (T u)) =
        fun u : E => c X0+(c.comp B) u := by
      funext u
      simp [T,map_add]
    rw [he]
    exact continuous_const.add (c.comp B).continuous_of_finiteDimensional
  have hopen : IsOpen U := (isOpen_interior.preimage hT).inter
    (isOpen_lt continuous_const hcT)
  have hU0 : (0 : E) ∈ U := by
    change T 0 ∈ interior K ∧ c X0-1 < c (T 0)
    have ht : T 0 = X0 := by simp [T]
    rw [ht]
    exact ⟨hX0,by linarith⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hopen 0 hU0
  refine ⟨ε,hε,?_⟩
  intro u hu
  have h := hsub hu
  change T u ∈ interior K ∧ c X0-1 < c (T u) at h
  refine ⟨T u,interior_subset h.1,?_,h.2.le⟩
  change A (X0+B u) = b+u
  rw [map_add,hb,hB]

/-- Slater duality at a finite supremum, allowing redundant equalities and
an infinite-dimensional primal normed space. No primal optimizer is asserted. -/
theorem conic_slater_dual_sup
    (K : Set M) (hK : Convex ℝ K)
    (hscale : ∀ X ∈ K, ∀ r : ℝ, 0 ≤ r → r • X ∈ K)
    (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ)
    (b : E) (X0 : M) (hX0 : X0 ∈ interior K) (hb : A X0 = b)
    (p : ℝ) (hopt : ∀ X ∈ K, A X = b → c X ≤ p)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ X ∈ K, A X = b ∧ p-ε < c X) :
    ∃ y : E →ₗ[ℝ] ℝ, y b = p ∧ ∀ X ∈ K, c X ≤ y (A X) := by
  classical
  let R := LinearMap.range A
  let Ar : M →ₗ[ℝ] R := A.rangeRestrict
  let br : R := ⟨b,⟨X0,hb⟩⟩
  have hbr : Ar X0 = br := Subtype.ext hb
  have hsurj : Function.Surjective Ar := by
    rintro ⟨u,⟨X,hX⟩⟩
    exact ⟨X,Subtype.ext hX⟩
  obtain ⟨ε,hε,hlift⟩ := conic_slater_local_lift K Ar hsurj c br X0 hX0 hbr
  have hopt' : ∀ X ∈ K, Ar X = br → c X ≤ p :=
    fun X hX hAX => hopt X hX (congrArg Subtype.val hAX)
  have hnear' : ∀ e : ℝ, 0 < e → ∃ X ∈ K, Ar X = br ∧ p-e < c X := by
    intro e he
    obtain ⟨X,hX,hAX,hcX⟩ := hnear e he
    exact ⟨X,hX,Subtype.ext (by exact hAX),hcX⟩
  obtain ⟨yr,hy,hyineq⟩ := attained_conic_dual_of_local_lift_sup
    K hK hscale Ar c br (c X0-1) p hopt' hnear' ε hε hlift
  obtain ⟨y,hyext⟩ := yr.exists_extend
  have he (u : R) : y (u : E) = yr u := DFunLike.congr_fun hyext u
  exact ⟨y,(he br).trans hy,fun X hX => (hyineq X hX).trans_eq (he (Ar X)).symm⟩

/-- Convenient statement using a nonempty bounded-above set of primal values.
Slater supplies nonemptiness. No closedness or boundedness of K is required. -/
theorem conic_slater_dual_bddAbove
    (K : Set M) (hK : Convex ℝ K)
    (hscale : ∀ X ∈ K, ∀ r : ℝ, 0 ≤ r → r • X ∈ K)
    (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ)
    (b : E) (X0 : M) (hX0 : X0 ∈ interior K) (hb : A X0 = b)
    (hbounded : BddAbove (c '' {X : M | X ∈ K ∧ A X = b})) :
    ∃ y : E →ₗ[ℝ] ℝ, y b = sSup (c '' {X : M | X ∈ K ∧ A X = b}) ∧
      ∀ X ∈ K, c X ≤ y (A X) := by
  let S := c '' {X : M | X ∈ K ∧ A X = b}
  have hn : S.Nonempty := ⟨c X0,X0,⟨interior_subset hX0,hb⟩,rfl⟩
  apply conic_slater_dual_sup K hK hscale A c b X0 hX0 hb (sSup S)
  · intro X hX hAX
    exact le_csSup hbounded ⟨X,⟨hX,hAX⟩,rfl⟩
  · intro e he
    by_contra! h
    have hh : sSup S ≤ sSup S-e := by
      apply csSup_le hn
      rintro _ ⟨X,hX,rfl⟩
      exact h X hX.1 hX.2
    linarith

end Normed

open Matrix Finset
open scoped Matrix.Norms.Elementwise

variable {V I : Type*} [Fintype V] [Nonempty V] [Fintype I]

/-- Matrix Slater with only a bounded-above objective. This concludes dual
attainment, not primal attainment, for arbitrary redundant equality rows. -/
theorem attained_matrix_slater_bddAbove
    (C : Matrix V V ℝ) (hC : C.IsHermitian)
    (D : I → Matrix V V ℝ) (hD : ∀ i, (D i).IsHermitian) (b : I → ℝ)
    (X0 : symmetricSpace V) (hX0 : (X0 : Matrix V V ℝ).PosDef)
    (hb : matrixEqualities D X0 = b)
    (hbounded : BddAbove ((symmetricObjective C) '' {X : symmetricSpace V |
      X ∈ symmetricPSD V ∧ matrixEqualities D X = b})) :
    ∃ y : I → ℝ, (matrixAdjoint D y-C).PosSemidef ∧
      (∑ i, y i*b i) = sSup ((symmetricObjective C) '' {X : symmetricSpace V |
        X ∈ symmetricPSD V ∧ matrixEqualities D X = b}) := by
  classical
  obtain ⟨l,hl,hcert⟩ := conic_slater_dual_bddAbove (symmetricPSD V)
    symmetricPSD_convex symmetricPSD_scale (matrixEqualities D)
    (symmetricObjective C) b X0 (posDef_mem_symmetricPSD_interior X0 hX0)
    hb hbounded
  obtain ⟨y,hy⟩ := linear_coordinate_eval l b
  refine ⟨y,?_,?_⟩
  · have hHerm : (matrixAdjoint D y-C).IsHermitian := by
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
