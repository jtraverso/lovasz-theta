module

public import ThetaSDP.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Attained conic duality from an explicit local lift, and its finite-dimensional
Slater consequence. The constraint map need not have independent rows. -/

@[expose] public section

noncomputable section
open Set

namespace ThetaSDP

section Local

variable {M E : Type*} [AddCommGroup M] [Module ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear functional bounded above on a cone must be nonpositive on it. -/
theorem conic_scaling_nonpos {a B : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → r * a ≤ B) : a ≤ 0 := by
  by_contra! ha
  have h' := h ((|B| + 1)/a) (by positivity)
  rw [div_mul_cancel₀ _ ha.ne'] at h'
  linarith [le_abs_self B]

/-- The hypograph of attainable perturbations of a linear equality constraint. -/
def conicHypograph (K : Set M) (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ)
    (b : E) (L : ℝ) : Set (E × ℝ) :=
  {z | ∃ X ∈ K, A X = b + z.1 ∧ z.2 ≤ c X - L}

theorem conicHypograph_convex (K : Set M) (hK : Convex ℝ K)
    (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ) (b : E) (L : ℝ) :
    Convex ℝ (conicHypograph K A c b L) := by
  intro x hx y hy a d ha hd had
  obtain ⟨X,hX,hAx,hcx⟩ := hx
  obtain ⟨Y,hY,hAy,hcy⟩ := hy
  refine ⟨a • X + d • Y,hK hX hY ha hd had,?_,?_⟩
  · change A (a • X + d • Y) = b + (a • x.1 + d • y.1)
    rw [map_add,map_smul,map_smul,hAx,hAy,smul_add,smul_add]
    calc
      a • b + a • x.1 + (d • b + d • y.1) =
          (a • b + d • b) + (a • x.1 + d • y.1) := by abel
      _ = _ := by rw [← add_smul,had,one_smul]
  · change a * x.2 + d * y.2 ≤ c (a • X + d • Y) - L
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have h := add_le_add (mul_le_mul_of_nonneg_left hcx ha)
      (mul_le_mul_of_nonneg_left hcy hd)
    have hL : a * L + d * L = L := by rw [← add_mul,had,one_mul]
    linarith only [h,hL]

/-- The local lift suffices for a supporting functional at a finite supremum.
The objective may have either sign; its local lower bound is subtracted. -/
theorem conic_exists_support_sup (K : Set M) (hK : Convex ℝ K)
    (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ) (b : E) (L p : ℝ)
    (hopt : ∀ X ∈ K, A X = b → c X ≤ p)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ X ∈ K, A X = b ∧ p-ε < c X)
    (ε : ℝ) (hε : 0 < ε)
    (hlift : ∀ u ∈ Metric.ball (0 : E) ε, ∃ X ∈ K, A X = b + u ∧ L ≤ c X) :
    ∃ f : StrongDual ℝ (E × ℝ), 0 < f (0,1) ∧
      ∀ z ∈ conicHypograph K A c b L, f z ≤ f (0,p-L) := by
  let S := conicHypograph K A c b L
  have hbox : Metric.ball (0 : E) ε ×ˢ Set.Iio (0 : ℝ) ⊆ S := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    obtain ⟨X,hX,hA,hc⟩ := hlift u hu
    exact ⟨X,hX,hA,ht.le.trans (sub_nonneg.mpr hc)⟩
  have hint : (interior S).Nonempty := by
    refine ⟨(0,-1),interior_maximal hbox (Metric.isOpen_ball.prod isOpen_Iio) ?_⟩
    exact ⟨Metric.mem_ball_self hε,by norm_num⟩
  have hzero (t : ℝ) (ht : ((0 : E),t) ∈ S) : t ≤ p-L := by
    obtain ⟨X,hX,hA,hc⟩ := ht
    have hAb : A X = b := by simpa using hA
    linarith only [hc,hopt X hX hAb]
  have hboundary : ((0 : E),p-L) ∉ interior S := by
    intro h
    let F : ℝ → E × ℝ := fun t => (0,t)
    have ho : IsOpen (F ⁻¹' interior S) := isOpen_interior.preimage (by fun_prop)
    obtain ⟨η,hη,hsub⟩ := Metric.isOpen_iff.mp ho (p-L) h
    have hball : p-L+η/2 ∈ Metric.ball (p-L) η := by
      rw [Metric.mem_ball,Real.dist_eq,
        show p-L+η/2-(p-L)=η/2 by ring,abs_of_pos (by linarith : 0<η/2)]
      linarith
    have hbad := hzero _ (interior_subset (hsub hball))
    linarith
  have hdown : ((0 : E),p-L-1) ∈ S := by
    obtain ⟨X,hX,hAX,hc⟩ := hnear 1 one_pos
    refine ⟨X,hX,by simpa using hAX,?_⟩
    linarith only [hc]
  have hproj (x : E) : ∃ a : ℝ, 0 < a ∧ (a • x,(0 : ℝ)) ∈ S := by
    let F : ℝ → E := fun a => a • x
    have ho : IsOpen (F ⁻¹' Metric.ball (0 : E) ε) :=
      Metric.isOpen_ball.preimage (by fun_prop)
    have h0 : (0 : ℝ) ∈ F ⁻¹' Metric.ball (0 : E) ε := by
      change (0 : ℝ) • x ∈ Metric.ball (0 : E) ε
      simpa using Metric.mem_ball_self (x := (0 : E)) hε
    obtain ⟨η,hη,hsub⟩ := Metric.isOpen_iff.mp ho 0 h0
    have hball : η/2 ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<η/2)]
      linarith
    have hu : (η/2) • x ∈ Metric.ball (0 : E) ε := hsub hball
    obtain ⟨X,hX,hA,hc⟩ := hlift _ hu
    exact ⟨η/2,by linarith,⟨X,hX,hA,sub_nonneg.mpr hc⟩⟩
  exact support_positive_objective (conicHypograph_convex K hK A c b L)
    hint hboundary hdown hproj

/-- Attained primal case of the supporting functional theorem. -/
theorem conic_exists_support (K : Set M) (hK : Convex ℝ K)
    (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ) (b : E) (L p : ℝ)
    (Xstar : M) (hstar : Xstar ∈ K) (hAstar : A Xstar = b) (hcstar : c Xstar = p)
    (hopt : ∀ X ∈ K, A X = b → c X ≤ p)
    (ε : ℝ) (hε : 0 < ε)
    (hlift : ∀ u ∈ Metric.ball (0 : E) ε, ∃ X ∈ K, A X = b + u ∧ L ≤ c X) :
    ∃ f : StrongDual ℝ (E × ℝ), 0 < f (0,1) ∧
      ∀ z ∈ conicHypograph K A c b L, f z ≤ f (0,p-L) := by
  apply conic_exists_support_sup K hK A c b L p hopt _ ε hε hlift
  intro η hη
  exact ⟨Xstar,hstar,hAstar,by rw [hcstar]; linarith⟩

/-- A locally feasible box at a finite primal supremum gives an attained
dual linear functional. No closure of the cone or dual cone is assumed. -/
theorem attained_conic_dual_of_local_lift_sup
    (K : Set M) (hK : Convex ℝ K)
    (hscale : ∀ X ∈ K, ∀ r : ℝ, 0 ≤ r → r • X ∈ K)
    (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ) (b : E) (L p : ℝ)
    (hopt : ∀ X ∈ K, A X = b → c X ≤ p)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ X ∈ K, A X = b ∧ p-ε < c X)
    (ε : ℝ) (hε : 0 < ε)
    (hlift : ∀ u ∈ Metric.ball (0 : E) ε, ∃ X ∈ K, A X = b + u ∧ L ≤ c X) :
    ∃ y : E →ₗ[ℝ] ℝ, y b = p ∧ ∀ X ∈ K, c X ≤ y (A X) := by
  obtain ⟨f,hβ,hf⟩ := conic_exists_support_sup K hK A c b L p hopt hnear ε hε hlift
  let β := f (0,1)
  let ell : E →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ E ℝ)
  let y : E →ₗ[ℝ] ℝ := (-β⁻¹) • ell
  have hy (u : E) : y u = -ell u / β := by
    change (-β⁻¹) * ell u = -ell u / β
    rw [div_eq_mul_inv]
    ring
  have hβ' : 0 < β := hβ
  have hbound (X : M) (hX : X ∈ K) : c X - y (A X) ≤ p - y b := by
    have hmem : (A X-b,c X-L) ∈ conicHypograph K A c b L :=
      ⟨X,hX,by change A X = b + (A X-b); rw [add_comm b,sub_add_cancel],le_rfl⟩
    have h := hf _ hmem
    rw [functional_split f (A X-b) (c X-L),functional_split f 0 (p-L)] at h
    have hz : f (0,(0:ℝ)) = 0 := map_zero f
    rw [hz,zero_add] at h
    change ell (A X-b)+(c X-L)*β ≤ (p-L)*β at h
    rw [map_sub] at h
    have hmul (u : E) : y u * β = -ell u := by
      rw [hy,div_mul_cancel₀ _ hβ'.ne']
    apply le_of_mul_le_mul_right _ hβ'
    rw [sub_mul,sub_mul,hmul,hmul]
    linarith only [h]
  have hnonpos (X : M) (hX : X ∈ K) : c X - y (A X) ≤ 0 := by
    apply conic_scaling_nonpos (B := p-y b)
    intro r hr
    have h := hbound (r • X) (hscale X hX r hr)
    rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub] at h
    exact h
  refine ⟨y,?_,fun X hX => sub_nonpos.mp (hnonpos X hX)⟩
  obtain ⟨X,hX,_,_⟩ := hlift 0 (Metric.mem_ball_self hε)
  have h0 : (0 : M) ∈ K := by simpa using hscale X hX 0 le_rfl
  have hz := hbound 0 h0
  simp only [map_zero,sub_self] at hz
  apply le_antisymm (by linarith only [hz])
  by_contra! h
  obtain ⟨Z,hZ,hAZ,hcZ⟩ := hnear (p-y b) (sub_pos.mpr h)
  have hs := hnonpos Z hZ
  rw [hAZ] at hs
  linarith only [hcZ,hs]


/-- Attained primal case, preserving the original interface. -/
theorem attained_conic_dual_of_local_lift
    (K : Set M) (hK : Convex ℝ K) (h0 : (0 : M) ∈ K)
    (hscale : ∀ X ∈ K, ∀ r : ℝ, 0 ≤ r → r • X ∈ K)
    (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ) (b : E) (L p : ℝ)
    (Xstar : M) (hstar : Xstar ∈ K) (hAstar : A Xstar = b) (hcstar : c Xstar = p)
    (hopt : ∀ X ∈ K, A X = b → c X ≤ p)
    (ε : ℝ) (hε : 0 < ε)
    (hlift : ∀ u ∈ Metric.ball (0 : E) ε, ∃ X ∈ K, A X = b + u ∧ L ≤ c X) :
    ∃ y : E →ₗ[ℝ] ℝ, y b = p ∧ ∀ X ∈ K, c X ≤ y (A X) := by
  apply attained_conic_dual_of_local_lift_sup K hK hscale A c b L p hopt _ ε hε hlift
  intro η hη
  exact ⟨Xstar,hstar,hAstar,by rw [hcstar]; linarith⟩

end Local

section Finite

variable {M E : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ M]
  [FiniteDimensional ℝ E]

/-- A surjective linear map between finite-dimensional real spaces admits
a continuous linear right inverse. -/
theorem exists_linear_section (A : M →ₗ[ℝ] E) (hA : Function.Surjective A) :
    ∃ B : E →ₗ[ℝ] M, ∀ u, A (B u) = u := by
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
  exact ⟨B,fun u => DFunLike.congr_fun hcomp u⟩

/-- Slater's condition in finite dimension gives an attained dual multiplier
for a compact feasible section of a convex cone, when the equality map is onto. -/
theorem attained_conic_dual_surjective
    (K : Set M) (hK : Convex ℝ K) (h0 : (0 : M) ∈ K)
    (hscale : ∀ X ∈ K, ∀ r : ℝ, 0 ≤ r → r • X ∈ K)
    (A : M →ₗ[ℝ] E) (hA : Function.Surjective A)
    (c : M →ₗ[ℝ] ℝ) (b : E) (X0 : M)
    (hX0 : X0 ∈ interior K) (hb : A X0 = b)
    (hcompact : IsCompact {X : M | X ∈ K ∧ A X = b}) :
    ∃ Xstar ∈ K, A Xstar = b ∧
      ∃ y : E →ₗ[ℝ] ℝ, y b = c Xstar ∧ ∀ X ∈ K, c X ≤ y (A X) := by
  classical
  let F : Set M := {X | X ∈ K ∧ A X = b}
  have hF : F.Nonempty := ⟨X0,interior_subset hX0,hb⟩
  obtain ⟨Xstar,hstar,hmax⟩ := hcompact.exists_isMaxOn hF
    c.continuous_of_finiteDimensional.continuousOn
  obtain ⟨B,hB⟩ := exists_linear_section A hA
  let L := c X0-1
  let T : E → M := fun u => X0+B u
  have hT : Continuous T := continuous_const.add B.continuous_of_finiteDimensional
  let U : Set E := {u | T u ∈ interior K ∧ L < c (T u)}
  have hopen : IsOpen U :=
    (isOpen_interior.preimage hT).inter
      (isOpen_lt continuous_const (c.continuous_of_finiteDimensional.comp hT))
  have hU0 : (0 : E) ∈ U := by
    change T 0 ∈ interior K ∧ L < c (T 0)
    have ht : T 0 = X0 := by simp [T]
    rw [ht]
    exact ⟨hX0,by dsimp [L]; linarith⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hopen 0 hU0
  have hlift : ∀ u ∈ Metric.ball (0 : E) ε, ∃ X ∈ K, A X = b+u ∧ L ≤ c X := by
    intro u hu
    have h := hsub hu
    change T u ∈ interior K ∧ L < c (T u) at h
    refine ⟨T u,interior_subset h.1,?_,h.2.le⟩
    change A (X0+B u) = b+u
    rw [map_add,hb,hB]
  have hstar' : Xstar ∈ K ∧ A Xstar = b := hstar
  obtain ⟨y,hy,hcert⟩ := attained_conic_dual_of_local_lift K hK h0 hscale A c b L
    (c Xstar) Xstar hstar'.1 hstar'.2 rfl
    (fun X hX hAX => hmax (show X ∈ F from ⟨hX,hAX⟩)) ε hε hlift
  exact ⟨Xstar,hstar'.1,hstar'.2,y,hy,hcert⟩

/-- Redundant equality constraints do not change Slater dual attainment:
separate in the range of the equality map and extend the multiplier. -/
theorem attained_conic_dual
    (K : Set M) (hK : Convex ℝ K) (h0 : (0 : M) ∈ K)
    (hscale : ∀ X ∈ K, ∀ r : ℝ, 0 ≤ r → r • X ∈ K)
    (A : M →ₗ[ℝ] E) (c : M →ₗ[ℝ] ℝ) (b : E) (X0 : M)
    (hX0 : X0 ∈ interior K) (hb : A X0 = b)
    (hcompact : IsCompact {X : M | X ∈ K ∧ A X = b}) :
    ∃ Xstar ∈ K, A Xstar = b ∧
      ∃ y : E →ₗ[ℝ] ℝ, y b = c Xstar ∧ ∀ X ∈ K, c X ≤ y (A X) := by
  classical
  let R := LinearMap.range A
  let Ar : M →ₗ[ℝ] R := A.rangeRestrict
  let br : R := ⟨b,⟨X0,hb⟩⟩
  have hbr : Ar X0 = br := Subtype.ext hb
  have hsurj : Function.Surjective Ar := by
    rintro ⟨u,⟨X,hX⟩⟩
    exact ⟨X,Subtype.ext hX⟩
  have hset : {X : M | X ∈ K ∧ Ar X = br} = {X : M | X ∈ K ∧ A X = b} := by
    ext X
    constructor
    · intro h
      exact ⟨h.1,congrArg Subtype.val h.2⟩
    · intro h
      exact ⟨h.1,Subtype.ext (by exact h.2)⟩
  obtain ⟨Xstar,hstar,hAstar,yr,hy,hyineq⟩ :=
    attained_conic_dual_surjective K hK h0 hscale Ar hsurj c br X0 hX0 hbr
      (by rw [hset]; exact hcompact)
  obtain ⟨y,hyext⟩ := yr.exists_extend
  have he (u : R) : y (u : E) = yr u := DFunLike.congr_fun hyext u
  exact ⟨Xstar,hstar,congrArg Subtype.val hAstar,y,(he br).trans hy,
    fun X hX => (hyineq X hX).trans_eq (he (Ar X)).symm⟩

end Finite

end ThetaSDP
