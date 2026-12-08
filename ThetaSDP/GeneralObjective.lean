module

public import ThetaSDP.StrongDuality
public import ThetaSDP.Bounds

/-! Attained duality for arbitrary symmetric objectives on the graph-constrained
trace-one PSD slice. The separation argument uses the same edge perturbation
box as the ordinary theta proof; a shift of the objective handles both signs. -/

@[expose] public section

noncomputable section

open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V]

theorem pairing_add_right (D X Y : Matrix V V ℝ) :
    pairing D (X + Y) = pairing D X + pairing D Y := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

theorem pairing_continuous (D : Matrix V V ℝ) :
    Continuous (pairing D : Matrix V V ℝ → ℝ) := by
  unfold pairing
  fun_prop

def matrixOpt (D : Matrix V V ℝ) (G : SimpleGraph V) : ℝ :=
  sSup (pairing D '' feasibleSet G)

theorem pairing_le_matrixOpt {D : Matrix V V ℝ} {G : SimpleGraph V}
    {X : Matrix V V ℝ} (hX : Feasible G X) :
    pairing D X ≤ matrixOpt D G :=
  le_csSup ((feasible_isCompact G).bddAbove_image (pairing_continuous D).continuousOn)
    ⟨X, hX, rfl⟩

theorem exists_matrixOpt_maximizer [Nonempty V] (D : Matrix V V ℝ)
    (G : SimpleGraph V) : ∃ X, Feasible G X ∧ pairing D X = matrixOpt D G := by
  obtain ⟨X, hX, hmax⟩ := (feasible_isCompact G).exists_isMaxOn
    (feasible_nonempty G) (pairing_continuous D).continuousOn
  refine ⟨X, hX, le_antisymm (pairing_le_matrixOpt hX) ?_⟩
  apply csSup_le ((feasible_nonempty G).image (pairing D))
  rintro _ ⟨Y, hY, rfl⟩
  exact hmax hY

/-- A common lower bound on the whole trace-one PSD slice, independent of
the graph. Compactness removes any sign restriction on the objective. -/
theorem exists_pairing_lower_bound [Nonempty V] (D : Matrix V V ℝ) :
    ∃ L : ℝ, ∀ X : Matrix V V ℝ, X.PosSemidef → X.trace = 1 → L ≤ pairing D X := by
  obtain ⟨X, _, hmin⟩ := (feasible_isCompact (⊥ : SimpleGraph V)).exists_isMinOn
    (feasible_nonempty (⊥ : SimpleGraph V)) (pairing_continuous D).continuousOn
  refine ⟨pairing D X, ?_⟩
  intro Y hY htr
  exact hmin (show Feasible (⊥ : SimpleGraph V) Y from
    ⟨hY, htr, fun _ _ h => False.elim h⟩)

def weightedHypograph (D : Matrix V V ℝ) (G : SimpleGraph V) (L : ℝ) :
    Set ((V → V → ℝ) × ℝ) :=
  {z | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = 1 ∧
    (∀ i j, G.Adj i j → X i j = (z.1 i j + z.1 j i) / 2) ∧
    z.2 ≤ pairing D X - L}

theorem weighted_hypograph_convex (D : Matrix V V ℝ) (G : SimpleGraph V) (L : ℝ) :
    Convex ℝ (weightedHypograph D G L) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨X, hX, hxtr, hxedge, hxobj⟩ := hx
  obtain ⟨Y, hY, hytr, hyedge, hyobj⟩ := hy
  refine ⟨a • X + b • Y, (hX.smul ha).add (hY.smul hb), ?_, ?_, ?_⟩
  · simp [Matrix.trace_add, Matrix.trace_smul, hxtr, hytr, hab]
  · intro i j he
    change a * X i j + b * Y i j =
      ((a * x.1 i j + b * y.1 i j) + (a * x.1 j i + b * y.1 j i)) / 2
    rw [hxedge i j he, hyedge i j he]
    ring
  · change a * x.2 + b * y.2 ≤ pairing D (a • X + b • Y) - L
    rw [pairing_add_right, pairing_smul_right, pairing_smul_right]
    have h := add_le_add (mul_le_mul_of_nonneg_left hxobj ha)
      (mul_le_mul_of_nonneg_left hyobj hb)
    have hs : a * L + b * L = L := by rw [← add_mul, hab, one_mul]
    linarith only [h, hs]

theorem box_mem_weighted_hypograph [Nonempty V] (D : Matrix V V ℝ)
    (G : SimpleGraph V) (L : ℝ)
    (hL : ∀ X : Matrix V V ℝ, X.PosSemidef → X.trace = 1 → L ≤ pairing D X)
    (u : V → V → ℝ) (t : ℝ)
    (hu : ∀ i j, |u i j| ≤ (1 : ℝ) / (Fintype.card V : ℝ)^2)
    (ht : t ≤ 0) : (u,t) ∈ weightedHypograph D G L := by
  obtain ⟨X, hX, htr, hedge, _⟩ := box_mem_hypograph G u 0 hu le_rfl
  exact ⟨X, hX, htr, hedge, ht.trans (sub_nonneg.mpr (hL X hX htr))⟩

theorem weighted_zero_projection_bound (D : Matrix V V ℝ) (G : SimpleGraph V)
    (L : ℝ) {t : ℝ} :
    ((0 : V → V → ℝ),t) ∈ weightedHypograph D G L → t ≤ matrixOpt D G - L := by
  rintro ⟨X,hX,htr,hedge,ht⟩
  have hfeas : Feasible G X := ⟨hX,htr,fun i j h => by simpa using hedge i j h⟩
  exact ht.trans (sub_le_sub_right (pairing_le_matrixOpt hfeas) L)

theorem exists_weighted_edge_support [Nonempty V] (D : Matrix V V ℝ)
    (G : SimpleGraph V) (L : ℝ)
    (hL : ∀ X : Matrix V V ℝ, X.PosSemidef → X.trace = 1 → L ≤ pairing D X) :
    ∃ f : StrongDual ℝ ((V → V → ℝ) × ℝ), 0 < f (0,1) ∧
      ∀ z ∈ weightedHypograph D G L, f z ≤ f (0,matrixOpt D G - L) := by
  classical
  let δ : ℝ := 1 / (Fintype.card V : ℝ)^2
  have hδ : 0 < δ := by
    have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    dsimp [δ]
    positivity
  let U : Set (V → V → ℝ) := {u | ∀ i j, |u i j| < δ}
  have hU : IsOpen U := by
    have heq : U = ⋂ i : V, ⋂ j : V, {u : V → V → ℝ | |u i j| < δ} := by
      ext u
      simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : V → V → ℝ) ∈ U := by
    change ∀ i j, |(0 : ℝ)| < δ
    simpa using fun (_ _ : V) => hδ
  have hbox : U ×ˢ Set.Iio (0 : ℝ) ⊆ weightedHypograph D G L := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    exact box_mem_weighted_hypograph D G L hL u t (fun i j => (hu i j).le) ht.le
  have hint : (interior (weightedHypograph D G L)).Nonempty := by
    refine ⟨(0,-1), interior_maximal hbox (hU.prod isOpen_Iio) ?_⟩
    exact ⟨h0, by norm_num⟩
  let p := matrixOpt D G - L
  have hboundary : ((0 : V → V → ℝ),p) ∉ interior (weightedHypograph D G L) := by
    intro h
    let F : ℝ → (V → V → ℝ) × ℝ := fun t => (0,t)
    have ho : IsOpen (F ⁻¹' interior (weightedHypograph D G L)) :=
      isOpen_interior.preimage (by fun_prop)
    obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho p h
    have hball : p + ε/2 ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show p + ε/2 - p = ε/2 by ring, abs_of_pos (by linarith : 0 < ε/2)]
      linarith
    have hbad := weighted_zero_projection_bound D G L (interior_subset (hs hball))
    change p + ε/2 ≤ p at hbad
    linarith
  obtain ⟨X,hX,hobj⟩ := exists_matrixOpt_maximizer D G
  have hdown : ((0 : V → V → ℝ),p - 1) ∈ weightedHypograph D G L := by
    refine ⟨X,hX.1,hX.2.1,?_,by dsimp [p]; linarith⟩
    intro i j he
    simp [hX.2.2 i j he]
  have hproj (x : V → V → ℝ) : ∃ a : ℝ, 0 < a ∧
      (a • x, (0 : ℝ)) ∈ weightedHypograph D G L := by
    let F : ℝ → (V → V → ℝ) := fun a => a • x
    have ho : IsOpen (F ⁻¹' U) := hU.preimage (by fun_prop)
    have hzero : (0 : ℝ) ∈ F ⁻¹' U := by simpa [F] using h0
    obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho 0 hzero
    have hball : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε/2)]
      linarith
    have hu : (ε/2) • x ∈ U := hs hball
    exact ⟨ε/2, by linarith,
      box_mem_weighted_hypograph D G L hL _ _ (fun i j => (hu i j).le) le_rfl⟩
  exact support_positive_objective (weighted_hypograph_convex D G L) hint hboundary hdown hproj

/-- Weak duality with any symmetric objective, using the Schur product. -/
theorem matrixOpt_le_of_dual_certificate [DecidableEq V] [Nonempty V]
    (D : Matrix V V ℝ) (G : SimpleGraph V) {t : ℝ} {Y : Matrix V V ℝ}
    (hY : ∀ i j, ¬ G.Adj i j → Y i j = 0)
    (hPSD : (t • (1 : Matrix V V ℝ) - D + Y).PosSemidef) :
    matrixOpt D G ≤ t := by
  classical
  apply csSup_le ((feasible_nonempty G).image (pairing D))
  rintro _ ⟨X,hX,rfl⟩
  have hzero : pairing Y X = 0 := by
    unfold pairing
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : G.Adj i j
    · rw [hX.2.2 i j he, mul_zero]
    · rw [hY i j he, zero_mul]
  have hn : 0 ≤ pairing (t • (1 : Matrix V V ℝ) - D + Y) X :=
    objective_nonneg (hPSD.hadamard hX.1)
  rw [pairing_add_left,pairing_sub_left,pairing_smul_left,pairing_one_left,
    hX.2.1,mul_one,hzero,add_zero] at hn
  linarith

/-- Direct attained strong duality for every symmetric objective D. -/
theorem exists_matrix_dual_certificate [DecidableEq V] [Nonempty V]
    (D : Matrix V V ℝ) (hD : D.IsHermitian) (G : SimpleGraph V) :
    ∃ Y : Matrix V V ℝ, (∀ i j, ¬ G.Adj i j → Y i j = 0) ∧
      (matrixOpt D G • (1 : Matrix V V ℝ) - D + Y).PosSemidef := by
  classical
  obtain ⟨L,hL⟩ := exists_pairing_lower_bound D
  obtain ⟨f,hβ,hf⟩ := exists_weighted_edge_support D G L hL
  let β := f (0,1)
  let C : Matrix V V ℝ := fun i j =>
    if G.Adj i j then f (Pi.single i (Pi.single j (1:ℝ)),0) else 0
  let Y : Matrix V V ℝ := (-1/(2*β)) • (C + Cᵀ)
  have hYzero (i j : V) (he : ¬ G.Adj i j) : Y i j = 0 := by
    have he' : ¬ G.Adj j i := fun h => he h.symm
    change (-1/(2*β)) * (C i j + C j i) = 0
    have hci : C i j = 0 := if_neg he
    have hcj : C j i = 0 := if_neg he'
    rw [hci,hcj,add_zero,mul_zero]
  refine ⟨Y,hYzero,?_⟩
  let A : Matrix V V ℝ := matrixOpt D G • (1 : Matrix V V ℝ) - D + Y
  have hAH : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    change matrixOpt D G * (1 : Matrix V V ℝ) j i - D j i + (-1/(2*β)) * (C j i + C i j) =
      matrixOpt D G * (1 : Matrix V V ℝ) i j - D i j + (-1/(2*β)) * (C i j + C j i)
    have hsym : D j i = D i j := by simpa using hD.apply i j
    rw [hsym,add_comm (C j i) (C i j)]
    by_cases he : i = j
    · subst j
      rfl
    · simp [Matrix.one_apply, he, Ne.symm he]
  apply psd_of_nonneg_on_trace_one hAH
  intro X hX htr
  let u : V → V → ℝ := fun i j => if G.Adj i j then X i j else 0
  have hu : (u,pairing D X - L) ∈ weightedHypograph D G L := by
    refine ⟨X,hX,htr,?_,le_rfl⟩
    intro i j he
    have hsym : X j i = X i j := by simpa using hX.isHermitian.apply i j
    simp only [u,he,he.symm,if_true,hsym]
    ring
  have hlin := hf (u,pairing D X - L) hu
  rw [functional_split f u (pairing D X - L),
    functional_split f 0 (matrixOpt D G - L)] at hlin
  have hzero : f (0, (0:ℝ)) = 0 := by
    change f 0 = 0
    exact map_zero f
  rw [hzero,zero_add,functional_matrix_eval f u] at hlin
  have heval : (∑ i : V, ∑ j : V, f (Pi.single i (Pi.single j (1:ℝ)),0) * u i j) =
      pairing C X := by
    unfold pairing
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : G.Adj i j <;> simp [C,u,he]
  rw [heval] at hlin
  change pairing C X + (pairing D X - L) * β ≤ (matrixOpt D G - L) * β at hlin
  have hβ' : 0 < β := hβ
  have hineq : pairing C X / β + pairing D X ≤ matrixOpt D G := by
    have hnorm : pairing C X / β * β = pairing C X := div_mul_cancel₀ _ hβ'.ne'
    apply le_of_mul_le_mul_right _ hβ'
    rw [add_mul, hnorm]
    linarith only [hlin]
  have hy : pairing Y X = -(pairing C X / β) := by
    rw [show Y = (-1/(2*β)) • (C + Cᵀ) from rfl,
      pairing_smul_left,pairing_add_left,pairing_transpose_left C X hX.isHermitian]
    field_simp
    <;> ring
  rw [show A = matrixOpt D G • (1 : Matrix V V ℝ) - D + Y from rfl,
    pairing_add_left,pairing_sub_left,pairing_smul_left,pairing_one_left,
    htr,mul_one,hy]
  linarith

/-- Strong duality in optimization form, including attainment on both sides. -/
theorem matrixOpt_isLeast_dual [DecidableEq V] [Nonempty V] (D : Matrix V V ℝ)
    (hD : D.IsHermitian) (G : SimpleGraph V) :
    IsLeast {t : ℝ | ∃ Y : Matrix V V ℝ,
      (∀ i j, ¬ G.Adj i j → Y i j = 0) ∧
      (t • (1 : Matrix V V ℝ) - D + Y).PosSemidef} (matrixOpt D G) := by
  refine ⟨exists_matrix_dual_certificate D hD G, ?_⟩
  rintro t ⟨Y,hY,hP⟩
  exact matrixOpt_le_of_dual_certificate D G hY hP

theorem matrixOpt_allOnes (G : SimpleGraph V) :
    matrixOpt (allOnes : Matrix V V ℝ) G = theta G := by
  unfold matrixOpt theta
  rw [show pairing (allOnes : Matrix V V ℝ) = objective from funext pairing_allOnes_left]

end ThetaSDP
