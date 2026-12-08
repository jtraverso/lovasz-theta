module

public import ThetaSDP.MatrixPairing
public import ThetaSDP.Separation

/-! Full-dimensional edge hypograph. We deliberately use all ordered matrix
coordinates, impose only their symmetric edge averages, and leave the other
coordinates free. This avoids any choice of edge orientation or quotient. -/

@[expose] public section

noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V]

def EdgeCoordinates (V : Type*) := V → V → ℝ

/-- Symmetric edge part; all nonedge and diagonal entries vanish. -/
def edgePart (G : SimpleGraph V) (u : V → V → ℝ) : Matrix V V ℝ := by
  classical
  exact fun i j => if G.Adj i j then (u i j + u j i) / 2 else 0

def hypograph (G : SimpleGraph V) : Set ((V → V → ℝ) × ℝ) :=
  {z | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = 1 ∧
    (∀ i j, G.Adj i j → X i j = (z.1 i j + z.1 j i) / 2) ∧ z.2 ≤ objective X}

theorem edgePart_hermitian (G : SimpleGraph V) (u : V → V → ℝ) :
    (edgePart G u).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : G.Adj i j
  · simp [edgePart, h, h.symm, add_comm]
  · have hn : ¬ G.Adj j i := fun he => h he.symm
    simp [edgePart, h, hn]

theorem hypograph_convex (G : SimpleGraph V) : Convex ℝ (hypograph G) := by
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
  · change a * x.2 + b * y.2 ≤ objective (a • X + b • Y)
    rw [objective_add, objective_smul, objective_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left hxobj ha)
      (mul_le_mul_of_nonneg_left hyobj hb)

theorem box_mem_hypograph [Nonempty V] (G : SimpleGraph V)
    (u : V → V → ℝ) (t : ℝ)
    (hu : ∀ i j, |u i j| ≤ (1 : ℝ) / (Fintype.card V : ℝ) ^ 2)
    (ht : t ≤ 0) : (u,t) ∈ hypograph G := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  let c : ℝ := 1/n
  let δ : ℝ := 1/n^2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hscale : δ*n ≤ c := by
    apply le_of_eq
    dsimp [δ,c]
    field_simp
  let Z := edgePart G u
  let X : Matrix V V ℝ := c • 1 + Z
  have hbound (i j : V) : |Z i j| ≤ δ := by
    by_cases he : G.Adj i j
    · have ha := hu i j
      have hb := hu j i
      change |u i j| ≤ δ at ha
      change |u j i| ≤ δ at hb
      change |edgePart G u i j| ≤ δ
      simp only [edgePart, he, if_true, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hab := abs_add_le (u i j) (u j i)
      linarith
    · simpa [Z, edgePart, he] using hδ
  have hX : X.PosSemidef :=
    psd_diagonal_add_of_entry_bound hδ hscale (edgePart_hermitian G u) hbound
  refine ⟨X, hX, ?_, ?_, ht.trans (objective_nonneg hX)⟩
  · have hztr : Z.trace = 0 := by
      simp [Z, edgePart, Matrix.trace, G.irrefl]
    rw [show X = c • (1 : Matrix V V ℝ) + Z from rfl, Matrix.trace_add,
      Matrix.trace_smul, hztr, add_zero]
    simp [Matrix.trace, c, n, hn.ne', div_mul_cancel₀]
  · intro i j he
    simp [X, Z, edgePart, he, Matrix.one_apply, he.ne]

theorem zero_projection_bound (G : SimpleGraph V) {t : ℝ} :
    ((0 : V → V → ℝ),t) ∈ hypograph G → t ≤ theta G := by
  rintro ⟨X,hX,htr,hedge,ht⟩
  have hfeas : Feasible G X := ⟨hX,htr,fun i j h => by simpa using hedge i j h⟩
  exact ht.trans (objective_le_theta hfeas)

theorem exists_edge_support [Nonempty V] (G : SimpleGraph V) :
    ∃ f : StrongDual ℝ ((V → V → ℝ) × ℝ), 0 < f (0,1) ∧
      ∀ z ∈ hypograph G, f z ≤ f (0,theta G) := by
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
  have hbox : U ×ˢ Set.Iio (0 : ℝ) ⊆ hypograph G := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    exact box_mem_hypograph G u t (fun i j => (hu i j).le) ht.le
  have hint : (interior (hypograph G)).Nonempty := by
    refine ⟨(0,-1), interior_maximal hbox (hU.prod isOpen_Iio) ?_⟩
    exact ⟨h0, by norm_num⟩
  have hboundary : ((0 : V → V → ℝ),theta G) ∉ interior (hypograph G) := by
    intro h
    let L : ℝ → (V → V → ℝ) × ℝ := fun t => (0,t)
    have ho : IsOpen (L ⁻¹' interior (hypograph G)) :=
      isOpen_interior.preimage (by fun_prop)
    obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho (theta G) h
    have hball : theta G + ε/2 ∈ Metric.ball (theta G) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show theta G + ε/2 - theta G = ε/2 by ring,
        abs_of_pos (by linarith : 0 < ε/2)]
      linarith
    have hbad := zero_projection_bound G (interior_subset (hs hball))
    linarith
  obtain ⟨X,hX,hobj⟩ := exists_theta_maximizer G
  have hdown : ((0 : V → V → ℝ), theta G - 1) ∈ hypograph G := by
    refine ⟨X,hX.1,hX.2.1,?_,by linarith⟩
    intro i j he
    simp [hX.2.2 i j he]
  have hproj (x : V → V → ℝ) : ∃ a : ℝ, 0 < a ∧
      (a • x, (0 : ℝ)) ∈ hypograph G := by
    let L : ℝ → (V → V → ℝ) := fun a => a • x
    have ho : IsOpen (L ⁻¹' U) := hU.preimage (by fun_prop)
    have hzero : (0 : ℝ) ∈ L ⁻¹' U := by simpa [L] using h0
    obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp ho 0 hzero
    have hball : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε/2)]
      linarith
    have hu : (ε/2) • x ∈ U := hs hball
    exact ⟨ε/2, by linarith, box_mem_hypograph G _ _ (fun i j => (hu i j).le) le_rfl⟩
  exact support_positive_objective (hypograph_convex G) hint hboundary hdown hproj

end ThetaSDP
