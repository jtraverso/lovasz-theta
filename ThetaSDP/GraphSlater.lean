module

public import ThetaSDP.MatrixSlater
public import ThetaSDP.QuantitativeEdge

/-! The original graph-constrained program as an application of general
Slater duality. Use all ordered pairs, including redundant zero rows and
both orientations of each edge; no basis of independent constraints is
needed in the graph application. -/

@[expose] public section

noncomputable section
open Matrix Finset Set
open scoped BigOperators Matrix.Norms.Elementwise

namespace ThetaSDP

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def entryRow (i j : V) : Matrix V V ℝ :=
  fun a b => if a=i ∧ b=j then 1 else 0

theorem entryRow_pairing (i j : V) (X : Matrix V V ℝ) :
    pairing (entryRow i j) X = X i j := by
  classical
  unfold pairing
  calc
    (∑ a : V, ∑ b : V, entryRow i j a b * X a b) =
        ∑ a : V, if a=i then X a j else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a=i
      · simp [entryRow,ha]
      · simp [entryRow,ha]
    _ = _ := by simp

/-- None encodes trace; the other rows encode symmetric edge entries.
Both orientations and all zero rows are deliberately retained. -/
def graphEqualityRow (G : SimpleGraph V) : Option (V × V) → Matrix V V ℝ
  | none => 1
  | some (i,j) => if G.Adj i j then
      (1/2 : ℝ) • (entryRow i j + entryRow j i) else 0

def graphEqualityRhs : Option (V × V) → ℝ
  | none => 1
  | some _ => 0

theorem graphEqualityRow_hermitian (G : SimpleGraph V) (r : Option (V × V)) :
    (graphEqualityRow G r).IsHermitian := by
  classical
  rcases r with _ | ⟨i,j⟩
  · exact Matrix.isHermitian_one
  · apply Matrix.IsHermitian.ext
    intro a b
    rw [star_trivial]
    by_cases he : G.Adj i j
    · simp only [graphEqualityRow,he,if_true,Matrix.smul_apply,smul_eq_mul,
        Matrix.add_apply]
      have h₁ : entryRow i j b a = entryRow j i a b := by
        simp [entryRow,and_comm]
      have h₂ : entryRow j i b a = entryRow i j a b := by
        simp [entryRow,and_comm]
      rw [h₁,h₂,add_comm]
    · simp [graphEqualityRow,he]

theorem graphEqualityRow_pairing (G : SimpleGraph V) (X : symmetricSpace V)
    (i j : V) :
    pairing (graphEqualityRow G (some (i,j))) (X : Matrix V V ℝ) =
      if G.Adj i j then (X : Matrix V V ℝ) i j else 0 := by
  classical
  by_cases he : G.Adj i j
  · simp only [graphEqualityRow,he,if_true,pairing_smul_left,pairing_add_left,
      entryRow_pairing]
    have hsym : (X : Matrix V V ℝ) j i = (X : Matrix V V ℝ) i j := X.property j i
    rw [hsym]
    ring
  · simp [graphEqualityRow,he,pairing]

theorem graphEqualities_iff (G : SimpleGraph V) (X : symmetricSpace V) :
    matrixEqualities (graphEqualityRow G) X = (graphEqualityRhs : Option (V×V) → ℝ) ↔
      (X : Matrix V V ℝ).trace = 1 ∧
        ∀ i j, G.Adj i j → (X : Matrix V V ℝ) i j = 0 := by
  classical
  constructor
  · intro h
    have ht := congrFun h none
    change pairing (1 : Matrix V V ℝ) (X : Matrix V V ℝ) = 1 at ht
    refine ⟨by rwa [pairing_one_left] at ht,?_⟩
    intro i j he
    have hh := congrFun h (some (i,j))
    change pairing (graphEqualityRow G (some (i,j))) (X : Matrix V V ℝ) = 0 at hh
    simpa [graphEqualityRow_pairing,he] using hh
  · rintro ⟨ht,hedge⟩
    funext r
    rcases r with _ | ⟨i,j⟩
    · change pairing (1 : Matrix V V ℝ) (X : Matrix V V ℝ) = 1
      rw [pairing_one_left,ht]
    · change pairing (graphEqualityRow G (some (i,j))) (X : Matrix V V ℝ) = 0
      rw [graphEqualityRow_pairing]
      by_cases he : G.Adj i j <;> simp [he,hedge]

theorem graphEqualityRow_supported (G : SimpleGraph V) (e : V×V)
    (i j : V) (h : ¬ G.Adj i j) : graphEqualityRow G (some e) i j = 0 := by
  classical
  rcases e with ⟨a,b⟩
  by_cases he : G.Adj a b
  · have h₁ : ¬ (i=a ∧ j=b) := by
      rintro ⟨rfl,rfl⟩
      exact h he
    have h₂ : ¬ (i=b ∧ j=a) := by
      rintro ⟨rfl,rfl⟩
      exact h he.symm
    simp [graphEqualityRow,he,entryRow,h₁,h₂]
  · simp [graphEqualityRow,he]

theorem graph_symmetric_feasible_isCompact (G : SimpleGraph V) :
    IsCompact {X : symmetricSpace V | X ∈ symmetricPSD V ∧
      matrixEqualities (graphEqualityRow G) X = graphEqualityRhs} := by
  classical
  let F : Set (symmetricSpace V) :=
    {X | X ∈ symmetricPSD V ∧ matrixEqualities (graphEqualityRow G) X = graphEqualityRhs}
  have heq : F = (fun X : symmetricSpace V => (X : Matrix V V ℝ)) ⁻¹' feasibleSet G := by
    ext X
    change ((X : Matrix V V ℝ).PosSemidef ∧
      matrixEqualities (graphEqualityRow G) X = graphEqualityRhs) ↔ Feasible G (X : Matrix V V ℝ)
    rw [graphEqualities_iff]
    rfl
  have hclosed : IsClosed F := by
    rw [heq]
    exact (feasible_isClosed G).preimage continuous_subtype_val
  apply (isCompact_closedBall (0 : symmetricSpace V) 1).of_isClosed_subset hclosed
  intro X hX
  have hfeas : Feasible G (X : Matrix V V ℝ) := by
    change X ∈ F at hX
    rw [heq] at hX
    exact hX
  rw [Metric.mem_closedBall,dist_zero_right]
  change ‖(X : Matrix V V ℝ)‖ ≤ 1
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (entry_mem_Icc hfeas.1 hfeas.2.1 i j)

/-- A second proof of the general graph-objective theorem, obtained by
instantiating abstract Slater with a deliberately redundant equality map. -/
theorem graph_dual_via_slater (C : Matrix V V ℝ) (hC : C.IsHermitian)
    (G : SimpleGraph V) :
    ∃ X : Matrix V V ℝ, Feasible G X ∧ pairing C X = matrixOpt C G ∧
      ∃ Y : Matrix V V ℝ, (∀ i j, ¬ G.Adj i j → Y i j = 0) ∧
        (matrixOpt C G • (1 : Matrix V V ℝ) - C + Y).PosSemidef := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  let R : Matrix V V ℝ := n⁻¹ • 1
  have hR : R.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hn)
  let X0 : symmetricSpace V := ⟨R,(mem_symmetricSpace_iff R).mpr hR.isHermitian⟩
  have hb : matrixEqualities (graphEqualityRow G) X0 = graphEqualityRhs := by
    apply (graphEqualities_iff G X0).mpr
    refine ⟨?_,?_⟩
    · change R.trace = 1
      simp [R,Matrix.trace,n,hn.ne']
    · intro i j he
      change R i j = 0
      simp [R,Matrix.one_apply,he.ne]
  obtain ⟨X,hX,hAX,y,hdual,hvalue⟩ :=
    attained_matrix_slater C hC (graphEqualityRow G) (graphEqualityRow_hermitian G)
      graphEqualityRhs X0 hR hb (graph_symmetric_feasible_isCompact G)
  let t := y none
  let Y : Matrix V V ℝ := ∑ e : V×V, y (some e) • graphEqualityRow G (some e)
  have hsum : matrixAdjoint (graphEqualityRow G) y = t • (1 : Matrix V V ℝ) + Y := by
    simp [matrixAdjoint,Fintype.sum_option,graphEqualityRow,t,Y]
  have hPSD : (t • (1 : Matrix V V ℝ) - C + Y).PosSemidef := by
    rw [hsum] at hdual
    convert hdual using 1 <;> abel
  have hY (i j : V) (he : ¬ G.Adj i j) : Y i j = 0 := by
    simp only [Y,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro e _
    rw [graphEqualityRow_supported G e i j he,mul_zero]
  have ht : t = pairing C X := by
    simpa [Fintype.sum_option,graphEqualityRhs,t] using hvalue
  have hfeas : Feasible G (X : Matrix V V ℝ) :=
    ⟨hX,(graphEqualities_iff G X).mp hAX⟩
  have hop : t = matrixOpt C G := by
    apply le_antisymm
    · rw [ht]
      exact pairing_le_matrixOpt hfeas
    · exact matrixOpt_le_of_dual_certificate C G hY hPSD
  refine ⟨X,hfeas,ht.symm.trans hop,Y,hY,?_⟩
  rwa [hop] at hPSD

end ThetaSDP
