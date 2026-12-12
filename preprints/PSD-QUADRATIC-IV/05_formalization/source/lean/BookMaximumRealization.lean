import BookDirectMatrix

/-! # Realizing any computed rational maximum as a book matrix

This bridge does not fix a tie-breaking rule. It reuses the same coordinate
and Gram construction for any rational maximum returned by a checked scan.
-/

namespace UnifiedPSD.BookMaximumRealization

open BookDirect BookGraphCoordinates BookGraphReduction BookRationalOracle
open BookPoisson DiagonalCouplingSupport RationalDiagonalMaximum GraphAllocation
open BookPairGraphMachine

def output {m : ℕ} {a b : Fin m → ℚ} {c : ℚ}
    (w : RationalMaximum (pad a) (pad b) c) : Output m where
  value := w.value
  z
    | none => w.couplingSquare
    | some (.inl i) => w.uSquares (Fin.natAdd 2 i)
    | some (.inr i) => w.vSquares (Fin.natAdd 2 i)

theorem output_correct {m : ℕ} (a b : Fin m → ℚ) (c : ℚ)
    (w : RationalMaximum (pad a) (pad b) c) :
    ∃ R : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
      SupportedCorrelation bookGraph R ∧
      (∀ edge,rawSquares R edge = ((output w).z edge : ℝ)) ∧
      bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c R = w.value ∧
      ∀ T : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
        SupportedCorrelation bookGraph T →
        bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c T ≤ w.value := by
  let e := bookCoordinateEquiv m
  let U : BookVertex (Fin m) → ℝ := fun v => w.u (e v)
  let V : BookVertex (Fin m) → ℝ := fun v => w.v (e v)
  have hU : normSq U = 1 := (normSq_equiv e w.u).trans w.u_unit
  have hV : normSq V = 1 := (normSq_equiv e w.v).trans w.v_unit
  have ha : (fun v => (pad a (e v) : ℝ)) = liftLeaf (fun i => (a i : ℝ)) := by
    rw [← cast_liftLeafRat a]
    funext v
    rw [pad_coordinate]
  have hb : (fun v => (pad b (e v) : ℝ)) = liftLeaf (fun i => (b i : ℝ)) := by
    rw [← cast_liftLeafRat b]
    funext v
    rw [pad_coordinate]
  refine ⟨coordinateMatrix U V,coordinateMatrix_supported U V hU hV,?_,?_,?_⟩
  · intro edge
    cases edge with
    | none =>
      change (coordinateMatrix U V firstHub secondHub)^2 = (w.couplingSquare : ℝ)
      rw [coordinateMatrix_hubs]
      have hc : coupling (fun _ => 1) U V = coupling (fun _ => 1) w.u w.v :=
        coupling_equiv e (fun _ => 1) w.u w.v
      have hh : (coupling (fun _ => 1) U V)^2 = (w.couplingSquare : ℝ) := by
        rw [hc,w.coupling_sq]
      simpa [coupling] using hh
    | some edge =>
      cases edge with
      | inl i =>
        change (coordinateMatrix U V firstHub (.inr i))^2 =
          (w.uSquares (Fin.natAdd 2 i) : ℝ)
        rw [coordinateMatrix_first_leaf]
        simpa only [U,e,leaf_coordinate] using w.u_sq (e (.inr i))
      | inr i =>
        change (coordinateMatrix U V secondHub (.inr i))^2 =
          (w.vSquares (Fin.natAdd 2 i) : ℝ)
        rw [coordinateMatrix_second_leaf]
        simpa only [V,e,leaf_coordinate] using w.v_sq (e (.inr i))
  · rw [coordinate_objective,← ha,← hb]
    exact (objective_equiv e (fun k => (pad a k : ℝ))
      (fun k => (pad b k : ℝ)) (fun _ => 1) c w.u w.v).trans w.attained
  · intro T hT
    obtain ⟨x,y,hx,hy,he⟩ := coordinates_preserve_objective
      (fun v => (a v : ℝ)) (fun v => (b v : ℝ)) c T hT
    rw [he,← ha,← hb]
    have h := objective_equiv e (fun k => (pad a k : ℝ))
      (fun k => (pad b k : ℝ)) (fun _ => 1) c
      (fun k => x (e.symm k)) (fun k => y (e.symm k))
    have heq : objective (fun v => (pad a (e v) : ℝ))
        (fun v => (pad b (e v) : ℝ)) (fun _ => 1) c x y =
        objective (fun k => (pad a k : ℝ)) (fun k => (pad b k : ℝ))
          (fun _ => 1) c (fun k => x (e.symm k)) (fun k => y (e.symm k)) := by
      simpa only [Equiv.symm_apply_apply] using h
    rw [heq]
    exact w.maximal _ _ ((normSq_equiv e.symm x).trans hx)
      ((normSq_equiv e.symm y).trans hy)

end UnifiedPSD.BookMaximumRealization
