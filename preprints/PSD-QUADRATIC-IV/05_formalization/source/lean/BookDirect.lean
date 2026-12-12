import BookPairGraphMachine
import RationalPairSelection
import GraphRationalityRestriction
import GraphRationalityAllocation

/-! Direct executable book selector and masking. Its rational value and
squared-edge output are realized by one actual optimal PSD matrix. -/

open scoped BigOperators
namespace UnifiedPSD.BookDirect
open RationalPairSelection RationalDiagonalMaximum FiniteCoordinatePairs
open BookPairGraphMachine BookGraphCoordinates BookGraphReduction
open BookRationalOracle BookPoisson DiagonalCouplingSupport GraphAllocation

def pad {m : ℕ} (a : Fin m → ℚ) : Fin (2+m) → ℚ :=
  Fin.append (fun _ : Fin 2 => 0) a

def selectBook {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) : Option (Candidate (2+m)) :=
  selectPair (pad a) (pad b) c

def squares {m : ℕ} (k : Candidate (2+m)) : BookEdge (Fin m) → ℚ
  | none => k.data.dotsq
  | some (.inl i) => rationalPairLift k.first k.second k.data.u₁sq k.data.u₂sq (Fin.natAdd 2 i)
  | some (.inr i) => rationalPairLift k.first k.second k.data.v₁sq k.data.v₂sq (Fin.natAdd 2 i)

structure Output (m : ℕ) where
  value : ℚ
  z : BookEdge (Fin m) → ℚ

def solveBook {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) : Option (Output m) :=
  (selectBook a b c).map (fun k => ⟨k.data.value,squares k⟩)

theorem pad_coordinate {m : ℕ} (a : Fin m → ℚ) (v : BookVertex (Fin m)) :
    pad a (bookCoordinateEquiv m v) = liftLeafRat a v := by
  cases v with
  | inl v => simp [pad,bookCoordinateEquiv,liftLeafRat]
  | inr v => simp [pad,bookCoordinateEquiv,liftLeafRat]

theorem leaf_coordinate {m : ℕ} (i : Fin m) :
    bookCoordinateEquiv m (.inr i) = Fin.natAdd 2 i := by
  simp [bookCoordinateEquiv]

/-- The same computed rational record contains the value and every
squared edge of one actual optimal supported book correlation matrix. -/
theorem selectBook_realized {m : ℕ} (a b : Fin m → ℚ) (c : ℚ)
    (k : Candidate (2+m)) (hk : selectBook a b c = some k) :
    ∃ R : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
      SupportedCorrelation bookGraph R ∧
      (∀ edge,rawSquares R edge = (squares k edge : ℝ)) ∧
      bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c R = (k.data.value : ℝ) ∧
      ∀ T : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
        SupportedCorrelation bookGraph T →
        bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c T ≤ (k.data.value : ℝ) := by
  obtain ⟨w,hu,hv,hd,hval⟩ := selectPair_realized (pad a) (pad b) c (by omega) k hk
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
      change (coordinateMatrix U V firstHub secondHub)^2 = (k.data.dotsq : ℝ)
      rw [coordinateMatrix_hubs]
      have hc : coupling (fun _ => 1) U V = coupling (fun _ => 1) w.u w.v :=
        coupling_equiv e (fun _ => 1) w.u w.v
      have hh : (coupling (fun _ => 1) U V)^2 = (k.data.dotsq : ℝ) := by
        rw [hc,w.coupling_sq,hd]
      simpa [coupling] using hh
    | some edge =>
      cases edge with
      | inl i =>
        change (coordinateMatrix U V firstHub (.inr i))^2 =
          (rationalPairLift k.first k.second k.data.u₁sq k.data.u₂sq (Fin.natAdd 2 i) : ℝ)
        rw [coordinateMatrix_first_leaf]
        simpa only [U,e,leaf_coordinate,hu] using w.u_sq (e (.inr i))
      | inr i =>
        change (coordinateMatrix U V secondHub (.inr i))^2 =
          (rationalPairLift k.first k.second k.data.v₁sq k.data.v₂sq (Fin.natAdd 2 i) : ℝ)
        rw [coordinateMatrix_second_leaf]
        simpa only [V,e,leaf_coordinate,hv] using w.v_sq (e (.inr i))
  · rw [coordinate_objective,← ha,← hb]
    have h := objective_equiv e (fun k => (pad a k : ℝ))
      (fun k => (pad b k : ℝ)) (fun _ => 1) c w.u w.v
    simpa only [hval] using h.trans w.attained
  · intro T hT
    obtain ⟨x,y,hx,hy,he⟩ := coordinates_preserve_objective
      (fun v => (a v : ℝ)) (fun v => (b v : ℝ)) c T hT
    rw [he,← ha,← hb]
    have h := objective_equiv e (fun k => (pad a k : ℝ))
      (fun k => (pad b k : ℝ)) (fun _ => 1) c
      (fun k => x (e.symm k)) (fun k => y (e.symm k))
    have hnX := (normSq_equiv e.symm x).trans hx
    have hnY := (normSq_equiv e.symm y).trans hy
    have hbound := w.maximal _ _ hnX hnY
    have heq : objective (fun v => (pad a (e v) : ℝ))
        (fun v => (pad b (e v) : ℝ)) (fun _ => 1) c x y =
        objective (fun k => (pad a k : ℝ)) (fun k => (pad b k : ℝ))
          (fun _ => 1) c (fun k => x (e.symm k)) (fun k => y (e.symm k)) := by
      simpa only [Equiv.symm_apply_apply] using h
    rw [heq]
    simpa only [hval] using hbound

theorem solveBook_correct {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) :
    ∃ o : Output m, solveBook a b c = some o ∧
      ∃ R : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
        SupportedCorrelation bookGraph R ∧
        (∀ edge,rawSquares R edge = (o.z edge : ℝ)) ∧
        bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c R = (o.value : ℝ) ∧
        ∀ T : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
          SupportedCorrelation bookGraph T →
          bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c T ≤ (o.value : ℝ) := by
  obtain ⟨k,hk⟩ := selectPair_exists (pad a) (pad b) c (by omega)
  have hsel : selectBook a b c = some k := hk
  refine ⟨⟨k.data.value,squares k⟩,by simp [solveBook,hsel],?_⟩
  exact selectBook_realized a b c k hsel

/-- A total executable numerical interface; correctness proves the default
branch is unreachable. -/
def output {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) : Output m :=
  (solveBook a b c).getD ⟨0,fun _ => 0⟩

theorem output_correct {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) :
    ∃ R : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
      SupportedCorrelation bookGraph R ∧
      (∀ edge,rawSquares R edge = ((output a b c).z edge : ℝ)) ∧
      bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c R = ((output a b c).value : ℝ) ∧
      ∀ T : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
        SupportedCorrelation bookGraph T →
        bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c T ≤ ((output a b c).value : ℝ) := by
  obtain ⟨o,ho,hR⟩ := solveBook_correct a b c
  simpa only [output,ho,Option.getD_some] using hR

end UnifiedPSD.BookDirect

namespace UnifiedPSD.SelectedMask
open GraphAllocation GraphRationality GraphRationalityRestriction
open GraphBlockGraphs EdgeLawTransport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Zero extension of signed weights and correlation masking have exactly
the same support value. No sign restrictions on the weights. -/
theorem phi_mask_eq_zero_extension (S : Finset V)
    (w : (blockGraph G S).edgeSet → ℝ) :
    phi (blockGraph G S) w =
      phi G (extendByZero (subgraphEdgeEmbedding (blockGraph_le G S)) w) := by
  apply le_antisymm
  · obtain ⟨R,hR,he⟩ := phi_attained (blockGraph G S) w
    rw [← he,← objective_extendByZero G (blockGraph_le G S) w R]
    exact objective_le_phi G _ R (supported_global_of_block G S R hR)
  · obtain ⟨R,hR,he⟩ := phi_attained G (extendByZero
      (subgraphEdgeEmbedding (blockGraph_le G S)) w)
    rw [← he,objective_extendByZero G (blockGraph_le G S) w R,
      ← objective_mask_eq G S w R]
    exact objective_le_phi _ _ _ (correlationMask_supported G R hR S)

end UnifiedPSD.SelectedMask

