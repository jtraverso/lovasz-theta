import BookPairGlobalMachine
import BookRationalOracle
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The binary book oracle returns a raw supported-PSD optimizer

A fixed coordinate encoding transfers the output of the verified pair scan
to the actual book matrix domain. Only the numerical squared-edge vector
is returned; the real matrix is its proved feasible realization.
-/

open scoped BigOperators

namespace UnifiedPSD.BookPairGraphMachine

open BeyondBethe Complexity BookPairBinaryMachine BookPairSelectionCorrectness
  BookPairGlobalMachine BookGraphCoordinates BookGraphReduction BookRationalOracle
  BookPoisson DiagonalCouplingSupport RationalDiagonalMaximum GraphAllocation

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

theorem normSq_equiv (e : I ≃ J) (u : J → ℝ) :
    normSq (fun i => u (e i)) = normSq u := e.sum_comp (fun j => (u j) ^ 2)

theorem coupling_equiv (e : I ≃ J) (d u v : J → ℝ) :
    coupling (fun i => d (e i)) (fun i => u (e i)) (fun i => v (e i)) = coupling d u v :=
  e.sum_comp (fun j => d j * u j * v j)

theorem objective_equiv (e : I ≃ J) (a b d : J → ℝ) (c : ℝ) (u v : J → ℝ) :
    objective (fun i => a (e i)) (fun i => b (e i)) (fun i => d (e i)) c
      (fun i => u (e i)) (fun i => v (e i)) = objective a b d c u v := by
  unfold objective diagonalValue coupling
  rw [e.sum_comp (fun j => a j * (u j) ^ 2),
    e.sum_comp (fun j => b j * (v j) ^ 2), e.sum_comp (fun j => d j * u j * v j)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def squaredOutput {qs : List BookPairBinaryMachine.Coeff}
    (e : BookVertex ι ≃ Fin qs.length) (i j : Fin qs.length) (p : Record) : BookEdge ι → ℚ
  | none => p.data.dotsq
  | some (.inl v) => rationalPairLift i j p.data.u₁sq p.data.u₂sq (e (.inr v))
  | some (.inr v) => rationalPairLift i j p.data.v₁sq p.data.v₂sq (e (.inr v))

def RealizesBookOutput (a b : ι → ℚ) (c : ℚ) (qs : List BookPairBinaryMachine.Coeff)
    (e : BookVertex ι ≃ Fin qs.length) (i j : Fin qs.length) (p : Record) : Prop :=
  ∃ R : Matrix (BookVertex ι) (BookVertex ι) ℝ,
    SupportedCorrelation bookGraph R ∧
    (∀ edge, rawSquares R edge = (squaredOutput e i j p edge : ℝ)) ∧
    bookObjective (fun v => (a v : ℝ)) (fun v => (b v : ℝ)) c R = (p.data.value : ℝ) ∧
    ∀ T : Matrix (BookVertex ι) (BookVertex ι) ℝ, SupportedCorrelation bookGraph T →
      bookObjective (fun v => (a v : ℝ)) (fun v => (b v : ℝ)) c T ≤ (p.data.value : ℝ)

/-- Any correct finite encoding produces an actual raw-image optimizer,
with no matrix/Gram solution or chosen maximizing pair among the premises. -/
theorem bookProgram_graph_realized (a b : ι → ℚ) (c : ℚ)
    (qs : List BookPairBinaryMachine.Coeff) (e : BookVertex ι ≃ Fin qs.length)
    (hA : ∀ v, firstWeights qs (e v) = liftLeafRat a v)
    (hB : ∀ v, secondWeights qs (e v) = liftLeafRat b v) :
    ∃ p : Record, ∃ i j : Fin qs.length,
      bookProgram (pair (rationalEntryBinaryCode c) (coeffListCode qs)) =
        recordCode p.first p.second p.data ∧
      i < j ∧ i.val = qs.length - p.first.length ∧ j.val = qs.length - p.second.length ∧
      RealizesBookOutput a b c qs e i j p := by
  have hcard : 2 + Fintype.card ι = qs.length := by
    simpa [BookVertex] using Fintype.card_congr e
  have hqs : 2 ≤ qs.length := by omega
  obtain ⟨p, i, j, w, hcode, hij, hi, hj, huw, hvw, hdw, hval⟩ :=
    bookProgram_realized c qs hqs
  let U : BookVertex ι → ℝ := fun v => w.u (e v)
  let W : BookVertex ι → ℝ := fun v => w.v (e v)
  have hU : normSq U = 1 := (normSq_equiv e w.u).trans w.u_unit
  have hW : normSq W = 1 := (normSq_equiv e w.v).trans w.v_unit
  have hAc : (fun v => (firstWeights qs (e v) : ℝ)) = liftLeaf (fun v => (a v : ℝ)) := by
    rw [← cast_liftLeafRat a]
    funext v
    rw [hA]
  have hBc : (fun v => (secondWeights qs (e v) : ℝ)) = liftLeaf (fun v => (b v : ℝ)) := by
    rw [← cast_liftLeafRat b]
    funext v
    rw [hB]
  refine ⟨p, i, j, hcode, hij, hi, hj, coordinateMatrix U W,
    coordinateMatrix_supported U W hU hW, ?_, ?_, ?_⟩
  · intro edge
    cases edge with
    | none =>
      change (coordinateMatrix U W firstHub secondHub) ^ 2 = (p.data.dotsq : ℝ)
      rw [coordinateMatrix_hubs]
      have hc : coupling (fun _ => 1) U W = coupling (fun _ => 1) w.u w.v :=
        coupling_equiv e (fun _ => 1) w.u w.v
      have hh : (coupling (fun _ => 1) U W) ^ 2 = (p.data.dotsq : ℝ) := by
        rw [hc, w.coupling_sq, hdw]
      simpa [coupling] using hh
    | some edge =>
      cases edge with
      | inl v =>
        change (coordinateMatrix U W firstHub (.inr v)) ^ 2 =
          (rationalPairLift i j p.data.u₁sq p.data.u₂sq (e (.inr v)) : ℝ)
        rw [coordinateMatrix_first_leaf]
        simpa only [U, huw] using w.u_sq (e (.inr v))
      | inr v =>
        change (coordinateMatrix U W secondHub (.inr v)) ^ 2 =
          (rationalPairLift i j p.data.v₁sq p.data.v₂sq (e (.inr v)) : ℝ)
        rw [coordinateMatrix_second_leaf]
        simpa only [W, hvw] using w.v_sq (e (.inr v))
  · rw [coordinate_objective, ← hAc, ← hBc]
    have h := objective_equiv e (fun k => (firstWeights qs k : ℝ))
      (fun k => (secondWeights qs k : ℝ)) (fun _ => 1) c w.u w.v
    simpa only [hval] using h.trans w.attained
  · intro T hT
    obtain ⟨x, y, hx, hy, he⟩ := coordinates_preserve_objective
      (fun v => (a v : ℝ)) (fun v => (b v : ℝ)) c T hT
    rw [he, ← hAc, ← hBc]
    have h := objective_equiv e (fun k => (firstWeights qs k : ℝ))
      (fun k => (secondWeights qs k : ℝ)) (fun _ => 1) c
      (fun k => x (e.symm k)) (fun k => y (e.symm k))
    have hnX := (normSq_equiv e.symm x).trans hx
    have hnY := (normSq_equiv e.symm y).trans hy
    have hbound := w.maximal _ _ hnX hnY
    have heq : objective (fun v => (firstWeights qs (e v) : ℝ))
        (fun v => (secondWeights qs (e v) : ℝ)) (fun _ => 1) c x y =
        objective (fun k => (firstWeights qs k : ℝ)) (fun k => (secondWeights qs k : ℝ))
          (fun _ => 1) c (fun k => x (e.symm k)) (fun k => y (e.symm k)) := by
      simpa only [Equiv.symm_apply_apply] using h
    rw [heq]
    simpa only [hval] using hbound

/-- Explicit ordering: the two hub coordinates, followed by the leaves. -/
def bookCoordinateEquiv (m : ℕ) : BookVertex (Fin m) ≃ Fin (2 + m) :=
  (Equiv.sumCongr finTwoEquiv.symm (Equiv.refl (Fin m))).trans finSumFinEquiv

def bookCoefficients {m : ℕ} (a b : Fin m → ℚ) : List BookPairBinaryMachine.Coeff :=
  List.ofFn (fun k : Fin (2 + m) =>
    (liftLeafRat a ((bookCoordinateEquiv m).symm k),
     liftLeafRat b ((bookCoordinateEquiv m).symm k)))

def encodedEquiv {m : ℕ} (a b : Fin m → ℚ) :
    BookVertex (Fin m) ≃ Fin (bookCoefficients a b).length :=
  (bookCoordinateEquiv m).trans (finCongr (by simp [bookCoefficients]))

theorem encoded_first {m : ℕ} (a b : Fin m → ℚ) (v : BookVertex (Fin m)) :
    firstWeights (bookCoefficients a b) (encodedEquiv a b v) = liftLeafRat a v := by
  simp [firstWeights, bookCoefficients, encodedEquiv]
  change liftLeafRat a ((bookCoordinateEquiv m).symm (bookCoordinateEquiv m v)) = liftLeafRat a v
  rw [Equiv.symm_apply_apply]

theorem encoded_second {m : ℕ} (a b : Fin m → ℚ) (v : BookVertex (Fin m)) :
    secondWeights (bookCoefficients a b) (encodedEquiv a b v) = liftLeafRat b v := by
  simp [secondWeights, bookCoefficients, encodedEquiv]
  change liftLeafRat b ((bookCoordinateEquiv m).symm (bookCoordinateEquiv m v)) = liftLeafRat b v
  rw [Equiv.symm_apply_apply]

/-- Actual book input: no encoding correctness, optimizer, rational
reconstruction or complexity oracle is assumed. The function in FP is the
same binary program whose output describes the feasible PSD optimizer. -/
theorem bookProgram_graph_polytime : bookProgram ∈ FP ∧
    ∀ (m : ℕ) (a b : Fin m → ℚ) (c : ℚ),
      ∃ p : Record, ∃ i j : Fin (bookCoefficients a b).length,
        bookProgram (pair (rationalEntryBinaryCode c) (coeffListCode (bookCoefficients a b))) =
          recordCode p.first p.second p.data ∧
        i < j ∧ i.val = (bookCoefficients a b).length - p.first.length ∧
        j.val = (bookCoefficients a b).length - p.second.length ∧
        RealizesBookOutput a b c (bookCoefficients a b) (encodedEquiv a b) i j p := by
  refine ⟨bookProgram_mem_FP, ?_⟩
  intro m a b c
  exact bookProgram_graph_realized a b c _ (encodedEquiv a b)
    (encoded_first a b) (encoded_second a b)

end
end UnifiedPSD.BookPairGraphMachine
