import RationalEffectiveCut

/-! # A materialized rational elimination program

Every updated matrix and right-hand side are tabulated before the next
recursive step. This prevents the nested function representation from
recomputing all preceding elimination steps at every entry access. The
specification is the checked finite pivot solver. A binary running-time
bound is a separate statement; no such bound is inferred here.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalPivotTabulated

def readTable {I α : Type*} [DecidableEq I] [Inhabited α] (i : I) : List (I × α) → α
  | [] => default
  | (j, a) :: tail => if i = j then a else readTable i tail

theorem readTable_map_of_mem {I α : Type*} [DecidableEq I] [Inhabited α]
    (f : I → α) (s : List I) (i : I) (hi : i ∈ s) :
    readTable i (s.map fun j => (j, f j)) = f i := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    by_cases hij : i = j
    · subst j
      simp [readTable]
    · have his : i ∈ s := (List.mem_cons.mp hi).resolve_left hij
      simpa [readTable, hij] using ih his

def table {I α : Type*} [Fintype I] [LinearOrder I] [Inhabited α]
    (f : I → α) : I → α :=
  let data := ((Finset.univ : Finset I).sort (· ≤ ·)).map fun i => (i, f i)
  fun i => readTable i data

theorem table_eq {I α : Type*} [Fintype I] [LinearOrder I] [Inhabited α]
    (f : I → α) : table f = f := by
  funext i
  exact readTable_map_of_mem f _ i (by simp)

section Solver

open RationalPivotDescent
variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

def matrixTable (A : Matrix I J ℚ) : Matrix I J ℚ :=
  table (fun i => table (A i))

theorem matrixTable_eq (A : Matrix I J ℚ) : matrixTable A = A := by
  simp only [matrixTable, table_eq]
  rfl

def solveFuel : ℕ → Finset J → Matrix I J ℚ → (I → ℚ) → Option (J → ℚ)
  | 0, _, _, b => zeroResult b
  | fuel + 1, S, A, b =>
    if hS : S.Nonempty then
      let j := S.min' hS
      let P := pivotRows A j
      if hP : P.Nonempty then
        let i := P.min' hP
        (solveFuel fuel (S.erase j) (matrixTable (eliminate A i j))
          (table (eliminateRhs A b i j))).map
            (fun x => table (backSubstitute A b (S.erase j) i j x))
      else solveFuel fuel (S.erase j) A b
    else zeroResult b

theorem solveFuel_eq (fuel : ℕ) (S : Finset J) (A : Matrix I J ℚ) (b : I → ℚ) :
    solveFuel fuel S A b = RationalPivotDescent.solveFuel fuel S A b := by
  induction fuel generalizing S A b with
  | zero => rfl
  | succ fuel ih =>
    simp only [solveFuel, RationalPivotDescent.solveFuel, matrixTable_eq, table_eq, ih]

def solve (A : Matrix I J ℚ) (b : I → ℚ) : Option (J → ℚ) :=
  solveFuel (Fintype.card J) Finset.univ (matrixTable A) (table b)

theorem solve_eq (A : Matrix I J ℚ) (b : I → ℚ) :
    solve A b = RationalPivotDescent.solve A b := by
  simp only [solve, matrixTable_eq, table_eq, solveFuel_eq, RationalPivotDescent.solve]

theorem solve_sound (A : Matrix I J ℚ) (b : I → ℚ) (x : J → ℚ)
    (h : solve A b = some x) : ∀ i, ∑ j, A i j * x j = b i := by
  rw [solve_eq] at h
  exact RationalPivotDescent.solve_sound A b x h

theorem solve_complete_real (A : Matrix I J ℚ) (b : I → ℚ)
    (u : J → ℝ) (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = (b i : ℝ)) :
    ∃ x, solve A b = some x := by
  simp only [solve_eq]
  exact RationalPivotDescent.solve_complete_real A b u hu

end Solver

section Projection
variable {I H : Type*} [Fintype I] [LinearOrder I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def projectionMass (A : Matrix I I ℚ) (b : I → ℚ) : Option ℚ :=
  (solve A b).map (fun v => ∑ i, b i * v i)

theorem projectionMass_eq (A : Matrix I I ℚ) (b : I → ℚ) :
    projectionMass A b = RationalPivotDescent.projectionMass A b := by
  simp only [projectionMass, RationalPivotDescent.projectionMass, solve_eq]

theorem projectionMass_correct (U : I → H) (x : H)
    (A : Matrix I I ℚ) (b : I → ℚ)
    (hA : ∀ i j, inner ℝ (U j) (U i) = (A i j : ℝ))
    (hb : ∀ i, inner ℝ x (U i) = (b i : ℝ)) :
    ∃ a : ℚ, projectionMass A b = some a ∧ ‖GramSplit.cutProjection U x‖ ^ 2 = (a : ℝ) := by
  simp only [projectionMass_eq]
  exact RationalPivotDescent.projectionMass_correct U x A b hA hb

end Projection

section Cut
open RationalEffectiveCut
variable {V : Type*} [Fintype V] [LinearOrder V]

def cutMass (Q : Matrix V V ℚ) (c : V) (L : Finset V) : Option ℚ :=
  projectionMass (fun i j : {v : V // v ∈ L} => Q j.val i.val)
    (fun i => Q c i.val)

def split (Q : Matrix V V ℚ) (c : V) (L : Finset V) :
    Option (Matrix V V ℚ × Matrix V V ℚ) :=
  (cutMass Q c L).map (fun a =>
    (matrixTable (leftMatrix Q c L a), matrixTable (Q - leftMatrix Q c L a)))

theorem split_eq (Q : Matrix V V ℚ) (c : V) (L : Finset V) :
    split Q c L = RationalEffectiveCut.split Q c L := by
  have hc : cutMass Q c L = RationalEffectiveCut.cutMass Q c L :=
    projectionMass_eq (fun i j : {v : V // v ∈ L} => Q j.val i.val)
      (fun i => Q c i.val)
  have hf : (fun a : ℚ =>
      (matrixTable (leftMatrix Q c L a), matrixTable (Q - leftMatrix Q c L a))) =
      (fun a : ℚ => (leftMatrix Q c L a, Q - leftMatrix Q c L a)) := by
    funext a
    exact Prod.ext (matrixTable_eq _) (matrixTable_eq _)
  unfold split RationalEffectiveCut.split
  rw [hc, hf]

theorem split_correct (Q : Matrix V V ℚ) (hQ : (realMatrix Q).PosSemidef)
    (c : V) (L : Finset V) (hc : c ∉ L)
    (hcross : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → Q u v = 0) :
    ∃ A B : Matrix V V ℚ,
      split Q c L = some (A, B) ∧
      (realMatrix A).PosSemidef ∧ (realMatrix B).PosSemidef ∧
      Q = A + B ∧
      (∀ u v, u ≠ c → u ∉ L → A u v = 0) ∧
      (∀ u v, u ∈ L → B u v = 0) := by
  simp only [split_eq]
  exact RationalEffectiveCut.split_correct Q hQ c L hc hcross

end Cut

end UnifiedPSD.RationalPivotTabulated
