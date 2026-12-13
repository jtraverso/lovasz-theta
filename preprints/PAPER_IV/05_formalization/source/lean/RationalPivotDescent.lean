import RationalLinearDescent
import RationalGramProjection

/-!
Finite rational pivot elimination, with soundness and completeness for
rectangular, singular, and empty rational systems.
The real-to-rational descent is used only in the completeness proof,
never by the executable solver.
-/
open scoped BigOperators
namespace UnifiedPSD.RationalPivotDescent

section Solver
variable {I J : Type*} [Fintype I] [LinearOrder I] [LinearOrder J]

def rowSum (A : Matrix I J ℚ) (S : Finset J) (i : I) (x : J → ℚ) : ℚ :=
  ∑ j ∈ S, A i j * x j

def Solves (A : Matrix I J ℚ) (b : I → ℚ) (S : Finset J) (x : J → ℚ) : Prop :=
  ∀ i, rowSum A S i x = b i

def pivotRows (A : Matrix I J ℚ) (j : J) : Finset I :=
  Finset.univ.filter (fun i => A i j ≠ 0)

def eliminate (A : Matrix I J ℚ) (i : I) (j : J) : Matrix I J ℚ :=
  fun k l => A k l - (A k j / A i j) * A i l

def eliminateRhs (A : Matrix I J ℚ) (b : I → ℚ) (i : I) (j : J) : I → ℚ :=
  fun k => b k - (A k j / A i j) * b i

def backSubstitute (A : Matrix I J ℚ) (b : I → ℚ)
    (T : Finset J) (i : I) (j : J) (x : J → ℚ) : J → ℚ :=
  fun l => if l = j then (b i - rowSum A T i x) / A i j else x l

def zeroResult (b : I → ℚ) : Option (J → ℚ) :=
  if ∀ i, b i = 0 then some (fun _ => 0) else none

/-- The recursion is on fuel; the public entry point uses exactly the
number of columns. Rows are retained, including the resulting zero row. -/
def solveFuel : ℕ → Finset J → Matrix I J ℚ → (I → ℚ) → Option (J → ℚ)
  | 0, _, _, b => zeroResult b
  | fuel + 1, S, A, b =>
    if hS : S.Nonempty then
      let j := S.min' hS
      let P := pivotRows A j
      if hP : P.Nonempty then
        let i := P.min' hP
        (solveFuel fuel (S.erase j) (eliminate A i j) (eliminateRhs A b i j)).map
          (backSubstitute A b (S.erase j) i j)
      else solveFuel fuel (S.erase j) A b
    else zeroResult b

omit [Fintype I] [LinearOrder I] in
theorem rowSum_split (A : Matrix I J ℚ) (S : Finset J) (j : J)
    (hj : j ∈ S) (k : I) (x : J → ℚ) :
    rowSum A S k x = rowSum A (S.erase j) k x + A k j * x j := by
  unfold rowSum
  exact (Finset.sum_erase_add S (fun l => A k l * x l) hj).symm

omit [Fintype I] [LinearOrder I] [LinearOrder J] in
theorem eliminated_row (A : Matrix I J ℚ) (i k : I) (j : J)
    (T : Finset J) (x : J → ℚ) :
    rowSum (eliminate A i j) T k x =
      rowSum A T k x - (A k j / A i j) * rowSum A T i x := by
  unfold rowSum
  calc
    _ = ∑ l ∈ T, (A k l * x l - (A k j / A i j) * (A i l * x l)) := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [eliminate]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]

omit [Fintype I] [LinearOrder I] in
theorem backSubstitute_erase (A : Matrix I J ℚ) (b : I → ℚ)
    (S : Finset J) (i k : I) (j : J) (x : J → ℚ) :
    rowSum A (S.erase j) k (backSubstitute A b (S.erase j) i j x) =
      rowSum A (S.erase j) k x := by
  unfold rowSum
  apply Finset.sum_congr rfl
  intro l hl
  simp [backSubstitute, (Finset.mem_erase.mp hl).1]

omit [Fintype I] [LinearOrder I] in
/-- Every solution of the reduced system extends to an original solution. -/
theorem extend_solves (A : Matrix I J ℚ) (b : I → ℚ)
    (S : Finset J) (i : I) (j : J) (hj : j ∈ S) (x : J → ℚ)
    (hx : Solves (eliminate A i j) (eliminateRhs A b i j) (S.erase j) x) :
    Solves A b S (backSubstitute A b (S.erase j) i j x) := by
  intro k
  have h := hx k
  rw [eliminated_row] at h
  rw [rowSum_split A S j hj, backSubstitute_erase]
  simp only [backSubstitute, ↓reduceIte]
  calc
    _ = (rowSum A (S.erase j) k x -
        (A k j / A i j) * rowSum A (S.erase j) i x) +
        (A k j / A i j) * b i := by ring
    _ = b k := by rw [h]; unfold eliminateRhs; ring

omit [Fintype I] [LinearOrder I] in
/-- Every original solution restricts to a solution of the reduced system. -/
theorem restrict_solves (A : Matrix I J ℚ) (b : I → ℚ)
    (S : Finset J) (i : I) (j : J) (hj : j ∈ S) (hp : A i j ≠ 0)
    (x : J → ℚ) (hx : Solves A b S x) :
    Solves (eliminate A i j) (eliminateRhs A b i j) (S.erase j) x := by
  intro k
  have hk := hx k
  have hi := hx i
  rw [rowSum_split A S j hj] at hk hi
  have hc : (A k j / A i j) * A i j = A k j := by field_simp
  rw [eliminated_row]
  calc
    _ = (rowSum A (S.erase j) k x + A k j * x j) -
        (A k j / A i j) * (rowSum A (S.erase j) i x + A i j * x j) := by
      rw [mul_add, ← mul_assoc (A k j / A i j) (A i j) (x j), hc]
      ring
    _ = eliminateRhs A b i j k := by rw [hk, hi]; rfl

omit [Fintype I] [LinearOrder I] in
theorem zero_column_iff (A : Matrix I J ℚ) (b : I → ℚ)
    (S : Finset J) (j : J) (hj : j ∈ S) (hz : ∀ i, A i j = 0)
    (x : J → ℚ) : Solves A b S x ↔ Solves A b (S.erase j) x := by
  have h (i : I) : rowSum A S i x = rowSum A (S.erase j) i x := by
    rw [rowSum_split A S j hj, hz i, zero_mul, add_zero]
  constructor <;> intro hx i
  · rw [← h i]; exact hx i
  · rw [h i]; exact hx i

omit [LinearOrder I] [LinearOrder J] in
theorem no_pivot_zero (A : Matrix I J ℚ) (j : J)
    (h : ¬ (pivotRows A j).Nonempty) : ∀ i, A i j = 0 := by
  intro i
  by_contra hi
  exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

omit [LinearOrder I] [LinearOrder J] in
theorem zeroResult_sound (A : Matrix I J ℚ) (b : I → ℚ)
    (S : Finset J) (x : J → ℚ) (h : zeroResult b = some x) :
    Solves A b S x := by
  unfold zeroResult at h
  split_ifs at h with hb
  · have he : (fun _ : J => (0 : ℚ)) = x := Option.some.inj h
    subst x
    intro i
    simp [rowSum, hb i]

omit [LinearOrder I] [LinearOrder J] in
theorem zeroResult_complete (A : Matrix I J ℚ) (b : I → ℚ)
    (h : ∃ x : J → ℚ, Solves A b ∅ x) :
    ∃ x : J → ℚ, zeroResult b = some x := by
  obtain ⟨x, hx⟩ := h
  have hb : ∀ i, b i = 0 := by
    intro i
    simpa [rowSum] using (hx i).symm
  exact ⟨fun _ => 0, by simp [zeroResult, hb]⟩

/-- Inductive specification: success is sound, and a consistent
finite system succeeds within the number of active columns. -/
theorem solveFuel_spec (fuel : ℕ) (S : Finset J) (A : Matrix I J ℚ)
    (b : I → ℚ) (hsize : S.card ≤ fuel) :
    (∀ x, solveFuel fuel S A b = some x → Solves A b S x) ∧
    ((∃ x, Solves A b S x) → ∃ x, solveFuel fuel S A b = some x) := by
  induction fuel generalizing S A b with
  | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst S
      exact ⟨fun x hx => zeroResult_sound A b ∅ x hx,
        zeroResult_complete A b⟩
  | succ fuel ih =>
      by_cases hS : S.Nonempty
      · let j := S.min' hS
        have hj : j ∈ S := Finset.min'_mem S hS
        have hT : (S.erase j).card ≤ fuel := by
          rw [Finset.card_erase_of_mem hj]
          omega
        let P := pivotRows A j
        by_cases hP : P.Nonempty
        · let i := P.min' hP
          have hi : i ∈ pivotRows A j := Finset.min'_mem P hP
          have hp : A i j ≠ 0 := (Finset.mem_filter.mp hi).2
          have hr :
              solveFuel (fuel + 1) S A b =
              (solveFuel fuel (S.erase j) (eliminate A i j)
                (eliminateRhs A b i j)).map (backSubstitute A b (S.erase j) i j) := by
            simp only [solveFuel, dite_eq_left hS]
            change (if h : P.Nonempty then
              (solveFuel fuel (S.erase j) (eliminate A (P.min' h) j)
                (eliminateRhs A b (P.min' h) j)).map
                  (backSubstitute A b (S.erase j) (P.min' h) j)
              else solveFuel fuel (S.erase j) A b) = _
            rw [dite_eq_left hP]
          obtain ⟨hs, hc⟩ := ih (S.erase j) (eliminate A i j) (eliminateRhs A b i j) hT
          constructor
          · intro x hx
            rw [hr] at hx
            cases he : solveFuel fuel (S.erase j) (eliminate A i j) (eliminateRhs A b i j) with
            | none => simp [he] at hx
            | some y =>
                rw [he, Option.map_some] at hx
                have hxy := Option.some.inj hx
                rw [← hxy]
                exact extend_solves A b S i j hj y (hs y he)
          · rintro ⟨x, hx⟩
            obtain ⟨y, hy⟩ := hc ⟨x, restrict_solves A b S i j hj hp x hx⟩
            exact ⟨backSubstitute A b (S.erase j) i j y, by rw [hr, hy, Option.map_some]⟩
        · have hz := no_pivot_zero A j hP
          have hr : solveFuel (fuel + 1) S A b = solveFuel fuel (S.erase j) A b := by
            simp only [solveFuel, dite_eq_left hS]
            change (if h : P.Nonempty then
              (solveFuel fuel (S.erase j) (eliminate A (P.min' h) j)
                (eliminateRhs A b (P.min' h) j)).map
                  (backSubstitute A b (S.erase j) (P.min' h) j)
              else solveFuel fuel (S.erase j) A b) = _
            rw [dite_eq_right hP]
          obtain ⟨hs, hc⟩ := ih (S.erase j) A b hT
          constructor
          · intro x hx
            rw [hr] at hx
            exact (zero_column_iff A b S j hj hz x).mpr (hs x hx)
          · rintro ⟨x, hx⟩
            obtain ⟨y, hy⟩ := hc ⟨x, (zero_column_iff A b S j hj hz x).mp hx⟩
            exact ⟨y, hr.trans hy⟩
      · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        have hr : solveFuel (fuel + 1) S A b = zeroResult b := by
          simp only [solveFuel, dite_eq_right hS]
        constructor
        · intro x hx
          exact zeroResult_sound A b S x (hr.symm.trans hx)
        · intro hx
          rw [he] at hx
          obtain ⟨x, hx⟩ := zeroResult_complete A b hx
          exact ⟨x, hr.trans hx⟩

variable [Fintype J]

def solve (A : Matrix I J ℚ) (b : I → ℚ) : Option (J → ℚ) :=
  solveFuel (Fintype.card J) Finset.univ A b

theorem solve_sound (A : Matrix I J ℚ) (b : I → ℚ) (x : J → ℚ)
    (h : solve A b = some x) : ∀ i, ∑ j, A i j * x j = b i := by
  have hs := (solveFuel_spec (Fintype.card J) Finset.univ A b (by simp)).1 x h
  exact hs

theorem solve_complete_real (A : Matrix I J ℚ) (b : I → ℚ)
    (u : J → ℝ) (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = (b i : ℝ)) :
    ∃ x, solve A b = some x := by
  obtain ⟨v, hv⟩ := RationalLinearDescent.exists_rational_solution A b u hu
  exact (solveFuel_spec (Fintype.card J) Finset.univ A b (by simp)).2 ⟨v, hv⟩

end Solver

section Projection
open GramSplit
variable {I H : Type*} [Fintype I] [LinearOrder I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [LinearOrder I] in
/-- Any exact rational solution of the normal equations determines the
Gram projection and its mass. The numerical output does not use a real
basis or the noncomputable retraction. -/
theorem projection_from_solution (U : I → H) (x : H)
    (A : Matrix I I ℚ) (b v : I → ℚ)
    (hA : ∀ i j, inner ℝ (U j) (U i) = (A i j : ℝ))
    (hb : ∀ i, inner ℝ x (U i) = (b i : ℝ))
    (hv : ∀ i, ∑ j, A i j * v j = b i) :
    cutProjection U x = ∑ i, (v i : ℝ) • U i ∧
    ‖cutProjection U x‖ ^ 2 = ((∑ i, b i * v i : ℚ) : ℝ) := by
  let p : H := ∑ i, (v i : ℝ) • U i
  have hp : p ∈ familySpan U :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun i => (v i : ℝ), rfl⟩
  have hpinner : ∀ i, inner ℝ p (U i) = (b i : ℝ) := by
    intro i
    calc
      inner ℝ p (U i) = ∑ j, (A i j : ℝ) * (v j : ℝ) := by
        simp [p, sum_inner, real_inner_smul_left, hA, mul_comm]
      _ = (b i : ℝ) := by exact_mod_cast hv i
  have heq : cutProjection U x = p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp
    intro w hw
    rw [real_inner_comm]
    apply inner_eq_zero_of_mem_familySpan U (x - p) _ hw
    intro i
    rw [real_inner_comm, inner_sub_left, hb i, hpinner i, sub_self]
  refine ⟨heq, ?_⟩
  calc
    ‖cutProjection U x‖ ^ 2 = inner ℝ p p := by
      rw [heq, real_inner_self_eq_norm_sq]
    _ = ∑ i, (v i : ℝ) * (b i : ℝ) := by
      change inner ℝ (∑ i, (v i : ℝ) • U i) p = _
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left, real_inner_comm, hpinner i]
    _ = ((∑ i, b i * v i : ℚ) : ℝ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      ring

def projectionMass (A : Matrix I I ℚ) (b : I → ℚ) : Option ℚ :=
  (solve A b).map (fun v => ∑ i, b i * v i)

theorem projectionMass_correct (U : I → H) (x : H)
    (A : Matrix I I ℚ) (b : I → ℚ)
    (hA : ∀ i j, inner ℝ (U j) (U i) = (A i j : ℝ))
    (hb : ∀ i, inner ℝ x (U i) = (b i : ℝ)) :
    ∃ a : ℚ, projectionMass A b = some a ∧ ‖cutProjection U x‖ ^ 2 = (a : ℝ) := by
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (cutProjection_mem_span U x)
  have hnormal : ∀ i, ∑ j, (A i j : ℝ) * u j = (b i : ℝ) := by
    intro i
    calc
      ∑ j, (A i j : ℝ) * u j = inner ℝ (∑ j, u j • U j) (U i) := by
        simp [sum_inner, real_inner_smul_left, hA, mul_comm]
      _ = inner ℝ (cutProjection U x) (U i) := by rw [hu]
      _ = (b i : ℝ) := (cutProjection_inner_left U x i).trans (hb i)
  obtain ⟨v, hv⟩ := solve_complete_real A b u hnormal
  exact ⟨∑ i, b i * v i, by simp [projectionMass, hv],
    (projection_from_solution U x A b v hA hb (solve_sound A b v hv)).2⟩

end Projection
end UnifiedPSD.RationalPivotDescent

