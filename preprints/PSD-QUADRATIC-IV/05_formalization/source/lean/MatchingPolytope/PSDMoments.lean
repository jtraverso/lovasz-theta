module

public import Mathlib

/-! Paper II: a finite moment certificate. No matching theorem, graph hypothesis
or numerical spectral computation is used in this module. -/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped BigOperators

namespace PSDEdmonds

theorem square_le_positive_indicator (x : ℝ) (hx : -1 ≤ x) :
    2*x^2 ≤ 4*(if 0 < x then (1:ℝ) else 0) + 3*x^3 - 5*x := by
  split_ifs with h
  · have hp := mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 3*x+4 by linarith)
    nlinarith only [hp]
  · have hp := mul_nonneg
        (mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ 1+x by linarith))
        (show 0 ≤ 5-3*x by linarith)
    nlinarith only [hp]

theorem square_le_negative_indicator (x : ℝ) (hx : -1 ≤ x) :
    2*x^2 ≤ 4*(if x < 0 then (1:ℝ) else 0) + x^3 + x := by
  split_ifs with h
  · have hp := mul_nonneg (show 0 ≤ 1+x by linarith)
        (show 0 ≤ x^2-3*x+4 by nlinarith [sq_nonneg x])
    nlinarith only [hp]
  · have hp := mul_nonneg (le_of_not_gt h) (sq_nonneg (x-1))
    nlinarith only [hp]

/-- The first and third moments imply the sharp parity-sensitive second
moment bound. The two inequalities are summed separately. -/
theorem moment_square_bound {V : Type*} [Fintype V]
    (a : V → ℝ) (ha : ∀ i, -1 ≤ a i)
    (h1 : ∑ i, a i = 0) (h3 : ∑ i, a i ^ 3 = 0) :
    ∑ i, a i ^ 2 ≤ 2 * ((Fintype.card V / 2 : ℕ) : ℝ) := by
  classical
  let P : ℕ := ∑ i, if 0 < a i then (1:ℕ) else 0
  let N : ℕ := ∑ i, if a i < 0 then (1:ℕ) else 0
  have hpcast : (∑ i, if 0 < a i then (1:ℝ) else 0) = (P:ℝ) := by
    simp only [P, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> norm_num
  have hncast : (∑ i, if a i < 0 then (1:ℝ) else 0) = (N:ℝ) := by
    simp only [N, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> norm_num
  have hp := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => square_le_positive_indicator (a i) (ha i))
  have hn := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => square_le_negative_indicator (a i) (ha i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h1, h3, hpcast, hncast] at hp hn
  have hcnt : P + N ≤ Fintype.card V := by
    dsimp only [P,N]
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ i : V, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : 0 < a i
        · simp [h, not_lt_of_ge h.le]
        · by_cases h' : a i < 0 <;> simp [h,h']
      _ = _ := by simp
  have hor : P ≤ Fintype.card V / 2 ∨ N ≤ Fintype.card V / 2 := by omega
  rcases hor with h | h
  · have hc : (P:ℝ) ≤ ((Fintype.card V / 2 : ℕ):ℝ) := by exact_mod_cast h
    linarith only [hp,hc]
  · have hc : (N:ℝ) ≤ ((Fintype.card V / 2 : ℕ):ℝ) := by exact_mod_cast h
    linarith only [hn,hc]

end PSDEdmonds
