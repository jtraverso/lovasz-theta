/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Robust positive semidefinite completion: compatible reserves and attained duality

Main theorems of Paper I (preprint 1.0.1, doi:10.5281/zenodo.24973117), stated with
Mathlib definitions only. All matrices are real; `X.PosSemidef` includes symmetry.

A *unit edge request* on a graph `G` is a symmetric matrix `T` with `|T i j| ≤ 1` on the
(ordered) edges; a *completion* is a positive semidefinite `X` agreeing with `T` on the
edges. In the *adaptive* problem the diagonal of `X` may depend on `T` (only `trace X = B`
is prescribed); in the *reserved* problem one diagonal `d` with `∑ d = B` must serve every
request.

* `attained_sdp_duality` (Theorem 1.1): Slater + finite supremum give an attained dual
  minimum equal to the primal supremum, for arbitrary (possibly redundant) symmetric
  equality rows.
* `attained_sdp_duality_of_isCompact` (Theorem 1.1, last clause): with a compact feasible
  set the primal supremum is also attained.
* `triangleFree_compatible_reserve` (Theorem 9.1, triangle-free edge-split form).
* `adaptive_budget_iff_sparse_l1` (Theorem 10.1).
* `reserved_diagonal_iff_sparse_psd` (Theorem 10.2).
* `forest_reserved_iff_adaptive` (Theorem 11.1, equality of the two budgets on forests).
* `chordal_reserved_iff_adaptive` (Corollary 11.2, equality of the two budgets on graphs
  with a perfect elimination order, i.e. chordal graphs).
* `completeSplit_reserved_budget` (Proposition 11.4, `k ≥ 1` hubs).
* `twoHub_adaptive_budget`, `twoHub_reserved_budget`, `twoHub_gap_iff_odd`
  (Theorem 11.5, the complete bipartite graph `K_{2,m}`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace RobustPSDCompletion

/-! ## Theorem 1.1: attained semidefinite duality -/

section Duality

variable {V I : Type*} [Fintype V] [Nonempty V] [Fintype I]

/-- **Theorem 1.1.** Let `C` and the rows `D i` be real symmetric, and suppose the
feasible set `{X ⪰ 0 : ⟨D i, X⟩ = b i}` contains a positive definite matrix and has a
bounded-above objective `⟨C, X⟩ = ∑ C_jk X_jk`. Then the dual problem
`min {∑ y_i b_i : ∑ y_i D_i - C ⪰ 0}` attains its minimum, and the minimum equals the
primal supremum. No linear independence of the rows is assumed. -/
theorem attained_sdp_duality
    (C : Matrix V V ℝ) (hC : C.IsHermitian)
    (D : I → Matrix V V ℝ) (hD : ∀ i, (D i).IsHermitian) (b : I → ℝ)
    (X₀ : Matrix V V ℝ) (hX₀ : X₀.PosDef)
    (hX₀b : ∀ i, ∑ j, ∑ k, D i j k * X₀ j k = b i)
    (hbdd : BddAbove {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧
      (∀ i, ∑ j, ∑ k, D i j k * X j k = b i) ∧ t = ∑ j, ∑ k, C j k * X j k}) :
    IsLeast {v : ℝ | ∃ y : I → ℝ, (∑ i, y i • D i - C).PosSemidef ∧ v = ∑ i, y i * b i}
      (sSup {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧
        (∀ i, ∑ j, ∑ k, D i j k * X j k = b i) ∧ t = ∑ j, ∑ k, C j k * X j k}) := by
  sorry

/-- **Theorem 1.1, compact case.** If moreover the feasible set is compact, the primal
supremum is a maximum, equal to the attained dual minimum. -/
theorem attained_sdp_duality_of_isCompact
    (C : Matrix V V ℝ) (hC : C.IsHermitian)
    (D : I → Matrix V V ℝ) (hD : ∀ i, (D i).IsHermitian) (b : I → ℝ)
    (X₀ : Matrix V V ℝ) (hX₀ : X₀.PosDef)
    (hX₀b : ∀ i, ∑ j, ∑ k, D i j k * X₀ j k = b i)
    (hcpt : IsCompact {X : Matrix V V ℝ | X.PosSemidef ∧
      ∀ i, ∑ j, ∑ k, D i j k * X j k = b i}) :
    ∃ p : ℝ,
      IsGreatest {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧
        (∀ i, ∑ j, ∑ k, D i j k * X j k = b i) ∧ t = ∑ j, ∑ k, C j k * X j k} p ∧
      IsLeast {v : ℝ | ∃ y : I → ℝ, (∑ i, y i • D i - C).PosSemidef ∧
        v = ∑ i, y i * b i} p := by
  sorry

end Duality

/-! ## Compatible reserves and the two exact budget criteria -/

section Budgets

variable {V : Type*} [Fintype V]

/-- **Theorem 9.1 (triangle-free form).** On a triangle-free graph, split each edge
`ij` between its endpoints by a nonnegative edge-supported envelope `W`. A single diagonal
of total mass `2 ∑_i (∑_j W_ij²)^{1/2}`, fixed before the request is known, completes every
symmetric request with `|T_ij| ≤ W_ij + W_ji` on the edges. -/
theorem triangleFree_compatible_reserve (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hsupp : ∀ i j, ¬G.Adj i j → W i j = 0)
    (htri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k) :
    ∃ d : V → ℝ, ∑ j, d j = 2 * ∑ i, Real.sqrt (∑ j, W i j ^ 2) ∧
      ∀ T : Matrix V V ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j| ≤ W i j + W j i) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ j, X j j = d j) ∧
          ∀ i j, G.Adj i j → X i j = T i j := by
  sorry

/-- **Theorem 10.1 (adaptive budget).** A positive trace budget `B` allows every unit
edge request a PSD completion of trace `B` if and only if `B` bounds the entrywise
`ℓ¹` norm (both orientations) of every edge-supported `Y` with `I + Y ⪰ 0`. -/
theorem adaptive_budget_iff_sparse_l1 [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (B : ℝ) (hB : 0 < B) :
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j| ≤ 1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = B ∧
        ∀ i j, G.Adj i j → X i j = T i j) ↔
    (∀ Y : Matrix V V ℝ, (∀ i j, ¬G.Adj i j → Y i j = 0) →
      ((1 : Matrix V V ℝ) + Y).PosSemidef →
        ∑ i, ∑ j, |Y i j| ≤ B) := by
  sorry

open Classical in
/-- **Theorem 10.2 (reserved diagonal).** A diagonal `d` with positive sum permits every
unit edge request a PSD completion with diagonal `d` if and only if
`∑_i d_i S_ii ≥ ∑_{ij ∈ E} |S_ij|` (both orientations) for every PSD `S` supported on the
diagonal and the edges. -/
theorem reserved_diagonal_iff_sparse_psd [Nonempty V]
    (G : SimpleGraph V) (d : V → ℝ) (hd : 0 < ∑ i, d i) :
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j| ≤ 1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = d i) ∧
        ∀ i j, G.Adj i j → X i j = T i j) ↔
    (∀ S : Matrix V V ℝ, S.PosSemidef →
      (∀ i j, i ≠ j → ¬G.Adj i j → S i j = 0) →
      ∑ i, ∑ j, (if G.Adj i j then |S i j| else 0) ≤ ∑ i, d i * S i i) := by
  sorry

end Budgets

/-! ## Graph families with exact budgets -/

section Families

variable {V : Type*} [Fintype V]

/-- **Theorem 11.1 (forests).** On a forest, every trace budget that allows adaptive
completion of all unit edge requests also allows a common diagonal: `B_res = B_ad`. -/
theorem forest_reserved_iff_adaptive [Nonempty V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (B : ℝ) :
    (∃ d : V → ℝ, ∑ i, d i = B ∧
      ∀ T : Matrix V V ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j| ≤ 1) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = d i) ∧
          ∀ i j, G.Adj i j → X i j = T i j) ↔
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j| ≤ 1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = B ∧
        ∀ i j, G.Adj i j → X i j = T i j) := by
  sorry

/-- **Corollary 11.2 (chordal graphs).** If `G` has a perfect elimination order `ord`
(the later neighbours of every vertex are pairwise adjacent; equivalently, `G` is
chordal), then at every positive budget adaptive and reserved feasibility coincide:
`B_res = B_ad`. -/
theorem chordal_reserved_iff_adaptive [Nonempty V] (G : SimpleGraph V)
    (ord : V → ℕ) (hinj : Function.Injective ord)
    (hpeo : ∀ v i j, ord v < ord i → ord v < ord j →
      G.Adj v i → G.Adj v j → i ≠ j → G.Adj i j)
    (B : ℝ) (hB : 0 < B) :
    (∃ d : V → ℝ, ∑ i, d i = B ∧
      ∀ T : Matrix V V ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j| ≤ 1) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = d i) ∧
          ∀ i j, G.Adj i j → X i j = T i j) ↔
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j| ≤ 1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = B ∧
        ∀ i j, G.Adj i j → X i j = T i j) := by
  sorry

/-- **Proposition 11.4 (complete split graphs).** Let `G` on `P ⊕ J` be the complete
split graph `K_k ∨ \overline{K_m}` (`k = |P| ≥ 1` hubs forming a clique, `m = |J|` pairwise
nonadjacent leaves, every hub adjacent to every leaf). A common diagonal of total mass `B`
completes every unit edge request iff `k(k-1) + 2k√m ≤ B`. -/
theorem completeSplit_reserved_budget {P J : Type*} [Fintype P] [Fintype J] [Nonempty P]
    (G : SimpleGraph (P ⊕ J))
    (hPP : ∀ p q : P, G.Adj (Sum.inl p) (Sum.inl q) ↔ p ≠ q)
    (hPJ : ∀ (p : P) (j : J), G.Adj (Sum.inl p) (Sum.inr j))
    (hJJ : ∀ j j' : J, ¬G.Adj (Sum.inr j) (Sum.inr j'))
    (B : ℝ) :
    (∃ d : P ⊕ J → ℝ, ∑ i, d i = B ∧
      ∀ T : Matrix (P ⊕ J) (P ⊕ J) ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j| ≤ 1) →
        ∃ X : Matrix (P ⊕ J) (P ⊕ J) ℝ, X.PosSemidef ∧ (∀ i, X i i = d i) ∧
          ∀ i j, G.Adj i j → X i j = T i j) ↔
    (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) - 1) +
      2 * (Fintype.card P : ℝ) * Real.sqrt (Fintype.card J : ℝ) ≤ B := by
  sorry

/-- **Theorem 11.5 (two hubs, adaptive).** On `K_{2,m}` (hubs `Bool`, leaves `J`,
`m = |J|`; requests `r` prescribe the hub–leaf entries), every unit request has a PSD
completion of trace `B` iff `2√(2⌊m/2⌋) + 2√(2⌈m/2⌉) ≤ B`. -/
theorem twoHub_adaptive_budget {J : Type*} [Fintype J] (B : ℝ) :
    (∀ r : Bool × J → ℝ, (∀ i, |r i| ≤ 1) →
      ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ, X.PosSemidef ∧ X.trace = B ∧
        ∀ b j, X (Sum.inl b) (Sum.inr j) = r (b, j)) ↔
    2 * Real.sqrt (2 * ((Fintype.card J / 2 : ℕ) : ℝ)) +
      2 * Real.sqrt (2 * ((Fintype.card J - Fintype.card J / 2 : ℕ) : ℝ)) ≤ B := by
  sorry

/-- **Theorem 11.5 (two hubs, reserved).** For `m = |J| ≥ 2`, a common diagonal of total
mass `B` completes every unit request on `K_{2,m}` iff `4√m ≤ B`. -/
theorem twoHub_reserved_budget {J : Type*} [Fintype J] (B : ℝ)
    (hm : 2 ≤ Fintype.card J) :
    (∃ d : Bool ⊕ J → ℝ, ∑ i, d i = B ∧
      ∀ r : Bool × J → ℝ, (∀ i, |r i| ≤ 1) →
        ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ, X.PosSemidef ∧
          (∀ i, X i i = d i) ∧ ∀ b j, X (Sum.inl b) (Sum.inr j) = r (b, j)) ↔
    4 * Real.sqrt (Fintype.card J : ℝ) ≤ B := by
  sorry

/-- **Theorem 11.5 (parity).** Comparison of the two numerical expressions, for every
`m : ℕ`: the adaptive expression `2√(2⌊m/2⌋) + 2√(2⌈m/2⌉)` is strictly smaller than the
reserved expression `4√m` exactly when `m` is odd. These expressions are the actual adaptive
and reserved budgets of `K_{2,m}` only when `m ≥ 2` (`twoHub_adaptive_budget`,
`twoHub_reserved_budget`), so the strict gap between the actual budgets is established only
for odd `m ≥ 2`, that is `m ≥ 3`. For `m = 1` the statement compares only the two
expressions. -/
theorem twoHub_gap_iff_odd (m : ℕ) :
    2 * Real.sqrt (2 * ((m / 2 : ℕ) : ℝ)) + 2 * Real.sqrt (2 * ((m - m / 2 : ℕ) : ℝ)) <
      4 * Real.sqrt (m : ℝ) ↔ m % 2 = 1 := by
  sorry

end Families

end RobustPSDCompletion
