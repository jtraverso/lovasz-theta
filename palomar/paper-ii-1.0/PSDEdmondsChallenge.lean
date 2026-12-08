/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization

Main results of Paper II (preprint 1.0, doi:10.5281/zenodo.24988172), stated with Mathlib
definitions only. `G` is a finite simple graph on a finite type `V`; edge vectors are indexed
by `G.edgeSet`. All matrices are real; `X.PosSemidef` includes symmetry.

A *feasible correction* is a symmetric `A` with `I + A` positive semidefinite and
`A i j = 0` whenever `i` and `j` are not adjacent (in particular `A` has zero diagonal).
For an edge `e = s(i, j)` the entry `A i j` is well defined by symmetry.

* `squareImage G` is `Q₂(G) = {(A_e²)_e : A feasible}` and `powerImage G r` is
  `Q_r(G) = {(|A_e|^r)_e : A feasible}`.
* `matchingIncidenceVectors G` is the set of incidence vectors of the matchings of `G`; the
  matching polytope is its convex hull.

Compared statements:

* `moment_bound`, `moment_bound_eq_iff` (Lemma 2.1).
* `squares_convexHull_eq_iff` (Theorem 1.1).
* `saturated_odd_set_iff_spectrum`, `saturated_odd_set_cube`, `saturated_odd_set_rank`
  (Proposition 3.1).
* `exact_quadratic_optimization` (Corollary 5.1) and `max_trace_sq_eq_twice_matching_number`
  (equation (5.2)).
* `powers_convexHull_eq_iff` (Theorem 5.2).
* `squares_eq_iff_leaf_endpoint` (Theorem 5.3, in the equivalent form that every edge has an
  endpoint of degree at most one).
* `entrywise_sum_le` (Corollary 6.1, inequality (6.1)).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace SparsePSDMatching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Q₂(G)`: entrywise squares, on the edges, of the feasible sparse PSD corrections. -/
def squareImage (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {x | ∃ A : Matrix V V ℝ, A.IsHermitian ∧ ((1 : Matrix V V ℝ) + A).PosSemidef ∧
    (∀ i j, ¬G.Adj i j → A i j = 0) ∧
    ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = A i j ^ 2}

/-- `Q_r(G)`: entrywise `r`-th powers of absolute values, on the edges, of the feasible sparse
PSD corrections. -/
def powerImage (G : SimpleGraph V) (r : ℝ) : Set (G.edgeSet → ℝ) :=
  {x | ∃ A : Matrix V V ℝ, A.IsHermitian ∧ ((1 : Matrix V V ℝ) + A).PosSemidef ∧
    (∀ i j, ¬G.Adj i j → A i j = 0) ∧
    ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ r}

/-- Incidence vectors of the matchings of `G`. -/
def matchingIncidenceVectors (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  {x | ∃ M : G.Subgraph, M.IsMatching ∧
    x = Set.indicator {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet} 1}

/-! ## Lemma 2.1: the inertia-sensitive moment bound -/

/-- **Lemma 2.1 (moment bound).** If `λ_i ≥ -1`, `∑ λ_i = 0` and `∑ λ_i³ = 0`, then
`∑ λ_i² ≤ 2 min(n₊, n₋)`, where `n₊` and `n₋` count the strictly positive and strictly
negative terms. -/
theorem moment_bound {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, -1 ≤ a i)
    (h1 : ∑ i, a i = 0) (h3 : ∑ i, a i ^ 3 = 0) :
    ∑ i, a i ^ 2 ≤ 2 * ((min (Finset.univ.filter fun i => 0 < a i).card
      (Finset.univ.filter fun i => a i < 0).card : ℕ) : ℝ) := by
  sorry

/-- **Lemma 2.1 (equality).** Under the same hypotheses, equality holds if and only if every
term is `-1`, `0` or `1`. -/
theorem moment_bound_eq_iff {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, -1 ≤ a i)
    (h1 : ∑ i, a i = 0) (h3 : ∑ i, a i ^ 3 = 0) :
    ∑ i, a i ^ 2 = 2 * ((min (Finset.univ.filter fun i => 0 < a i).card
      (Finset.univ.filter fun i => a i < 0).card : ℕ) : ℝ) ↔
      ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1 := by
  sorry

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1 (PSD squares and matchings).** `conv Q₂(G)` is the matching polytope if
and only if `G` is triangle-free. -/
theorem squares_convexHull_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    convexHull ℝ (squareImage G) = convexHull ℝ (matchingIncidenceVectors G) ↔
      ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i := by
  sorry

/-! ## Proposition 3.1: saturated odd sets -/

/-- **Proposition 3.1 (rigidity of a saturated odd set).** On a triangle-free graph, for a
feasible correction `A` and a vertex set `S` with `|S| = 2k + 1`, the odd-set inequality is
tight, `∑_{e ∈ E(S)} A_e² = k` (equivalently `∑_{i,j ∈ S} A_ij² = 2k`), if and only if the
principal block `A[S]` has spectrum `{-1, 0, 1}` with `k` positive, `k` negative and exactly
one zero eigenvalue. -/
theorem saturated_odd_set_iff_spectrum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i)
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (hPSD : ((1 : Matrix V V ℝ) + A).PosSemidef)
    (hs : ∀ i j, ¬G.Adj i j → A i j = 0) (S : Finset V) (k : ℕ) (hcard : S.card = 2 * k + 1) :
    ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 = 2 * (k : ℝ) ↔
      (∀ i, (hA.submatrix (fun i : S => (i : V))).eigenvalues i = -1 ∨
          (hA.submatrix (fun i : S => (i : V))).eigenvalues i = 0 ∨
          (hA.submatrix (fun i : S => (i : V))).eigenvalues i = 1) ∧
        (Finset.univ.filter fun i =>
          0 < (hA.submatrix (fun i : S => (i : V))).eigenvalues i).card = k ∧
        (Finset.univ.filter fun i =>
          (hA.submatrix (fun i : S => (i : V))).eigenvalues i < 0).card = k ∧
        (Finset.univ.filter fun i =>
          (hA.submatrix (fun i : S => (i : V))).eigenvalues i = 0).card = 1 := by
  sorry

/-- **Proposition 3.1, (3.4).** A saturated odd block satisfies `A[S]³ = A[S]`. -/
theorem saturated_odd_set_cube (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i)
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (hPSD : ((1 : Matrix V V ℝ) + A).PosSemidef)
    (hs : ∀ i j, ¬G.Adj i j → A i j = 0) (S : Finset V) (k : ℕ) (hcard : S.card = 2 * k + 1)
    (hsat : ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 = 2 * (k : ℝ)) :
    (A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V))) ^ 3 =
      A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V)) := by
  sorry

/-- **Proposition 3.1, (3.4).** A saturated odd block satisfies
`rank (I_S + A[S]) = (|S| + 1) / 2 = k + 1`. -/
theorem saturated_odd_set_rank (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i)
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (hPSD : ((1 : Matrix V V ℝ) + A).PosSemidef)
    (hs : ∀ i j, ¬G.Adj i j → A i j = 0) (S : Finset V) (k : ℕ) (hcard : S.card = 2 * k + 1)
    (hsat : ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 = 2 * (k : ℝ)) :
    ((1 : Matrix S S ℝ) + A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V))).rank =
      k + 1 := by
  sorry

/-! ## Section 5: exact optimization, powers and convexity -/

/-- **Corollary 5.1 (exact quadratic optimization).** On a triangle-free graph, for every
weight `w : E → ℝ` (of any sign) some matching incidence vector lies in `Q₂(G)` and maximizes
`∑_e w_e x_e` both over all matchings and over `Q₂(G)`. -/
theorem exact_quadratic_optimization (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i) (w : G.edgeSet → ℝ) :
    ∃ x ∈ matchingIncidenceVectors G, x ∈ squareImage G ∧
      (∀ y ∈ matchingIncidenceVectors G, ∑ e, w e * y e ≤ ∑ e, w e * x e) ∧
      ∀ y ∈ squareImage G, ∑ e, w e * y e ≤ ∑ e, w e * x e := by
  sorry

/-- **Equation (5.2).** On a triangle-free graph, `max_A tr(A²) = 2ν(G)`: there is a maximum
matching `M`, and `2|M|` is the greatest value of `tr(A²)` over feasible corrections. -/
theorem max_trace_sq_eq_twice_matching_number (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      IsGreatest {t : ℝ | ∃ A : Matrix V V ℝ, A.IsHermitian ∧
          ((1 : Matrix V V ℝ) + A).PosSemidef ∧ (∀ i j, ¬G.Adj i j → A i j = 0) ∧
          t = (A ^ 2).trace}
        (2 * (M.edgeSet.ncard : ℝ)) := by
  sorry

/-- **Theorem 5.2 (all positive powers).** For `r > 0`, `conv Q_r(G)` is the matching
polytope if and only if `G` is triangle-free (when `r ≥ 2`) or has maximum degree at most one
(when `0 < r < 2`). -/
theorem powers_convexHull_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (hr : 0 < r) :
    convexHull ℝ (powerImage G r) = convexHull ℝ (matchingIncidenceVectors G) ↔
      if 2 ≤ r then ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i
      else ∀ a : V, G.degree a ≤ 1 := by
  sorry

/-- **Theorem 5.3 (the unconvexified squared image).** `Q₂(G)` equals the matching polytope
if and only if every edge has an endpoint of degree at most one (i.e. `G` is a star forest). -/
theorem squares_eq_iff_leaf_endpoint (G : SimpleGraph V) [DecidableRel G.Adj] :
    squareImage G = convexHull ℝ (matchingIncidenceVectors G) ↔
      ∀ i j, G.Adj i j → G.degree i ≤ 1 ∨ G.degree j ≤ 1 := by
  sorry

/-! ## Corollary 6.1 -/

/-- **Corollary 6.1, (6.1).** On a triangle-free graph with `m` edges, every feasible
correction satisfies `∑_{i,j} |A_ij| ≤ 2 √(m ν(G))`, where `ν(G) = |M|` for a maximum
matching `M`. -/
theorem entrywise_sum_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      ∀ A : Matrix V V ℝ, A.IsHermitian → ((1 : Matrix V V ℝ) + A).PosSemidef →
        (∀ i j, ¬G.Adj i j → A i j = 0) →
        ∑ i, ∑ j, |A i j| ≤
          2 * Real.sqrt ((Fintype.card G.edgeSet : ℝ) * (M.edgeSet.ncard : ℝ)) := by
  sorry

end SparsePSDMatching
