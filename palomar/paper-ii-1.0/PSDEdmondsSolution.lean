/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import MatchingPolytope.PSDInertia
public import MatchingPolytope.PSDBlossom
public import MatchingPolytope.PSDBlossomRank
public import MatchingPolytope.PSDConsequences
public import MatchingPolytope.PSDFrobenius
public import MatchingPolytope.PSDClassification
public import MatchingPolytope.PSDStarClassification
public import MatchingPolytope.PSDAdaptiveBound

/-!
# Solution: Paper II main results from the Paper II Lean development

Every statement of `PSDEdmondsChallenge.lean` is restated verbatim and proved by a thin
wrapper around the Paper II modules of `jtraverso/edmonds-matching-polytope` at the certified
commit `94dd85abf873f58861bb0ab5bd24a83079c7a149` (a required dependency, not copied). The
Edmonds modules at that commit are byte-identical to the registered entry
PALOMAR-2026-10-28-000010; the identification of the matching inequalities with the convex
hull of matchings is `MatchingPolytope.edmonds_matching_polytope`. The only new arguments
translate the Mathlib-only sets and counts of the challenge into the library's definitions.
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

/-! ## Auxiliary translations (not part of the comparison) -/

namespace Aux

theorem positiveCount_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    PSDEdmonds.positiveCount a = (Finset.univ.filter fun i => 0 < a i).card := by
  unfold PSDEdmonds.positiveCount
  rw [Finset.card_filter] <;> exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

theorem negativeCount_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    PSDEdmonds.negativeCount a = (Finset.univ.filter fun i => a i < 0).card := by
  unfold PSDEdmonds.negativeCount
  rw [Finset.card_filter] <;> exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

theorem zeroCount_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i, if a i = 0 then (1 : ℕ) else 0) = (Finset.univ.filter fun i => a i = 0).card := by
  rw [Finset.card_filter] <;> exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem squareImage_eq : squareImage G = PSDEdmonds.psdSquareVectors G := by
  ext x
  constructor
  · rintro ⟨A, hA, hPSD, hs, hx⟩
    refine ⟨A, hA, hPSD, hs, ?_⟩
    funext e
    obtain ⟨e, he⟩ := e
    obtain ⟨i, j, rfl⟩ := MatchingPolytope.Multi.exists_pair e
    have hij : G.Adj i j := (SimpleGraph.mem_edgeSet G).1 he
    rw [hx i j hij, PSDEdmonds.edgeSquare_pair G A hA i j hij]
  · rintro ⟨A, hA, hPSD, hs, rfl⟩
    exact ⟨A, hA, hPSD, hs, fun i j h => PSDEdmonds.edgeSquare_pair G A hA i j h⟩

theorem powerImage_eq (r : ℝ) : powerImage G r = PSDEdmonds.powerVectors G r := by
  ext x
  constructor
  · rintro ⟨A, hA, hPSD, hs, hx⟩
    refine ⟨PSDEdmonds.edgeSquare G A hA, ⟨A, hA, hPSD, hs, rfl⟩, ?_⟩
    funext e
    obtain ⟨e, he⟩ := e
    obtain ⟨i, j, rfl⟩ := MatchingPolytope.Multi.exists_pair e
    have hij : G.Adj i j := (SimpleGraph.mem_edgeSet G).1 he
    show x _ = PSDEdmonds.edgeSquare G A hA _ ^ (r / 2)
    rw [hx i j hij, PSDEdmonds.edgeSquare_pair G A hA i j hij,
      PSDEdmonds.square_rpow_eq_abs_rpow]
  · rintro ⟨y, ⟨A, hA, hPSD, hs, rfl⟩, rfl⟩
    refine ⟨A, hA, hPSD, hs, fun i j h => ?_⟩
    show PSDEdmonds.edgeSquare G A hA _ ^ (r / 2) = _
    rw [PSDEdmonds.edgeSquare_pair G A hA i j h, PSDEdmonds.square_rpow_eq_abs_rpow]

theorem matchingIncidenceVectors_eq :
    matchingIncidenceVectors G = MatchingPolytope.matchingVectors G := by
  have key : ∀ M : G.Subgraph,
      Set.indicator {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet} (1 : G.edgeSet → ℝ) =
        MatchingPolytope.incidence G M := by
    intro M
    funext e
    by_cases h : (e : Sym2 V) ∈ M.edgeSet <;>
      simp [MatchingPolytope.incidence, Set.indicator_apply, h]
  ext x
  simp only [matchingIncidenceVectors, MatchingPolytope.matchingVectors, Set.mem_setOf_eq, key]

theorem matchingHull_eq :
    convexHull ℝ (matchingIncidenceVectors G) = MatchingPolytope.matchingPolytope G := by
  rw [matchingIncidenceVectors_eq]
  exact MatchingPolytope.edmonds_matching_polytope G

theorem card_edgesOf (M : G.Subgraph) :
    (MatchingPolytope.edgesOf G M).card = M.edgeSet.ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  have h : (↑(MatchingPolytope.edgesOf G M) : Set G.edgeSet) = Subtype.val ⁻¹' M.edgeSet := by
    ext e
    simp [MatchingPolytope.mem_edgesOf]
  rw [h, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
  intro e he
  exact ⟨⟨e, M.edgeSet_subset he⟩, rfl⟩

end Aux

/-! ## Lemma 2.1: the inertia-sensitive moment bound -/

/-- **Lemma 2.1 (moment bound).** If `λ_i ≥ -1`, `∑ λ_i = 0` and `∑ λ_i³ = 0`, then
`∑ λ_i² ≤ 2 min(n₊, n₋)`, where `n₊` and `n₋` count the strictly positive and strictly
negative terms. -/
theorem moment_bound {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, -1 ≤ a i)
    (h1 : ∑ i, a i = 0) (h3 : ∑ i, a i ^ 3 = 0) :
    ∑ i, a i ^ 2 ≤ 2 * ((min (Finset.univ.filter fun i => 0 < a i).card
      (Finset.univ.filter fun i => a i < 0).card : ℕ) : ℝ) := by
  rw [← Aux.positiveCount_eq, ← Aux.negativeCount_eq]
  exact PSDEdmonds.moment_square_bound_inertia a ha h1 h3

/-- **Lemma 2.1 (equality).** Under the same hypotheses, equality holds if and only if every
term is `-1`, `0` or `1`. -/
theorem moment_bound_eq_iff {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, -1 ≤ a i)
    (h1 : ∑ i, a i = 0) (h3 : ∑ i, a i ^ 3 = 0) :
    ∑ i, a i ^ 2 = 2 * ((min (Finset.univ.filter fun i => 0 < a i).card
      (Finset.univ.filter fun i => a i < 0).card : ℕ) : ℝ) ↔
      ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1 := by
  rw [← Aux.positiveCount_eq, ← Aux.negativeCount_eq]
  exact PSDEdmonds.moment_square_eq_inertia_iff a ha h1 h3

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1 (PSD squares and matchings).** `conv Q₂(G)` is the matching polytope if
and only if `G` is triangle-free. -/
theorem squares_convexHull_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    convexHull ℝ (squareImage G) = convexHull ℝ (matchingIncidenceVectors G) ↔
      ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i := by
  rw [Aux.squareImage_eq, Aux.matchingHull_eq]
  exact PSDEdmonds.psdSquares_convexHull_eq_iff G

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
  have h := PSDEdmonds.blossom_saturation_iff_spectrum G hG A hA hPSD hs S k hcard
  have hd := PSDEdmonds.double_inner_edges G A hA hs S
  dsimp only at h
  rw [← Aux.positiveCount_eq, ← Aux.negativeCount_eq, ← Aux.zeroCount_eq, hd]
  constructor
  · intro hsat
    convert h.1 (by linarith)
  · intro hspec
    have := h.2 (by convert hspec)
    linarith

/-- **Proposition 3.1, (3.4).** A saturated odd block satisfies `A[S]³ = A[S]`. -/
theorem saturated_odd_set_cube (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i)
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (hPSD : ((1 : Matrix V V ℝ) + A).PosSemidef)
    (hs : ∀ i j, ¬G.Adj i j → A i j = 0) (S : Finset V) (k : ℕ) (hcard : S.card = 2 * k + 1)
    (hsat : ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 = 2 * (k : ℝ)) :
    (A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V))) ^ 3 =
      A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V)) := by
  exact PSDEdmonds.saturated_blossom_cube_eq G hG A hA hPSD hs S k hcard
    (by have := PSDEdmonds.double_inner_edges G A hA hs S; linarith)

/-- **Proposition 3.1, (3.4).** A saturated odd block satisfies
`rank (I_S + A[S]) = (|S| + 1) / 2 = k + 1`. -/
theorem saturated_odd_set_rank (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i)
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (hPSD : ((1 : Matrix V V ℝ) + A).PosSemidef)
    (hs : ∀ i j, ¬G.Adj i j → A i j = 0) (S : Finset V) (k : ℕ) (hcard : S.card = 2 * k + 1)
    (hsat : ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 = 2 * (k : ℝ)) :
    ((1 : Matrix S S ℝ) + A.submatrix (fun i : S => (i : V)) (fun j : S => (j : V))).rank =
      k + 1 := by
  exact PSDEdmonds.saturated_blossom_shifted_rank G hG A hA hPSD hs S k hcard
    (by have := PSDEdmonds.double_inner_edges G A hA hs S; linarith)

/-! ## Section 5: exact optimization, powers and convexity -/

/-- **Corollary 5.1 (exact quadratic optimization).** On a triangle-free graph, for every
weight `w : E → ℝ` (of any sign) some matching incidence vector lies in `Q₂(G)` and maximizes
`∑_e w_e x_e` both over all matchings and over `Q₂(G)`. -/
theorem exact_quadratic_optimization (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i) (w : G.edgeSet → ℝ) :
    ∃ x ∈ matchingIncidenceVectors G, x ∈ squareImage G ∧
      (∀ y ∈ matchingIncidenceVectors G, ∑ e, w e * y e ≤ ∑ e, w e * x e) ∧
      ∀ y ∈ squareImage G, ∑ e, w e * y e ≤ ∑ e, w e * x e := by
  rw [Aux.matchingIncidenceVectors_eq, Aux.squareImage_eq]
  exact PSDEdmonds.exists_common_weighted_optimizer G hG w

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
  obtain ⟨M, hM, hmax, A, hA, hPSD, hs, htr, hle⟩ :=
    PSDEdmonds.exists_matching_trace_optimizer G hG
  refine ⟨M, hM, fun N hN => ?_, ⟨A, hA, hPSD, hs, ?_⟩, ?_⟩
  · have := hmax N hN
    rwa [Aux.card_edgesOf G N, Aux.card_edgesOf G M] at this
  · rw [htr, Aux.card_edgesOf G M]
  · rintro t ⟨B, hB, hBPSD, hBs, rfl⟩
    have := hle B hB hBPSD hBs
    rwa [htr, Aux.card_edgesOf G M] at this

/-- **Theorem 5.2 (all positive powers).** For `r > 0`, `conv Q_r(G)` is the matching
polytope if and only if `G` is triangle-free (when `r ≥ 2`) or has maximum degree at most one
(when `0 < r < 2`). -/
theorem powers_convexHull_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (hr : 0 < r) :
    convexHull ℝ (powerImage G r) = convexHull ℝ (matchingIncidenceVectors G) ↔
      if 2 ≤ r then ∀ i j k, G.Adj i j → G.Adj j k → ¬G.Adj k i
      else ∀ a : V, G.degree a ≤ 1 := by
  rw [Aux.powerImage_eq, Aux.matchingHull_eq]
  exact PSDEdmonds.power_convexHull_classification G r hr

/-- **Theorem 5.3 (the unconvexified squared image).** `Q₂(G)` equals the matching polytope
if and only if every edge has an endpoint of degree at most one (i.e. `G` is a star forest). -/
theorem squares_eq_iff_leaf_endpoint (G : SimpleGraph V) [DecidableRel G.Adj] :
    squareImage G = convexHull ℝ (matchingIncidenceVectors G) ↔
      ∀ i j, G.Adj i j → G.degree i ≤ 1 ∨ G.degree j ≤ 1 := by
  rw [Aux.squareImage_eq, Aux.matchingHull_eq]
  exact PSDEdmonds.psdSquares_eq_iff_leaf_endpoint G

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
  obtain ⟨M, hM, hmax, hbound⟩ := PSDEdmonds.exists_matching_entrywise_bound G hG
  refine ⟨M, hM, fun N hN => ?_, fun A hA hPSD hs => ?_⟩
  · have := hmax N hN
    rwa [Aux.card_edgesOf G N, Aux.card_edgesOf G M] at this
  · have := hbound A hA hPSD hs
    rwa [Aux.card_edgesOf G M] at this

end SparsePSDMatching
