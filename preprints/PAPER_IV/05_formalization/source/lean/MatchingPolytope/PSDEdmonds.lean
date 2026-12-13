module

public import MatchingPolytope.PSDMatrix
public import MatchingPolytope.Matching

/-! Paper II: the PSD-square image of a triangle-free graph and Edmonds'
matching polytope. The original Edmonds theorem is imported, not assumed. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope Multi
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Triangle freedom in a form convenient for sparse matrix products. -/
def NoTriangle : Prop := ∀ i j k : V, G.Adj i j → G.Adj j k → ¬ G.Adj k i

def Supported (A : Matrix V V ℝ) : Prop :=
  ∀ i j, ¬ G.Adj i j → A i j = 0

omit [Fintype V] [DecidableEq V] in
theorem supported_triple_zero (A : Matrix V V ℝ) (hA : Supported G A)
    (hG : NoTriangle G) : ∀ i j k, A i j * A j k * A k i = 0 := by
  intro i j k
  by_cases hij : G.Adj i j
  · by_cases hjk : G.Adj j k
    · rw [hA k i (hG i j k hij hjk),mul_zero]
    · rw [hA j k hjk,mul_zero,zero_mul]
  · rw [hA i j hij,zero_mul,zero_mul]

def edgeSquare (A : Matrix V V ℝ) (hA : A.IsHermitian) : G.edgeSet → ℝ :=
  fun e => Sym2.lift ⟨fun i j => A i j ^ 2,
    fun i j => by
      have h : A i j = A j i := by simpa using hA.apply j i
      change A i j ^ 2 = A j i ^ 2
      rw [h]⟩ e.1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edgeSquare_pair (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (i j : V) (h : G.Adj i j) :
    edgeSquare G A hA ⟨s(i,j),(SimpleGraph.mem_edgeSet G).2 h⟩ = A i j ^ 2 := by
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edgeSquare_nonneg (A : Matrix V V ℝ) (hA : A.IsHermitian) (e : G.edgeSet) :
    0 ≤ edgeSquare G A hA e := by
  obtain ⟨i,j,hij⟩ := Multi.exists_pair (e : Sym2 V)
  have he := e.2
  rw [hij] at he
  have heq : e = ⟨s(i,j),he⟩ := Subtype.ext hij
  rw [heq]
  exact sq_nonneg _

/-- Weighted row sums on an induced vertex set agree with its incidence
sums in the existing Edmonds implementation. -/
theorem row_eq_inner_cut (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hs : Supported G A) (S : Finset V) (i : V) (hi : i ∈ S) :
    ∑ j ∈ S, A i j ^ 2 =
      ∑ e ∈ Multi.gcut (edgeEnds G) (innerEdges G S) {i}, edgeSquare G A hA e := by
  classical
  calc
    _ = ∑ j ∈ S.filter (G.Adj i), A i j ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : G.Adj i j <;> simp [hj,hs i j]
    _ = _ := by
      refine Finset.sum_bij
        (fun j hj => (⟨s(i,j),(SimpleGraph.mem_edgeSet G).2 (Finset.mem_filter.mp hj).2⟩ :
          G.edgeSet)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Multi.mem_gcut_singleton (valid_edgeSet G) (Finset.subset_univ _)]
        exact ⟨by simp [innerEdges,Sym2.mem_iff,hi,(Finset.mem_filter.mp hj).1],
          by simp [edgeEnds]⟩
      · intro j hj k hk h
        exact Sym2.congr_right.1 (congrArg Subtype.val h)
      · intro e he
        rw [Multi.mem_gcut_singleton (valid_edgeSet G) (Finset.subset_univ _)] at he
        obtain ⟨j, -, -, hj⟩ := (valid_edgeSet G).pair_of_mem (Finset.mem_univ e) he.2
        change (e : Sym2 V) = s(i,j) at hj
        have hadj : G.Adj i j := by
          have hz := e.2
          rw [hj] at hz
          exact (SimpleGraph.mem_edgeSet G).1 hz
        have hjS : j ∈ S := (Finset.mem_filter.mp he.1).2 j (by simp [hj])
        exact ⟨j,Finset.mem_filter.mpr ⟨hjS,hadj⟩,Subtype.ext hj.symm⟩
      · intro j hj
        rfl

theorem row_eq_cut (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hs : Supported G A) (i : V) :
    ∑ j, A i j ^ 2 = ∑ e ∈ cutEdges G {i}, edgeSquare G A hA e := by
  have hi : innerEdges G (Finset.univ : Finset V) = Finset.univ := by
    ext e
    simp [innerEdges]
  rw [row_eq_inner_cut G A hA hs Finset.univ i (Finset.mem_univ i),
    hi,gcut_eq_cutEdges]

theorem double_inner_edges (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hs : Supported G A) (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 =
      2 * ∑ e ∈ innerEdges G S, edgeSquare G A hA e := by
  classical
  have hvalid : Multi.Valid (edgeEnds G) S (innerEdges G S) := by
    refine ⟨?_,?_⟩
    · intro e he v hv
      exact (Finset.mem_filter.mp he).2 v hv
    · intro e _
      exact G.not_isDiag_of_mem_edgeSet e.2
  have hd := Multi.sum_degree hvalid (D := innerEdges G S) (Finset.Subset.rfl)
    S (edgeSquare G A hA)
  rw [Multi.gcut_self hvalid (Finset.Subset.rfl),
    Multi.inside_self hvalid (Finset.Subset.rfl)] at hd
  simp only [Finset.sum_empty,zero_add,two_smul] at hd
  calc
    _ = ∑ i ∈ S, ∑ e ∈ Multi.gcut (edgeEnds G) (innerEdges G S) {i},
        edgeSquare G A hA e := by
      apply Finset.sum_congr rfl
      intro i hi
      exact row_eq_inner_cut G A hA hs S i hi
    _ = _ := by rw [hd,two_mul]

/-- All the inequalities of the genuine matching polytope. -/
theorem squares_mem_matchingPolytope (hG : NoTriangle G)
    (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef)
    (hs : Supported G A) : edgeSquare G A hA ∈ matchingPolytope G := by
  have hd : ∀ i, A i i = 0 := fun i => hs i i G.irrefl
  have ht := supported_triple_zero G A hs hG
  refine ⟨edgeSquare_nonneg G A hA,?_,?_⟩
  · intro i
    rw [← row_eq_cut G A hA hs i]
    exact row_square_bound A hA hPSD hd ht i
  · intro S hodd
    have hb := principal_entry_square_bound A hA hPSD hd ht S
    rw [double_inner_edges G A hA hs S] at hb
    have hpar : 2*(S.card/2)+1 = S.card := by
      obtain ⟨k,hk⟩ := hodd
      omega
    have hc : 2*((S.card/2 : ℕ):ℝ)+1 = (S.card:ℝ) := by exact_mod_cast hpar
    linarith only [hb,hc]

/-- Image of all supported PSD corrections under entrywise squares. -/
def psdSquareVectors : Set (G.edgeSet → ℝ) :=
  {x | ∃ A : Matrix V V ℝ, ∃ hA : A.IsHermitian,
    ((1 : Matrix V V ℝ)+A).PosSemidef ∧ Supported G A ∧ x = edgeSquare G A hA}

theorem convex_psdSquares_subset (hG : NoTriangle G) :
    convexHull ℝ (psdSquareVectors G) ⊆ matchingPolytope G := by
  apply convexHull_min _ (convex_matchingPolytope G)
  rintro x ⟨A,hA,hPSD,hs,rfl⟩
  exact squares_mem_matchingPolytope G hG A hA hPSD hs

/-- A symmetric nonnegative matrix of row sums at most one is a
PSD correction to the identity. This is the weighted AM-GM proof. -/
theorem psd_one_add_of_row_sum_le_one (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hn : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j ≤ 1) :
    ((1 : Matrix V V ℝ)+A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one.add hA,?_⟩
  intro v
  rw [star_trivial, Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_add]
  have hs (i j : V) : A i j = A j i := by simpa using hA.apply j i
  have hp := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ =>
      show -(A i j * (v i ^ 2 + v j ^ 2)) ≤ 2*(v i*(A i j*v j)) by
        nlinarith only [mul_nonneg (hn i j) (sq_nonneg (v i+v j))]))
  have hrow : (∑ i, ∑ j, A i j * v i ^ 2) ≤ ∑ i, v i ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    simpa using mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (v i))
  have hcol : (∑ i, ∑ j, A i j * v j ^ 2) = ∑ i, ∑ j, A i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  have hsum : (∑ i, ∑ j, A i j * (v i ^ 2 + v j ^ 2)) ≤
      2*∑ i, v i ^ 2 := by
    simp only [mul_add,Finset.sum_add_distrib,hcol]
    linarith only [hrow]
  have hsumtest :
      -(∑ i, ∑ j, A i j * (v i ^ 2 + v j ^ 2)) ≤
        2 * (∑ i, ∑ j, v i * (A i j * v j)) := by
    simpa only [Finset.sum_neg_distrib, ← Finset.mul_sum] using
      (show (∑ i : V, ∑ j : V, -(A i j * (v i ^ 2 + v j ^ 2))) ≤
        ∑ i : V, ∑ j : V, 2 * (v i * (A i j * v j)) from hp)
  change (∑ i, v i * v i) + (∑ i, v i * ∑ j, A i j * v j) ≥ 0
  simp only [Finset.mul_sum, ← pow_two]
  linarith only [hsumtest,hsum]

omit [DecidableRel G.Adj] in
/-- A matching incidence vector is the square of its 0-1 adjacency
correction. No triangle-free hypothesis is needed in this direction. -/
theorem matchingVectors_subset_psdSquares :
    matchingVectors G ⊆ psdSquareVectors G := by
  classical
  rintro x ⟨M,hM,rfl⟩
  let A : Matrix V V ℝ := Matrix.of fun i j => if M.Adj i j then 1 else 0
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    by_cases h : M.Adj i j
    · simp [A,h,h.symm]
    · have h' : ¬ M.Adj j i := fun hh => h hh.symm
      simp [A,h,h']
  have hn (i j : V) : 0 ≤ A i j := by
    by_cases h : M.Adj i j <;> simp [A,h]
  have hr (i : V) : ∑ j, A i j ≤ 1 := by
    have hc : (Finset.univ.filter (M.Adj i)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj k hk
      exact hM.eq_of_adj_left (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
    have he : (∑ j, A i j) = ((Finset.univ.filter (M.Adj i)).card : ℝ) := by
      simp only [A,Matrix.of_apply]
      rw [← Finset.sum_filter]
      simp
    rw [he]
    exact_mod_cast hc
  have hs : Supported G A := by
    intro i j hij
    have h : ¬ M.Adj i j := fun h => hij (M.adj_sub h)
    simp [A,h]
  refine ⟨A,hA,psd_one_add_of_row_sum_le_one A hA hn hr,hs,?_⟩
  funext e
  obtain ⟨i,j,hij⟩ := Multi.exists_pair (e : Sym2 V)
  have he := e.2
  rw [hij] at he
  have heq : e = ⟨s(i,j),he⟩ := Subtype.ext hij
  rw [heq]
  change (if s(i,j) ∈ M.edgeSet then (1:ℝ) else 0) =
    (if M.Adj i j then (1:ℝ) else 0)^2
  by_cases h : M.Adj i j <;> simp [SimpleGraph.Subgraph.mem_edgeSet,h]

/-- Main theorem of Paper II: the convex hull of entrywise PSD squares
is exactly the matching polytope on a triangle-free support. -/
theorem psdSquares_convexHull_eq_matchingPolytope (hG : NoTriangle G) :
    convexHull ℝ (psdSquareVectors G) = matchingPolytope G := by
  apply le_antisymm (convex_psdSquares_subset G hG)
  rw [← edmonds_matching_polytope G]
  exact convexHull_mono (matchingVectors_subset_psdSquares G)

end PSDEdmonds
