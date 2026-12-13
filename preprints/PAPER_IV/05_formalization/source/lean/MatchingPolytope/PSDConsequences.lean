module

public import MatchingPolytope.PSDEdmonds

/-! Necessity of triangle freedom and transfer of weighted matching optima.
These are separate from the core inclusion proof. -/

@[expose] public section

noncomputable section
open Matrix Finset Set MatchingPolytope
open scoped BigOperators

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem triangle_binary_witness (a b c : V) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ x ∈ psdSquareVectors G, (∀ e, x e = 0 ∨ x e = 1) ∧
      x ∉ matchingPolytope G := by
  classical
  let u : V → ℝ := fun i => if i=a ∨ i=b ∨ i=c then 1 else 0
  let A : Matrix V V ℝ := Matrix.of fun i j =>
    if i=j then 0 else u i*u j
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    change (if j=i then (0:ℝ) else u j*u i) = if i=j then 0 else u i*u j
    by_cases h : i=j
    · simp [h]
    · simp [h,Ne.symm h,mul_comm]
  have hD : (Matrix.diagonal (fun i => 1-u i*u i)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    by_cases h : i=a ∨ i=b ∨ i=c <;> simp [u,h]
  have hR : (Matrix.vecMulVec u u).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have he : (1 : Matrix V V ℝ)+A =
      Matrix.vecMulVec u u + Matrix.diagonal (fun i => 1-u i*u i) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [A,Matrix.vecMulVec]
    · simp [A,Matrix.vecMulVec,h]
  have hp : ((1 : Matrix V V ℝ)+A).PosSemidef := by
    rw [he]
    exact hR.add hD
  have hs : Supported G A := by
    intro i j hnot
    by_cases hij : i=j
    · simp [A,hij]
    · by_cases hi : i=a ∨ i=b ∨ i=c
      · by_cases hj : j=a ∨ j=b ∨ j=c
        · exfalso
          rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
            first | exact hij rfl | exact hnot hab | exact hnot hab.symm |
              exact hnot hbc | exact hnot hbc.symm | exact hnot hca |
              exact hnot hca.symm
        · simp [A,u,hj,hij]
      · simp [A,u,hi,hij]
  have hab1 : A a b = 1 := by simp [A,u,hab.ne]
  have hac1 : A a c = 1 := by simp [A,u,hca.symm.ne]
  have hmass : 2 ≤ ∑ j, A a j ^ 2 := by
    calc
      2 = ∑ j ∈ ({b,c}:Finset V), A a j ^ 2 := by norm_num [hbc.ne,hab1,hac1]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => sq_nonneg (A a j))
  refine ⟨edgeSquare G A hA,⟨A,hA,hp,hs,rfl⟩,?_,?_⟩
  · intro e
    obtain ⟨i,j,hij⟩ := Multi.exists_pair (e : Sym2 V)
    have he := e.2
    rw [hij] at he
    have heq : e = ⟨s(i,j),he⟩ := Subtype.ext hij
    rw [heq,edgeSquare_pair G A hA i j ((SimpleGraph.mem_edgeSet G).1 he)]
    by_cases h : i=j
    · simp [A,h]
    · by_cases hi : i=a ∨ i=b ∨ i=c <;>
        by_cases hj : j=a ∨ j=b ∨ j=c <;> simp [A,u,h,hi,hj]
  · intro hh
    have hrow : ∑ j, A a j ^ 2 ≤ 1 := by
      rw [row_eq_cut G A hA hs a]
      exact hh.2.1 a
    linarith only [hmass,hrow]

theorem triangle_obstruction (a b c : V) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hca : G.Adj c a) :
    convexHull ℝ (psdSquareVectors G) ≠ matchingPolytope G := by
  obtain ⟨x,hx,_,hn⟩ := triangle_binary_witness G a b c hab hbc hca
  intro he
  apply hn
  rw [← he]
  exact subset_convexHull ℝ (psdSquareVectors G) hx

theorem psdSquares_convexHull_eq_iff :
    convexHull ℝ (psdSquareVectors G) = matchingPolytope G ↔ NoTriangle G := by
  constructor
  · intro h a b c hab hbc hca
    exact triangle_obstruction G a b c hab hbc hca h
  · exact psdSquares_convexHull_eq_matchingPolytope G

def weightValue (w x : G.edgeSet → ℝ) : ℝ :=
  ∑ e, w e*x e

omit [DecidableEq V] in
theorem weightValue_smul_add (w x y : G.edgeSet → ℝ) (a b : ℝ) :
    weightValue G w (a • x + b • y) =
      a*weightValue G w x+b*weightValue G w y := by
  unfold weightValue
  calc
    _ = ∑ e, (a*(w e*x e)+b*(w e*y e)) := by
      apply Finset.sum_congr rfl
      intro e _
      change w e*(a*x e+b*y e) = _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- An optimizer among the matching incidence vectors is an optimizer
for the corresponding PSD-square objective (arbitrary real weights). -/
theorem matching_optimizer_is_psd_optimizer (hG : NoTriangle G)
    (w x₀ : G.edgeSet → ℝ) (hx₀ : x₀ ∈ matchingVectors G)
    (hmax : ∀ x ∈ matchingVectors G, weightValue G w x ≤ weightValue G w x₀) :
    x₀ ∈ psdSquareVectors G ∧
      ∀ y ∈ psdSquareVectors G, weightValue G w y ≤ weightValue G w x₀ := by
  refine ⟨matchingVectors_subset_psdSquares G hx₀,?_⟩
  let H : Set (G.edgeSet → ℝ) := {x | weightValue G w x ≤ weightValue G w x₀}
  have hH : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change weightValue G w x ≤ weightValue G w x₀ at hx
    change weightValue G w y ≤ weightValue G w x₀ at hy
    change weightValue G w (a • x+b • y) ≤ weightValue G w x₀
    rw [weightValue_smul_add]
    calc
      _ ≤ a*weightValue G w x₀ + b*weightValue G w x₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul,hab,one_mul]
  have hinc : matchingVectors G ⊆ H := hmax
  have hh := convexHull_min hinc hH
  intro y hy
  have hmem : y ∈ convexHull ℝ (matchingVectors G) := by
    rw [edmonds_matching_polytope G,← psdSquares_convexHull_eq_matchingPolytope G hG]
    exact subset_convexHull ℝ (psdSquareVectors G) hy
  exact hh hmem

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem matchingVectors_finite : (matchingVectors G).Finite := by
  classical
  let f : (G.edgeSet → Bool) → (G.edgeSet → ℝ) :=
    fun b e => if b e then 1 else 0
  apply (Set.finite_range f).subset
  rintro x ⟨M,_,rfl⟩
  refine ⟨fun e => decide ((e : Sym2 V) ∈ M.edgeSet),?_⟩
  funext e
  by_cases h : (e : Sym2 V) ∈ M.edgeSet <;> simp [f,incidence,h]

theorem exists_common_weighted_optimizer (hG : NoTriangle G) (w : G.edgeSet → ℝ) :
    ∃ x ∈ matchingVectors G, x ∈ psdSquareVectors G ∧
      (∀ y ∈ matchingVectors G, weightValue G w y ≤ weightValue G w x) ∧
      (∀ y ∈ psdSquareVectors G, weightValue G w y ≤ weightValue G w x) := by
  classical
  let F := (matchingVectors_finite G).toFinset
  have hzero : Multi.chi (∅ : Finset G.edgeSet) ∈ matchingVectors G := by
    apply chi_mem_matchingVectors G
    intro v
    simp [Multi.gcut]
  have hF : F.Nonempty := ⟨_, (Set.Finite.mem_toFinset _).2 hzero⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image F (weightValue G w) hF
  have hx' : x ∈ matchingVectors G := (Set.Finite.mem_toFinset _).1 hx
  have hm : ∀ y ∈ matchingVectors G, weightValue G w y ≤ weightValue G w x :=
    fun y hy => hmax y ((Set.Finite.mem_toFinset _).2 hy)
  obtain ⟨hp,ho⟩ := matching_optimizer_is_psd_optimizer G hG w x hx' hm
  exact ⟨x,hx',hp,hm,ho⟩

end PSDEdmonds
