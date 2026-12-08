module

public import ThetaSDP.CliqueBudgets

/-! The independent-side elimination in the reciprocal split program.
The graph-theoretic reduction to maximal cliques is kept separate
from the scalar optimization. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

/-- Optimize one independent vertex after its neighbor mass is fixed. -/
theorem reciprocal_leaf_cost_lower (s x : ℝ) (hs : s<1) (hx : 0<x)
    (h : x+s≤1) :
    s/(1-s)≤x⁻¹-1 := by
  have hpos : 0<1-s := sub_pos.mpr hs
  have hle : x≤1-s := by linarith
  have hi := one_div_le_one_div_of_le hx hle
  rw [one_div,one_div] at hi
  have he : s/(1-s)=(1-s)⁻¹-1 := by
    field_simp
    <;> ring
  rw [he]
  linarith

theorem reciprocal_leaf_cost_attained (s : ℝ) (hs : s<1) :
    (1-s)⁻¹-1=s/(1-s) := by
  have hpos : 0<1-s := sub_pos.mpr hs
  field_simp
  <;> ring

variable {P J : Type*} [Fintype P] [Fintype J]

/-- Once the positive clique coordinates have been fixed, every
independent-side variable can be eliminated exactly. This includes
vertices with an empty neighborhood (s_j=0). -/
theorem split_profile_leaf_minimum
    (x : P → ℝ) (s : J → ℝ) (hs : ∀ j,s j<1) :
    IsLeast {z : ℝ | ∃ y : J → ℝ,
      (∀ j,0<y j) ∧ (∀ j,y j+s j≤1) ∧
      z=(∑ i, ((x i)⁻¹-1))+(∑ j, ((y j)⁻¹-1))}
      ((∑ i, ((x i)⁻¹-1))+(∑ j,s j/(1-s j))) := by
  classical
  constructor
  · refine ⟨fun j => 1-s j,fun j => sub_pos.mpr (hs j),fun j => by ring_nf; norm_num,?_⟩
    have he : (∑ j, s j/(1-s j))=∑ j, ((1-s j)⁻¹-1) :=
      Finset.sum_congr rfl (fun j _ => (reciprocal_leaf_cost_attained (s j) (hs j)).symm)
    rw [he]
  · rintro z ⟨y,hy,hys,rfl⟩
    have he : (∑ j, s j/(1-s j)) ≤ ∑ j, ((y j)⁻¹-1) :=
      Finset.sum_le_sum (fun j _ =>
        reciprocal_leaf_cost_lower (s j) (y j) (hs j) (hy j) (hys j))
    linarith only [he]

/-- Convert a full clique-coordinate solution back to a trace
diagonal, preserving the coordinatewise objective. -/
theorem reciprocal_diagonal_change (x : P → ℝ)
    (hx : ∀ i,0<x i) (h1 : ∀ i,x i≤1) :
    ∃ d : P → ℝ, (∀ i,0≤d i) ∧ (∀ i,(d i+1)⁻¹=x i) ∧
      (∑ i,d i)=∑ i, ((x i)⁻¹-1) := by
  refine ⟨fun i => (x i)⁻¹-1,?_,?_,rfl⟩
  · intro i
    have h := one_div_le_one_div_of_le (hx i) (h1 i)
    simpa [one_div] using sub_nonneg.mpr (show 1≤(x i)⁻¹ by simpa [one_div] using h)
  · intro i
    simp

end ThetaSDP
