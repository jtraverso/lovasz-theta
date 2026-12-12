import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! A finite union of nonempty compact convex sets has a compact convex hull,
represented with one normalized point and one weight per component. -/

open scoped BigOperators
namespace UnifiedPSD.FiniteConvexUnion
open Set

variable {ι E : Type*} [Fintype ι]
  [AddCommGroup E] [Module ℝ E]

def weights (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

def mixture (K : ι → Set E) : Set E :=
  {z | ∃ w ∈ weights ι, ∃ x : ι → E, (∀ i, x i ∈ K i) ∧
    z = ∑ i, w i • x i}

theorem mixture_subset_hull (K : ι → Set E) :
    mixture K ⊆ convexHull ℝ (⋃ i, K i) := by
  rintro z ⟨w, hw, x, hx, rfl⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
    (fun i _ => subset_convexHull ℝ _ (mem_iUnion.mpr ⟨i, hx i⟩))

theorem union_subset_mixture (K : ι → Set E) (hne : ∀ i, (K i).Nonempty) :
    (⋃ i, K i) ⊆ mixture K := by
  classical
  rintro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  choose x hx using hne
  refine ⟨Pi.single i 1, ⟨by intro j; simp [Pi.single_apply]; split_ifs <;> norm_num,
    by simp⟩, Function.update x i z, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j; simpa using hi
    · simpa [Function.update_of_ne h] using hx j
  · simp [Pi.single_apply, Finset.sum_ite_eq']

theorem convex_mixture (K : ι → Set E) (hc : ∀ i, Convex ℝ (K i)) :
    Convex ℝ (mixture K) := by
  classical
  rintro x ⟨w, hw, X, hX, rfl⟩ y ⟨v, hv, Y, hY, rfl⟩ a b ha hb hab
  let d : ι → ℝ := fun i => a * w i + b * v i
  have hd : d ∈ weights ι := by
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
    simp only [d, Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, hv.2, mul_one, hab]
  let Z : ι → E := fun i => if d i = 0 then X i else
    (a * w i / d i) • X i + (b * v i / d i) • Y i
  have hZ : ∀ i, Z i ∈ K i := by
    intro i
    by_cases he : d i = 0
    · simpa [Z, he] using hX i
    · have hp : 0 < d i := lt_of_le_of_ne (hd.1 i) (Ne.symm he)
      apply (show Z i = _ from ite_eq_right he) ▸
        (hc i (hX i) (hY i) (div_nonneg (mul_nonneg ha (hw.1 i)) hp.le)
          (div_nonneg (mul_nonneg hb (hv.1 i)) hp.le) ?_)
      rw [← add_div]
      exact div_self he
  refine ⟨d, hd, Z, hZ, ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : d i = 0
  · have ha0 : a * w i = 0 := by
      have h₁ := mul_nonneg ha (hw.1 i)
      have h₂ := mul_nonneg hb (hv.1 i)
      dsimp [d] at he
      linarith
    have hb0 : b * v i = 0 := by
      dsimp [d] at he
      linarith
    simp [smul_smul, he, ha0, hb0]
  · simp only [Z, ite_eq_right he, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> field_simp

theorem hull_eq_mixture (K : ι → Set E) (hne : ∀ i, (K i).Nonempty)
    (hc : ∀ i, Convex ℝ (K i)) :
    convexHull ℝ (⋃ i, K i) = mixture K :=
  subset_antisymm (convexHull_min (union_subset_mixture K hne) (convex_mixture K hc))
    (mixture_subset_hull K)

theorem isCompact_weights : IsCompact (weights ι) := by
  have hnonneg : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hsum : IsClosed {w : ι → ℝ | ∑ i, w i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc : IsClosed (weights ι) := hnonneg.inter hsum
  apply (isCompact_pi_infinite (fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hc
  intro w hw i
  refine ⟨hw.1 i, ?_⟩
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem isCompact_mixture (K : ι → Set E) (hk : ∀ i, IsCompact (K i)) :
    IsCompact (mixture K) := by
  let S : Set (ι → E) := {x | ∀ i, x i ∈ K i}
  have hS : IsCompact S := isCompact_pi_infinite hk
  let f := fun p : (ι → ℝ) × (ι → E) => ∑ i, p.1 i • p.2 i
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he : mixture K = f '' (weights ι ×ˢ S) := by
    ext z
    constructor
    · rintro ⟨w, hw, x, hx, rfl⟩
      exact ⟨(w, x), ⟨hw, hx⟩, rfl⟩
    · rintro ⟨⟨w, x⟩, ⟨hw, hx⟩, rfl⟩
      exact ⟨w, hw, x, hx, rfl⟩
  rw [he]
  exact ((isCompact_weights (ι := ι)).prod hS).image hf

theorem isCompact_hull_union (K : ι → Set E) (hne : ∀ i, (K i).Nonempty)
    (hc : ∀ i, Convex ℝ (K i)) (hk : ∀ i, IsCompact (K i)) :
    IsCompact (convexHull ℝ (⋃ i, K i)) := by
  rw [hull_eq_mixture K hne hc]
  exact isCompact_mixture K hk

end UnifiedPSD.FiniteConvexUnion
