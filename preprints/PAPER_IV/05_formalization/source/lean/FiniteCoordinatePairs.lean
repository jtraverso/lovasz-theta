import DiagonalCouplingMaximum
import TwoCoordinateRational

/-! # Exact restriction to, and extension from, two finite coordinates -/

open scoped BigOperators

namespace UnifiedPSD.FiniteCoordinatePairs

open DiagonalCouplingSupport TwoCoordinateRational

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def liftPair (i j : ι) (u : PlaneUnit.Vec) : ι → ℝ :=
  fun k => if k = i then u.1 else if k = j then u.2 else 0

def restrictPair (i j : ι) (u : ι → ℝ) : PlaneUnit.Vec := (u i, u j)

theorem sum_on_pair (i j : ι) (hij : i ≠ j) (f : ι → ℝ)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k, f k = f i + f j := by
  have h := Finset.sum_subset (show {i, j} ⊆ (Finset.univ : Finset ι) by simp)
    (by
      intro k _ hk
      have hki : k ≠ i := by intro he; apply hk; simp [he]
      have hkj : k ≠ j := by intro he; apply hk; simp [he]
      exact hf k hki hkj)
  simpa [Finset.sum_pair hij] using h.symm

theorem liftPair_norm (i j : ι) (hij : i ≠ j) (u : PlaneUnit.Vec) :
    normSq (liftPair i j u) = u.1 ^ 2 + u.2 ^ 2 := by
  unfold normSq
  rw [sum_on_pair i j hij (fun k => (liftPair i j u k) ^ 2)
    (by intro k hki hkj; simp [liftPair, hki, hkj])]
  simp [liftPair, Ne.symm hij]

theorem restrictPair_norm (i j : ι) (hij : i ≠ j) (u : ι → ℝ)
    (hzero : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    normSq u = (restrictPair i j u).1 ^ 2 + (restrictPair i j u).2 ^ 2 := by
  exact sum_on_pair i j hij (fun k => (u k) ^ 2)
    (by intro k hki hkj; simp [hzero k hki hkj])

theorem objective_on_pair (a b : ι → ℝ) (c : ℝ) (i j : ι) (hij : i ≠ j)
    (u v : ι → ℝ)
    (hu : ∀ k, k ≠ i → k ≠ j → u k = 0)
    (hv : ∀ k, k ≠ i → k ≠ j → v k = 0) :
    objective a b (fun _ => 1) c u v =
      twoObjective (a i) (a j) (b i) (b j) c (restrictPair i j u) (restrictPair i j v) := by
  unfold objective diagonalValue coupling
  rw [sum_on_pair i j hij (fun k => a k * (u k) ^ 2)
    (by intro k hki hkj; simp [hu k hki hkj])]
  rw [sum_on_pair i j hij (fun k => b k * (v k) ^ 2)
    (by intro k hki hkj; simp [hv k hki hkj])]
  rw [sum_on_pair i j hij (fun k => 1 * u k * v k)
    (by intro k hki hkj; simp [hu k hki hkj])]
  simp only [twoObjective, restrictPair, PlaneUnit.dot, one_mul]
  ring

theorem liftPair_objective (a b : ι → ℝ) (c : ℝ) (i j : ι) (hij : i ≠ j)
    (u v : PlaneUnit.Vec) :
    objective a b (fun _ => 1) c (liftPair i j u) (liftPair i j v) =
      twoObjective (a i) (a j) (b i) (b j) c u v := by
  rw [objective_on_pair a b c i j hij _ _
    (by intro k hki hkj; simp [liftPair, hki, hkj])
    (by intro k hki hkj; simp [liftPair, hki, hkj])]
  simp [restrictPair, liftPair, Ne.symm hij]

theorem liftPair_coupling (i j : ι) (hij : i ≠ j) (u v : PlaneUnit.Vec) :
    coupling (fun _ => 1) (liftPair i j u) (liftPair i j v) = PlaneUnit.dot u v := by
  unfold coupling
  rw [sum_on_pair i j hij (fun k => 1 * liftPair i j u k * liftPair i j v k)
    (by intro k hki hkj; simp [liftPair, hki, hkj])]
  simp [liftPair, PlaneUnit.dot, Ne.symm hij]

/-- A support of size at most two is contained in a pair of distinct
coordinates whenever the ambient coordinate type has at least two points. -/
theorem exists_pair_cover (u v : ι → ℝ) (hdim : 2 ≤ Fintype.card ι)
    (hs : (jointSupport u v).card ≤ 2) :
    ∃ i j : ι, i ≠ j ∧
      (∀ k, k ≠ i → k ≠ j → u k = 0) ∧
      (∀ k, k ≠ i → k ≠ j → v k = 0) := by
  obtain ⟨T, hST, _, hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (jointSupport u v)) hs (by simpa using hdim)
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hT
  have hzero : ∀ k, k ≠ i → k ≠ j → u k = 0 ∧ v k = 0 := by
    intro k hki hkj
    have hnot : k ∉ jointSupport u v := by
      intro hk
      simpa [hki, hkj] using hST hk
    simpa [jointSupport] using hnot
  exact ⟨i, j, hij, fun k hki hkj => (hzero k hki hkj).1,
    fun k hki hkj => (hzero k hki hkj).2⟩

end

end UnifiedPSD.FiniteCoordinatePairs
