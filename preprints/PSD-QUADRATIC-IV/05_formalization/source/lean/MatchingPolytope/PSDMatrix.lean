module

public import MatchingPolytope.PSDMoments

/-! Paper II: spectral and local PSD certificates. -/

@[expose] public section

noncomputable section
open Matrix Finset Set Unitary
open scoped BigOperators Pointwise

namespace PSDEdmonds

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem trace_pow_eq_sum_eigenvalues (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (k : ℕ) : (A^k).trace = ∑ i, hA.eigenvalues i ^ k := by
  classical
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
    conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal]
  simp

theorem eigenvalue_ge_neg_one (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef) (i : V) :
    -1 ≤ hA.eigenvalues i := by
  classical
  let : Nonempty V := ⟨i⟩
  have hn : (spectrum ℝ A).Nonempty := ⟨_, hA.eigenvalues_mem_spectrum_real i⟩
  have hs : spectrum ℝ ((1:ℝ) • (1 : Matrix V V ℝ) - (-1:ℝ) • A) =
      ({(1:ℝ)} : Set ℝ) - (-1:ℝ) • Set.range hA.eigenvalues := by
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq,
      spectrum.smul_eq_smul (-1:ℝ) A hn, hA.spectrum_real_eq_range_eigenvalues]
  have hm : (1:ℝ)-(-1:ℝ)*hA.eigenvalues i ∈
      spectrum ℝ ((1:ℝ) • (1 : Matrix V V ℝ) - (-1:ℝ) • A) := by
    rw [hs]
    exact Set.mem_sub.mpr ⟨1,rfl,(-1:ℝ)*hA.eigenvalues i,
      Set.mem_smul_set.mpr ⟨hA.eigenvalues i,⟨i,rfl⟩,rfl⟩,rfl⟩
  have hp : ((1:ℝ) • (1 : Matrix V V ℝ)-(-1:ℝ) • A).PosSemidef := by
    simpa [neg_smul,sub_neg_eq_add] using hPSD
  have he := (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hp).2 hm
  change 0 ≤ (1:ℝ)-(-1:ℝ)*hA.eigenvalues i at he
  linarith only [he]

theorem trace_square_bound (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef)
    (h1 : A.trace = 0) (h3 : (A^3).trace = 0) :
    (A^2).trace ≤ 2*((Fintype.card V / 2 : ℕ):ℝ) := by
  have hfirst : ∑ i, hA.eigenvalues i = 0 := by
    have he : A.trace = ∑ i, hA.eigenvalues i := by
      simpa only [pow_one] using trace_pow_eq_sum_eigenvalues A hA 1
    exact he.symm.trans h1
  have hthird : ∑ i, hA.eigenvalues i ^ 3 = 0 := by
    rw [← trace_pow_eq_sum_eigenvalues A hA 3]
    exact h3
  rw [trace_pow_eq_sum_eigenvalues A hA 2]
  exact moment_square_bound _ (eigenvalue_ge_neg_one A hA hPSD) hfirst hthird

theorem trace_cube_zero_of_triple_zero (A : Matrix V V ℝ)
    (ht : ∀ i j k, A i j * A j k * A k i = 0) : (A^3).trace = 0 := by
  rw [show (3:ℕ) = 2+1 by decide, pow_succ, pow_two]
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  change (∑ k, (∑ j, A i j * A j k) * A k i) = 0
  simp only [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro j _
  exact ht i j k

theorem trace_square_eq_entry_square (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    (A^2).trace = ∑ i, ∑ j, A i j ^ 2 := by
  rw [pow_two]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, A i j * A j i) = ∑ j, A i j ^ 2
  apply Finset.sum_congr rfl
  intro j _
  have hs : A j i = A i j := by simpa using hA.apply i j
  rw [hs,pow_two]

/-- All odd principal submatrices will use this inequality. -/
theorem entry_square_bound (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef)
    (hd : ∀ i, A i i = 0) (ht : ∀ i j k, A i j * A j k * A k i = 0) :
    ∑ i, ∑ j, A i j ^ 2 ≤ 2*((Fintype.card V / 2 : ℕ):ℝ) := by
  rw [← trace_square_eq_entry_square A hA]
  exact trace_square_bound A hA hPSD
    (Finset.sum_eq_zero fun i _ => hd i)
    (trace_cube_zero_of_triple_zero A ht)

/-- Local degree inequality from the PSD test vector e_i - row_i(A). -/
theorem row_square_bound (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef)
    (hd : ∀ i, A i i = 0) (ht : ∀ i j k, A i j * A j k * A k i = 0)
    (i : V) : ∑ j, A i j ^ 2 ≤ 1 := by
  classical
  let e : V → ℝ := Pi.single i 1
  let u : V → ℝ := A i
  have hs (j k : V) : A j k = A k j := by simpa using hA.apply k j
  have hYu : A *ᵥ e = u := by
    funext j
    simp [e,u,hs j i]
  have hcross : e ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by
    change Pi.single i (1:ℝ) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u
    rw [single_dotProduct,one_mul]
    rfl
  have hue : u ⬝ᵥ e = 0 := by simp [e,u,hd]
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have hquad : u ⬝ᵥ (A *ᵥ u) = 0 := by
    simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    rw [← mul_assoc, hs i k]
    exact ht i j k
  have hvec : ((1 : Matrix V V ℝ)+A) *ᵥ (e-u) = e-A*ᵥu := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hYu]
    abel
  have htest := hPSD.dotProduct_mulVec_nonneg (e-u)
  rw [star_trivial,hvec] at htest
  simp only [sub_dotProduct,dotProduct_sub,hee,hue,hcross,hquad] at htest
  have hsq : u ⬝ᵥ u = ∑ j, A i j ^ 2 := by simp [u,dotProduct,pow_two]
  linarith only [htest,hsq]

omit [Fintype V] in
theorem principal_entry_square_bound (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hPSD : ((1 : Matrix V V ℝ)+A).PosSemidef)
    (hd : ∀ i, A i i = 0) (ht : ∀ i j k, A i j * A j k * A k i = 0)
    (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 ≤ 2*((S.card/2 : ℕ):ℝ) := by
  classical
  let B : Matrix S S ℝ := A.submatrix Subtype.val Subtype.val
  have hB : B.IsHermitian := hA.submatrix _
  have hI : ((1 : Matrix V V ℝ)+A).submatrix
      (Subtype.val : S → V) Subtype.val = (1 : Matrix S S ℝ)+B := by
    ext i j
    change (1 : Matrix V V ℝ) (↑i) (↑j) + A (↑i) (↑j) =
      (1 : Matrix S S ℝ) i j + A (↑i) (↑j)
    by_cases hij : i = j
    · subst j
      simp
    · have hne : (↑i : V) ≠ ↑j := fun h => hij (Subtype.ext h)
      simp [hij,hne]
  have hP := hPSD.submatrix (Subtype.val : S → V)
  rw [hI] at hP
  have h := entry_square_bound B hB hP (fun i => hd i) (fun i j k => ht i j k)
  have hrow (i : S) : (∑ j : S, B i j ^ 2) =
      ∑ j ∈ S, A (i : V) j ^ 2 := by
    change (∑ j : S, A (i : V) (j : V) ^ 2) = _
    exact Finset.sum_coe_sort S (fun j : V => A (i : V) j ^ 2)
  have hsum : (∑ i : S, ∑ j : S, B i j ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, A i j ^ 2 := by
    calc
      _ = ∑ i : S, ∑ j ∈ S, A (i : V) j ^ 2 :=
        Finset.sum_congr rfl (fun i _ => hrow i)
      _ = _ := Finset.sum_coe_sort S (fun i : V => ∑ j ∈ S, A i j ^ 2)
  rw [hsum,Fintype.card_coe] at h
  exact h

end PSDEdmonds
