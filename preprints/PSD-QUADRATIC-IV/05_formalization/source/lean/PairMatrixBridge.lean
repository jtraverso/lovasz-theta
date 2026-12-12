import RationalOddSeparation
import OAI.Combinatorics.PerfectMatching.Model

/-! Computational conversion between upper-triangular edge coordinates
and a symmetric capacity matrix. No edge or cut oracle is assumed.
The sum/cut rearrangement proofs adapt CompletePairs.lean from openai/math,
commit 231fff3d84657fd4e36282e32c099d048bbe6b68 (Apache-2.0), generalized
from real coefficients to an arbitrary additive commutative monoid. -/

open scoped BigOperators

namespace UnifiedPSD.PairMatrixBridge

open OAI.BinaryMatching

variable {n : ℕ}

def symmetricMatrix {R : Type*} [Zero R] (x : Pair n → R) (i j : Fin n) : R :=
  if h : i < j then x ⟨(i,j),h⟩ else
    if h : j < i then x ⟨(j,i),h⟩ else 0

theorem symmetricMatrix_symm {R : Type*} [Zero R] (x : Pair n → R) (i j : Fin n) :
    symmetricMatrix x i j = symmetricMatrix x j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [symmetricMatrix,h,not_lt_of_ge h.le]
  · subst j; rfl
  · simp [symmetricMatrix,h,not_lt_of_ge h.le]

@[simp] theorem symmetricMatrix_edge {R : Type*} [Zero R] (x : Pair n → R)
    (e : Pair n) : symmetricMatrix x e.val.1 e.val.2 = x e := by
  simp [symmetricMatrix,e.property]

theorem symmetricMatrix_nonneg (x : Pair n → ℚ) (hx : ∀ e, 0 ≤ x e) :
    ∀ i j, 0 ≤ symmetricMatrix x i j := by
  intro i j
  unfold symmetricMatrix
  split_ifs <;> first | exact hx _ | exact le_rfl

theorem sum_pairs {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    (∑ e : Pair n, f e.val.1 e.val.2) = ∑ i, ∑ j, if i < j then f i j else 0 := by
  let s : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => ij.1 < ij.2)
  have hs : ∀ ij : Fin n × Fin n, ij ∈ s ↔ ij.1 < ij.2 := by simp [s]
  rw [← Finset.sum_subtype s hs (fun ij => f ij.1 ij.2)]
  rw [show s = Finset.univ.filter (fun ij => ij.1 < ij.2) from rfl,
    Finset.sum_filter,Fintype.sum_prod_type]

def cross (S : Finset (Fin n)) (e : Pair n) : Prop :=
  (e.val.1 ∈ S ∧ e.val.2 ∉ S) ∨ (e.val.1 ∉ S ∧ e.val.2 ∈ S)

instance (S : Finset (Fin n)) (e : Pair n) : Decidable (cross S e) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def cut {R : Type*} [AddCommMonoid R] (x : Pair n → R) (S : Finset (Fin n)) : R :=
  ∑ e, if cross S e then x e else 0

theorem cut_from_symmetric {R : Type*} [AddCommMonoid R]
    (f : Fin n → Fin n → R) (hf : ∀ i j, f i j = f j i) (S : Finset (Fin n)) :
    cut (fun e => f e.val.1 e.val.2) S = ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j := by
  change (∑ e : Pair n, if (e.val.1∈S ∧ e.val.2∉S) ∨
    (e.val.1∉S ∧ e.val.2∈S) then f e.val.1 e.val.2 else 0) = _
  rw [sum_pairs (fun i j => if (i∈S ∧ j∉S) ∨ (i∉S ∧ j∈S) then f i j else 0)]
  have he (i j : Fin n) :
      (if i < j then (if (i∈S ∧ j∉S) ∨ (i∉S ∧ j∈S) then f i j else 0) else 0) =
        (if i < j ∧ i∈S ∧ j∉S then f i j else 0) +
        (if i < j ∧ i∉S ∧ j∈S then f i j else 0) := by
    by_cases hij : i < j <;> by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hij,hi,hj]
  simp_rw [he,Finset.sum_add_distrib]
  have hswap : (∑ i,∑ j,if i < j ∧ i∉S ∧ j∈S then f i j else 0) =
      ∑ i,∑ j,if j < i ∧ i∈S ∧ j∉S then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hf j i]
    by_cases hij : j < i <;> by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hij,hi,hj]
  rw [hswap,← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have hterm (i j : Fin n) :
      (if i < j ∧ i∈S ∧ j∉S then f i j else 0) +
        (if j < i ∧ i∈S ∧ j∉S then f i j else 0) =
        if i∈S ∧ j∉S then f i j else 0 := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h,not_lt_of_ge h.le]
    · subst j; simp
    · simp [h,not_lt_of_ge h.le]
  simp_rw [hterm]
  have hS : S = Finset.univ.filter (fun i => i∈S) := by ext i; simp
  have hSc : Sᶜ = Finset.univ.filter (fun j => j∉S) := by ext j; simp
  conv_rhs => rw [hS]; rw [Finset.sum_filter]
  simp only [ite_and]
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : i∈S
  · simp only [hi,ite_true]
    rw [← hS,hSc,Finset.sum_filter]
  · simp only [hi,ite_false,Finset.sum_const_zero]

theorem matrix_cut_eq (x : Pair n → ℚ) (S : Finset (Fin n)) :
    RationalOddSeparation.cutValue (symmetricMatrix x) S = cut x S := by
  simpa only [symmetricMatrix_edge,RationalOddSeparation.cutValue] using
    (cut_from_symmetric (symmetricMatrix x) (symmetricMatrix_symm x) S).symm

def oddSeparator (x : Pair n → ℚ) (threshold : ℚ) : Option (Finset (Fin n)) :=
  RationalOddSeparation.separate (symmetricMatrix x) Finset.univ threshold

theorem oddSeparator_none_iff (x : Pair n → ℚ) (hx : ∀ e, 0 ≤ x e)
    (heven : Even n) (hn : 2 ≤ n) (threshold : ℚ) :
    oddSeparator x threshold = none ↔
      ∀ S : Finset (Fin n), Odd S.card → threshold ≤ cut x S := by
  simpa only [oddSeparator, OAI.BinaryMatching.OddCutParity.OddSide,
    Finset.inter_univ,matrix_cut_eq] using
    RationalOddSeparation.separate_none_iff (symmetricMatrix x)
      (symmetricMatrix_nonneg x hx) (symmetricMatrix_symm x) Finset.univ
      (by simpa using heven) (by simpa using hn) threshold

theorem oddSeparator_some_spec (x : Pair n → ℚ) (hx : ∀ e, 0 ≤ x e)
    (heven : Even n) (hn : 2 ≤ n) (threshold : ℚ) (S : Finset (Fin n))
    (hS : oddSeparator x threshold = some S) : Odd S.card ∧ cut x S < threshold := by
  simpa only [OAI.BinaryMatching.OddCutParity.OddSide,Finset.inter_univ,matrix_cut_eq] using
    RationalOddSeparation.separate_some_spec (symmetricMatrix x)
      (symmetricMatrix_nonneg x hx) (symmetricMatrix_symm x) Finset.univ
      (by simpa using heven) (by simpa using hn) threshold S hS

end UnifiedPSD.PairMatrixBridge
