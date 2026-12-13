import GraphMatrixCut

/-! # Rational-entry invariants for real matrices -/

namespace UnifiedPSD.RationalMatrixEntries

noncomputable section

def RationalEntries {I J : Type*} (M : Matrix I J ℝ) : Prop :=
  ∀ i j, ∃ q : ℚ, M i j = (q : ℝ)

variable {I J : Type*}

theorem RationalEntries.zero : RationalEntries (0 : Matrix I J ℝ) := by
  intro i j
  exact ⟨0, by simp⟩

theorem RationalEntries.add {M N : Matrix I J ℝ}
    (hM : RationalEntries M) (hN : RationalEntries N) : RationalEntries (M + N) := by
  intro i j
  obtain ⟨q, hq⟩ := hM i j
  obtain ⟨r, hr⟩ := hN i j
  exact ⟨q + r, by simp [hq, hr]⟩

theorem RationalEntries.sub {M N : Matrix I J ℝ}
    (hM : RationalEntries M) (hN : RationalEntries N) : RationalEntries (M - N) := by
  intro i j
  obtain ⟨q, hq⟩ := hM i j
  obtain ⟨r, hr⟩ := hN i j
  exact ⟨q - r, by simp [hq, hr]⟩

theorem RationalEntries.exists_matrix {M : Matrix I J ℝ} (hM : RationalEntries M) :
    ∃ Q : Matrix I J ℚ, ∀ i j, M i j = (Q i j : ℝ) := by
  choose Q hQ using hM
  exact ⟨Q, hQ⟩

theorem rationalEntries_cast (Q : Matrix I J ℚ) :
    RationalEntries (fun i j => (Q i j : ℝ)) := fun i j => ⟨Q i j, rfl⟩

theorem rationalEntries_finset_sum {K : Type*} (s : Finset K)
    (M : K → Matrix I J ℝ) (hM : ∀ k ∈ s, RationalEntries (M k)) :
    RationalEntries (∑ k ∈ s, M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RationalEntries.zero : RationalEntries (0 : Matrix I J ℝ))
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks]
    exact (hM k (by simp)).add (ih (fun j hj => hM j (by simp [hj])))

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem RationalEntries.mask {M : Matrix V V ℝ} (hM : RationalEntries M)
    (S : Finset V) : RationalEntries (GraphMatrixCut.mask M S) := by
  intro i j
  rw [GraphMatrixCut.mask_entry]
  split
  · exact hM i j
  · exact ⟨0, by simp⟩

end

end UnifiedPSD.RationalMatrixEntries
