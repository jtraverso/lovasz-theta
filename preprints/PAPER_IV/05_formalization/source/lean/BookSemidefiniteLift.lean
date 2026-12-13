import BookElliptopeHull
import GraphNormalization

/-! The explicit lift (3.7): one PSD matrix of order three per coordinate pair. -/

open scoped BigOperators
namespace UnifiedPSD.BookSemidefiniteLift
open BookPairImages BookElliptopeHull TrianglePlanarHull GraphNormalization
  BookGraphCoordinates BookPoisson

noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def homogeneousImage (i j : Coordinate (ι := ι)) (w : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : EdgeVector (ι := ι)
  | none => (w + M 1 2) / 2
  | some (.inl k) => if Sum.inr k = i then (w + M 0 1) / 2 else
      if Sum.inr k = j then (w - M 0 1) / 2 else 0
  | some (.inr k) => if Sum.inr k = i then (w + M 0 2) / 2 else
      if Sum.inr k = j then (w - M 0 2) / 2 else 0

def HasLift (z : EdgeVector (ι := ι)) : Prop :=
  ∃ (w : Pair (ι := ι) → ℝ) (M : Pair (ι := ι) → Matrix (Fin 3) (Fin 3) ℝ),
    (∀ P, (M P).PosSemidef) ∧ (∀ P k, M P k k = w P) ∧
    ∑ P, w P = 1 ∧ z = ∑ P, homogeneousImage P.val.1 P.val.2 (w P) (M P)

omit [Fintype ι] in
theorem homogeneousImage_scaled (i j : Coordinate (ι := ι)) (w : ℝ) (p : Triple) :
    homogeneousImage i j w (w • correlationMatrix p) = w • pairImage i j p := by
  ext e
  cases e with
  | none => simp [homogeneousImage, pairImage, correlationMatrix]; ring
  | some e => cases e with
    | inl k =>
      simp only [homogeneousImage, pairImage, Pi.smul_apply, smul_eq_mul, correlationMatrix]
      split_ifs <;> simp <;> ring
    | inr k =>
      simp only [homogeneousImage, pairImage, Pi.smul_apply, smul_eq_mul, correlationMatrix]
      split_ifs <;> simp <;> ring

omit [Fintype ι] in
/-- Normalization covers zero-weight blocks as well as positive ones. -/
theorem homogeneous_normalization (i j : Coordinate (ι := ι)) (w : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.PosSemidef) (hd : ∀ k, M k k = w) :
    0 ≤ w ∧ ∃ p ∈ elliptope, homogeneousImage i j w M = w • pairImage i j p := by
  have hw : 0 ≤ w := (hd 0) ▸ hM.diag_nonneg (i := 0)
  let R := normalizedMatrix M
  let p : Triple := ![R 0 1, R 0 2, R 1 2]
  have hR : R.PosSemidef := normalizedMatrix_posSemidef M hM
  have hRd (k : Fin 3) : R k k = 1 := normalizedMatrix_diag M hM k
  have hRs (k l : Fin 3) : R k l = R l k := by
    have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A l k) hR.isHermitian.eq
    simpa using he
  have hRp : correlationMatrix p = R := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [correlationMatrix, p, hRd, hRs 1 0, hRs 2 0, hRs 2 1]
  have hf (k l : Fin 3) : M k l = w * R k l := by
    have he := normalizedMatrix_factorization M hM k l
    rw [hd k, hd l, Real.mul_self_sqrt hw] at he
    exact he
  have hscale : M = w • correlationMatrix p := by
    rw [hRp]
    ext k l
    exact hf k l
  refine ⟨hw, p, ?_, by rw [hscale]; exact homogeneousImage_scaled i j w p⟩
  change (correlationMatrix p).PosSemidef
  rw [hRp]
  exact hR

/-- The literal feasible matrices and diagonal weights in (3.7) project
exactly onto the convexified quadratic image, including zero weights. -/
theorem convexImage_iff_lift (z : EdgeVector (ι := ι)) :
    z ∈ convexImage ↔ HasLift z := by
  rw [convexImage_eq_elliptope_hull,
    FiniteConvexUnion.hull_eq_mixture component component_nonempty component_convex]
  constructor
  · rintro ⟨w, hw, x, hx, he⟩
    choose p hp hxvalue using hx
    refine ⟨w, fun P => w P • correlationMatrix (p P),
      fun P => (hp P).smul (hw.1 P), ?_, hw.2, ?_⟩
    · intro P k
      fin_cases k <;> simp [correlationMatrix]
    · rw [he]
      apply Finset.sum_congr rfl
      intro P _
      rw [homogeneousImage_scaled, hxvalue P]
  · rintro ⟨w, M, hM, hd, hw, he⟩
    have hn := fun P => homogeneous_normalization P.val.1 P.val.2 (w P) (M P) (hM P) (hd P)
    choose p hp hf using fun P => (hn P).2
    refine ⟨w, ⟨fun P => (hn P).1, hw⟩, fun P => pairImage P.val.1 P.val.2 (p P),
      fun P => ⟨p P, hp P, rfl⟩, ?_⟩
    rw [he]
    exact Finset.sum_congr rfl (fun P _ => hf P)

/-- The displayed lift uses one scalar weight and nine matrix entries per pair. -/
abbrev ScalarVariables := Pair (ι := ι) × Option (Fin 3 × Fin 3)

omit [LinearOrder ι] in
theorem scalar_variable_count :
    Fintype.card (ScalarVariables (ι := ι)) = 10 * (Fintype.card ι + 2).choose 2 := by
  simp [ScalarVariables, number_of_pairs, Nat.mul_comm]

omit [LinearOrder ι] in
theorem scalar_variable_quadratic_bound :
    Fintype.card (ScalarVariables (ι := ι)) ≤ 10 * (Fintype.card ι + 2) ^ 2 := by
  have hcard : Fintype.card (Pair (ι := ι)) ≤ Fintype.card (BookVertex ι × BookVertex ι) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool] at hcard
  rw [number_of_pairs] at hcard
  rw [scalar_variable_count]
  gcongr
  simpa [BookVertex, pow_two, Nat.add_comm] using hcard

end
end UnifiedPSD.BookSemidefiniteLift
