import BookDirect

/-! Full rational squared-entry output of the executable book oracle. -/
namespace UnifiedPSD.BookDirectMatrix
open BookDirect BookGraphCoordinates BookRationalOracle BookPoisson GraphAllocation

def squaredMatrix {m : ℕ} (o : Output m) : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℚ :=
  fun u v => if u = v then 1 else
    match u,v with
    | .inl false,.inl true => o.z none
    | .inl true,.inl false => o.z none
    | .inl false,.inr i => o.z (some (.inl i))
    | .inr i,.inl false => o.z (some (.inl i))
    | .inl true,.inr i => o.z (some (.inr i))
    | .inr i,.inl true => o.z (some (.inr i))
    | _,_ => 0

theorem squaredMatrix_correct {m : ℕ} (o : Output m)
    (R : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ)
    (hR : SupportedCorrelation bookGraph R)
    (hz : ∀ e,rawSquares R e = (o.z e : ℝ)) (u v : BookVertex (Fin m)) :
    R u v ^ 2 = (squaredMatrix o u v : ℝ) := by
  by_cases huv : u = v
  · subst v
    simp [squaredMatrix,hR.2.1]
  · unfold squaredMatrix
    rw [ite_eq_right huv]
    rcases u with u | u <;> rcases v with v | v
    · cases u <;> cases v
      · exact False.elim (huv rfl)
      · simpa only [rawSquares,firstHub,secondHub] using hz none
      · rw [GraphReciprocal.supported_symmetric bookGraph R hR]
        simpa only [rawSquares,firstHub,secondHub] using hz none
      · exact False.elim (huv rfl)
    · cases u
      · simpa only [rawSquares,firstHub] using hz (some (.inl v))
      · simpa only [rawSquares,secondHub] using hz (some (.inr v))
    · cases v
      · rw [GraphReciprocal.supported_symmetric bookGraph R hR]
        simpa only [rawSquares,firstHub] using hz (some (.inl u))
      · rw [GraphReciprocal.supported_symmetric bookGraph R hR]
        simpa only [rawSquares,secondHub] using hz (some (.inr u))
    · rw [hR.2.2 _ _ huv (by simp [bookGraph])]
      norm_num

end UnifiedPSD.BookDirectMatrix
