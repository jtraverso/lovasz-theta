import FiniteCoordinatePairs

/-!
# A rational optimizer for the finite diagonal-coupled objective

The real global support reduction is followed by the proved rational pair
oracle. Thus the rational value and squared coordinates are obtained from
arbitrary rational diagonal data, with no assumed candidate or optimizer.
-/

namespace UnifiedPSD.RationalDiagonalMaximum

open DiagonalCouplingSupport DiagonalCouplingMaximum FiniteCoordinatePairs
  TwoCoordinateRational

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rationalPairLift (i j : ι) (x y : ℚ) : ι → ℚ :=
  fun k => if k = i then x else if k = j then y else 0

structure RationalMaximum (a b : ι → ℚ) (c : ℚ) where
  u : ι → ℝ
  v : ι → ℝ
  u_unit : normSq u = 1
  v_unit : normSq v = 1
  uSquares : ι → ℚ
  vSquares : ι → ℚ
  couplingSquare : ℚ
  value : ℚ
  u_sq : ∀ i, (u i) ^ 2 = (uSquares i : ℝ)
  v_sq : ∀ i, (v i) ^ 2 = (vSquares i : ℝ)
  coupling_sq : (coupling (fun _ => 1) u v) ^ 2 = (couplingSquare : ℝ)
  attained : objective (fun i => (a i : ℝ)) (fun i => (b i : ℝ))
    (fun _ => 1) c u v = (value : ℝ)
  maximal : ∀ x y : ι → ℝ, normSq x = 1 → normSq y = 1 →
    objective (fun i => (a i : ℝ)) (fun i => (b i : ℝ))
      (fun _ => 1) c x y ≤ (value : ℝ)

theorem exists_rational_maximum (a b : ι → ℚ) (c : ℚ)
    (hdim : 2 ≤ Fintype.card ι) : Nonempty (RationalMaximum a b c) := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀, v₀, hu₀, hv₀, hs, hm⟩ := exists_two_coordinate_maximum
    (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) (fun _ => 1) c
  obtain ⟨i, j, hij, hui, hvi⟩ := exists_pair_cover u₀ v₀ hdim hs
  obtain ⟨w⟩ := exists_rational_pair (a i) (a j) (b i) (b j) c
  let U := liftPair i j w.u
  let V := liftPair i j w.v
  have hU : normSq U = 1 := (liftPair_norm i j hij w.u).trans w.u_unit
  have hV : normSq V = 1 := (liftPair_norm i j hij w.v).trans w.v_unit
  have hvalue : objective (fun k => (a k : ℝ)) (fun k => (b k : ℝ))
      (fun _ => 1) c U V = (w.value : ℝ) := by
    rw [liftPair_objective _ _ _ i j hij]
    exact w.attained
  have h₀ : objective (fun k => (a k : ℝ)) (fun k => (b k : ℝ))
      (fun _ => 1) c u₀ v₀ ≤ (w.value : ℝ) := by
    rw [objective_on_pair _ _ _ i j hij u₀ v₀ hui hvi]
    apply w.maximal
    · exact (restrictPair_norm i j hij u₀ hui).symm.trans hu₀
    · exact (restrictPair_norm i j hij v₀ hvi).symm.trans hv₀
  refine ⟨{ u := U
            v := V
            u_unit := hU
            v_unit := hV
            uSquares := rationalPairLift i j w.u₁sq w.u₂sq
            vSquares := rationalPairLift i j w.v₁sq w.v₂sq
            couplingSquare := w.dotsq
            value := w.value
            u_sq := ?_
            v_sq := ?_
            coupling_sq := ?_
            attained := hvalue
            maximal := fun x y hx hy => (hm x y hx hy).trans h₀ }⟩
  · intro k
    by_cases hki : k = i
    · simp [U, liftPair, rationalPairLift, hki, w.u₁_value]
    · by_cases hkj : k = j
      · simp [U, liftPair, rationalPairLift, hkj, Ne.symm hij, w.u₂_value]
      · simp [U, liftPair, rationalPairLift, hki, hkj]
  · intro k
    by_cases hki : k = i
    · simp [V, liftPair, rationalPairLift, hki, w.v₁_value]
    · by_cases hkj : k = j
      · simp [V, liftPair, rationalPairLift, hkj, Ne.symm hij, w.v₂_value]
      · simp [V, liftPair, rationalPairLift, hki, hkj]
  · rw [liftPair_coupling i j hij]
    exact w.dot_value

end

end UnifiedPSD.RationalDiagonalMaximum
