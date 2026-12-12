import RationalPairSelection

/-! # Geometric realization of any maximizing coordinate pair

The pair is allowed to come from any verified selector. The hypotheses are
its actual indices and its scalar domination of every other coordinate pair;
no real maximizer is supplied as an input.
-/

namespace UnifiedPSD.RationalMaximizingPair

open RationalPairSelection PairRationalOracle RationalDiagonalMaximum
  FiniteCoordinatePairs DiagonalCouplingSupport TwoCoordinateRational

noncomputable section

/-- All five squared-coordinate fields and the value of an arbitrary
maximizing pair are realized by one global optimizer on the two unit spheres. -/
theorem pair_realized_of_dominating {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (hn : 2 ≤ n)
    (i j : Fin n) (hij : i < j)
    (hdom : ∀ k l : Fin n, k < l →
      (pairOracle (a k) (a l) (b k) (b l) c).value ≤
        (pairOracle (a i) (a j) (b i) (b j) c).value) :
    ∃ w : RationalMaximum a b c,
      w.uSquares = rationalPairLift i j
        (pairOracle (a i) (a j) (b i) (b j) c).u₁sq
        (pairOracle (a i) (a j) (b i) (b j) c).u₂sq ∧
      w.vSquares = rationalPairLift i j
        (pairOracle (a i) (a j) (b i) (b j) c).v₁sq
        (pairOracle (a i) (a j) (b i) (b j) c).v₂sq ∧
      w.couplingSquare = (pairOracle (a i) (a j) (b i) (b j) c).dotsq ∧
      w.value = (pairOracle (a i) (a j) (b i) (b j) c).value := by
  obtain ⟨pairWitness, hu₁, hu₂, hv₁, hv₂, hd, hvalue⟩ :=
    pairOracle_realized (a i) (a j) (b i) (b j) c
  obtain ⟨k, hk⟩ := selectPair_exists a b c hn
  obtain ⟨optimumWitness, _, _, _, hglobal⟩ := selectPair_realized a b c hn k hk
  obtain ⟨k₁, k₂, hklt, hkc⟩ := (mem_indexedPairTable_iff a b c k).mp
    (selectPair_mem a b c k hk)
  have hvalue_le : optimumWitness.value ≤ pairWitness.value := by
    rw [hglobal, hvalue, hkc]
    exact hdom k₁ k₂ hklt
  let U := liftPair i j pairWitness.u
  let W := liftPair i j pairWitness.v
  have hU : normSq U = 1 := (liftPair_norm i j hij.ne pairWitness.u).trans pairWitness.u_unit
  have hW : normSq W = 1 := (liftPair_norm i j hij.ne pairWitness.v).trans pairWitness.v_unit
  have hattained : objective (fun l => (a l : ℝ)) (fun l => (b l : ℝ))
      (fun _ => 1) c U W = (pairWitness.value : ℝ) := by
    rw [liftPair_objective _ _ _ i j hij.ne]
    exact pairWitness.attained
  have hmax : ∀ x y : Fin n → ℝ, normSq x = 1 → normSq y = 1 →
      objective (fun l => (a l : ℝ)) (fun l => (b l : ℝ))
        (fun _ => 1) c x y ≤ (pairWitness.value : ℝ) := by
    intro x y hx hy
    exact (optimumWitness.maximal x y hx hy).trans (by exact_mod_cast hvalue_le)
  refine ⟨{ u := U
            v := W
            u_unit := hU
            v_unit := hW
            uSquares := rationalPairLift i j pairWitness.u₁sq pairWitness.u₂sq
            vSquares := rationalPairLift i j pairWitness.v₁sq pairWitness.v₂sq
            couplingSquare := pairWitness.dotsq
            value := pairWitness.value
            u_sq := ?_
            v_sq := ?_
            coupling_sq := ?_
            attained := hattained
            maximal := hmax }, ?_, ?_, hd, hvalue⟩
  · intro d
    by_cases hdi : d = i
    · simp [U, liftPair, rationalPairLift, hdi, pairWitness.u₁_value]
    · by_cases hdj : d = j
      · simp [U, liftPair, rationalPairLift, hdj, Ne.symm hij.ne, pairWitness.u₂_value]
      · simp [U, liftPair, rationalPairLift, hdi, hdj]
  · intro d
    by_cases hdi : d = i
    · simp [W, liftPair, rationalPairLift, hdi, pairWitness.v₁_value]
    · by_cases hdj : d = j
      · simp [W, liftPair, rationalPairLift, hdj, Ne.symm hij.ne, pairWitness.v₂_value]
      · simp [W, liftPair, rationalPairLift, hdi, hdj]
  · rw [liftPair_coupling i j hij.ne]
    exact pairWitness.dot_value
  · simp only [hu₁, hu₂]
  · simp only [hv₁, hv₂]

end
end UnifiedPSD.RationalMaximizingPair
