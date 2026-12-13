import RationalPairEnumeration
import RationalDiagonalMaximum
import Mathlib.Data.List.MinMax

/-! # Executable selection and reconstruction of the best coordinate pair

The selector is an actual finite rational program: it evaluates each unordered
pair once and takes the first maximizer. The theorem connects its full output
to a global real maximizer. Machine-time complexity is established separately;
this module makes no unit-cost-to-bit-cost inference.
-/

namespace UnifiedPSD.RationalPairSelection

open RationalPairEnumeration PairRationalOracle RationalDiagonalMaximum
  FiniteCoordinatePairs DiagonalCouplingSupport DiagonalCouplingMaximum
  TwoCoordinateRational

structure Candidate (n : ℕ) where
  first : Fin n
  second : Fin n
  data : PairData

def decodeCandidate {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) :
    List (Fin n) → Option (Candidate n)
  | [i, j] => some ⟨i, j, pairOracle (a i) (a j) (b i) (b j) c⟩
  | _ => none

def indexedPairTable {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) : List (Candidate n) :=
  (coordinatePairs n).filterMap (decodeCandidate a b c)

def selectPair {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) : Option (Candidate n) :=
  (indexedPairTable a b c).argmax (fun k => k.data.value)

theorem mem_indexedPairTable_iff {n : ℕ} (a b : Fin n → ℚ) (c : ℚ)
    (k : Candidate n) : k ∈ indexedPairTable a b c ↔
      ∃ i j, i < j ∧ k = ⟨i, j, pairOracle (a i) (a j) (b i) (b j) c⟩ := by
  constructor
  · intro hk
    obtain ⟨l, hl, heq⟩ := List.mem_filterMap.mp hk
    obtain ⟨i, j, hij, rfl⟩ := coordinatePairs_valid hl
    refine ⟨i, j, hij, ?_⟩
    exact (Option.some.inj heq).symm
  · rintro ⟨i, j, hij, rfl⟩
    exact List.mem_filterMap.mpr ⟨[i, j], pair_mem_coordinatePairs i j hij, rfl⟩

theorem indexedPairTable_length {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) :
    (indexedPairTable a b c).length = n.choose 2 := by
  rw [← coordinatePairs_length n]
  unfold indexedPairTable
  rw [List.length_filterMap_eq_countP]
  apply List.countP_eq_length.mpr
  intro l hl
  obtain ⟨i, j, _, rfl⟩ := coordinatePairs_valid hl
  simp [decodeCandidate]

theorem selectPair_exists {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (hn : 2 ≤ n) :
    ∃ k, selectPair a b c = some k := by
  have hne : indexedPairTable a b c ≠ [] := by
    have hmem : (⟨⟨0, by omega⟩, ⟨1, by omega⟩,
        pairOracle (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)
          (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) c⟩ : Candidate n) ∈
          indexedPairTable a b c :=
      (mem_indexedPairTable_iff a b c _).mpr ⟨_, _, by norm_num, rfl⟩
    intro heq
    simp [heq] at hmem
  cases h : selectPair a b c with
  | none => exact False.elim (hne (List.argmax_eq_none.mp h))
  | some k => exact ⟨k, rfl⟩

theorem selectPair_mem {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (k : Candidate n)
    (hk : selectPair a b c = some k) : k ∈ indexedPairTable a b c :=
  List.argmax_mem hk

theorem selectPair_dominates {n : ℕ} (a b : Fin n → ℚ) (c : ℚ)
    (k : Candidate n) (hk : selectPair a b c = some k)
    (i j : Fin n) (hij : i < j) :
    (pairOracle (a i) (a j) (b i) (b j) c).value ≤ k.data.value := by
  exact List.le_of_mem_argmax (f := fun q : Candidate n => q.data.value)
    ((mem_indexedPairTable_iff a b c _).mpr ⟨i, j, hij, rfl⟩) hk

/-- Every output field of the computed best pair is realized by one global
maximizer of the arbitrary rational diagonal-coupled objective. -/
theorem selectPair_realized {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (hn : 2 ≤ n)
    (k : Candidate n) (hk : selectPair a b c = some k) :
    ∃ w : RationalMaximum a b c,
      w.uSquares = rationalPairLift k.first k.second k.data.u₁sq k.data.u₂sq ∧
      w.vSquares = rationalPairLift k.first k.second k.data.v₁sq k.data.v₂sq ∧
      w.couplingSquare = k.data.dotsq ∧ w.value = k.data.value := by
  obtain ⟨i, j, hij, rfl⟩ := (mem_indexedPairTable_iff a b c k).mp
    (selectPair_mem a b c k hk)
  obtain ⟨w, hu₁, hu₂, hv₁, hv₂, hd, hvalue⟩ :=
    pairOracle_realized (a i) (a j) (b i) (b j) c
  let U := liftPair i j w.u
  let W := liftPair i j w.v
  have hU : normSq U = 1 := (liftPair_norm i j hij.ne w.u).trans w.u_unit
  have hW : normSq W = 1 := (liftPair_norm i j hij.ne w.v).trans w.v_unit
  have hattained : objective (fun l => (a l : ℝ)) (fun l => (b l : ℝ))
      (fun _ => 1) c U W = (w.value : ℝ) := by
    rw [liftPair_objective _ _ _ i j hij.ne]
    exact w.attained
  have hmax : ∀ x y : Fin n → ℝ, normSq x = 1 → normSq y = 1 →
      objective (fun l => (a l : ℝ)) (fun l => (b l : ℝ))
        (fun _ => 1) c x y ≤ (w.value : ℝ) := by
    let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨u₀, v₀, hu₀, hv₀, hs, hm⟩ := exists_two_coordinate_maximum
      (fun l => (a l : ℝ)) (fun l => (b l : ℝ)) (fun _ => 1) c
    obtain ⟨k, l, hkl, huk, hvk⟩ := exists_pair_cover u₀ v₀ (by simpa using hn) hs
    have hsorted : ∃ k l : Fin n, k < l ∧
        (∀ d, d ≠ k → d ≠ l → u₀ d = 0) ∧
        (∀ d, d ≠ k → d ≠ l → v₀ d = 0) := by
      rcases lt_or_gt_of_ne hkl with h | h
      · exact ⟨k, l, h, huk, hvk⟩
      · exact ⟨l, k, h, fun d hd₁ hd₂ => huk d hd₂ hd₁,
          fun d hd₁ hd₂ => hvk d hd₂ hd₁⟩
    obtain ⟨k, l, hkl, huk, hvk⟩ := hsorted
    obtain ⟨z, _, _, _, _, _, hz⟩ := pairOracle_realized (a k) (a l) (b k) (b l) c
    have h₀ : objective (fun d => (a d : ℝ)) (fun d => (b d : ℝ))
        (fun _ => 1) c u₀ v₀ ≤ (z.value : ℝ) := by
      rw [objective_on_pair _ _ _ k l hkl.ne u₀ v₀ huk hvk]
      exact z.maximal _ _ ((restrictPair_norm k l hkl.ne u₀ huk).symm.trans hu₀)
        ((restrictPair_norm k l hkl.ne v₀ hvk).symm.trans hv₀)
    have hval : z.value ≤ w.value := by
      rw [hz, hvalue]
      exact selectPair_dominates a b c _ hk k l hkl
    intro x y hx hy
    exact (hm x y hx hy).trans (h₀.trans (by exact_mod_cast hval))
  refine ⟨{ u := U
            v := W
            u_unit := hU
            v_unit := hW
            uSquares := rationalPairLift i j w.u₁sq w.u₂sq
            vSquares := rationalPairLift i j w.v₁sq w.v₂sq
            couplingSquare := w.dotsq
            value := w.value
            u_sq := ?_
            v_sq := ?_
            coupling_sq := ?_
            attained := hattained
            maximal := hmax }, ?_, ?_, hd, hvalue⟩
  · intro d
    by_cases hdi : d = i
    · simp [U, liftPair, rationalPairLift, hdi, w.u₁_value]
    · by_cases hdj : d = j
      · simp [U, liftPair, rationalPairLift, hdj, Ne.symm hij.ne, w.u₂_value]
      · simp [U, liftPair, rationalPairLift, hdi, hdj]
  · intro d
    by_cases hdi : d = i
    · simp [W, liftPair, rationalPairLift, hdi, w.v₁_value]
    · by_cases hdj : d = j
      · simp [W, liftPair, rationalPairLift, hdj, Ne.symm hij.ne, w.v₂_value]
      · simp [W, liftPair, rationalPairLift, hdi, hdj]
  · rw [liftPair_coupling i j hij.ne]
    exact w.dot_value
  · simp only [hu₁, hu₂]
  · simp only [hv₁, hv₂]

end UnifiedPSD.RationalPairSelection
