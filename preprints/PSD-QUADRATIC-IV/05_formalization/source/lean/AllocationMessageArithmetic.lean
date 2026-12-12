import AllocationMessages
import CommonDenominatorBounds

/-! # Common denominator preservation and magnitude bounds of the actual messages -/

open scoped BigOperators

namespace UnifiedPSD.AllocationMessageArithmetic

open AllocationMessages CommonDenominatorBounds

variable {V K : Type*} [DecidableEq V]

theorem blockMessage_scaled (D : ℕ) (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 : V → ℚ)
    (hlocal : ∀ S ∈ blockStates B p t, ScaledIntegral D (localValue S))
    (h0 : ∀ v ∈ B.erase p, ScaledIntegral D (F0 v))
    (h1 : ∀ v ∈ B.erase p, ScaledIntegral D (F1 v)) :
    ScaledIntegral D (blockMessage B p hp t localValue F0 F1) := by
  obtain ⟨S,hS,he⟩ := blockMessage_attained B p hp t localValue F0 F1
  rw [he]
  apply (hlocal S hS).add
  apply scaledIntegral_sum
  intro v hv
  split_ifs
  · exact h1 v hv
  · exact h0 v hv

theorem blockMessage_bounds (B : Finset V) (p : V) (hp : p ∈ B) (t : Bool)
    (localValue : Finset V → ℚ) (F0 F1 childBound : V → ℚ) (localBound : ℚ)
    (hlocal : ∀ S ∈ blockStates B p t, 0 ≤ localValue S ∧ localValue S ≤ localBound)
    (h0 : ∀ v ∈ B.erase p, 0 ≤ F0 v ∧ F0 v ≤ childBound v)
    (h1 : ∀ v ∈ B.erase p, 0 ≤ F1 v ∧ F1 v ≤ childBound v) :
    0 ≤ blockMessage B p hp t localValue F0 F1 ∧
      blockMessage B p hp t localValue F0 F1 ≤ localBound + ∑ v ∈ B.erase p,childBound v := by
  obtain ⟨S,hS,he⟩ := blockMessage_attained B p hp t localValue F0 F1
  rw [he]
  constructor
  · apply add_nonneg (hlocal S hS).1
    apply Finset.sum_nonneg
    intro v hv
    split_ifs
    · exact (h1 v hv).1
    · exact (h0 v hv).1
  · apply add_le_add (hlocal S hS).2
    apply Finset.sum_le_sum
    intro v hv
    split_ifs
    · exact (h1 v hv).2
    · exact (h0 v hv).2

section Vertex

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem vertexBusy_scaled (D : ℕ) (G0 : K → ℚ)
    (h0 : ∀ B, ScaledIntegral D (G0 B)) : ScaledIntegral D (vertexBusy G0) :=
  scaledIntegral_sum Finset.univ D G0 (fun B _ => h0 B)

theorem vertexFree_scaled (D : ℕ) (G0 G1 : K → ℚ)
    (h0 : ∀ B, ScaledIntegral D (G0 B)) (h1 : ∀ B, ScaledIntegral D (G1 B)) :
    ScaledIntegral D (vertexFree G0 G1) := by
  obtain ⟨choice,he⟩ := vertexFree_attained G0 G1
  rw [he]
  apply scaledIntegral_sum
  intro B _
  split_ifs
  · exact h1 B
  · exact h0 B

theorem vertexFree_bounds (G0 G1 bound : K → ℚ)
    (h0 : ∀ B, 0 ≤ G0 B ∧ G0 B ≤ bound B)
    (h1 : ∀ B, 0 ≤ G1 B ∧ G1 B ≤ bound B) :
    0 ≤ vertexFree G0 G1 ∧ vertexFree G0 G1 ≤ ∑ B,bound B := by
  obtain ⟨choice,he⟩ := vertexFree_attained G0 G1
  rw [he]
  constructor
  · apply Finset.sum_nonneg
    intro B _
    split_ifs
    · exact (h1 B).1
    · exact (h0 B).1
  · apply Finset.sum_le_sum
    intro B _
    split_ifs
    · exact (h1 B).2
    · exact (h0 B).2

end Vertex

end UnifiedPSD.AllocationMessageArithmetic
