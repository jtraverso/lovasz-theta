import ConcreteGraphMessageHeight

/-! # Uniform heights of every rational squared entry returned by the optimizer

Assembly only selects entries from local outputs or inserts zero and one.
Consequently output-coordinate heights do not grow with the block tree.
-/

namespace UnifiedPSD.ConcreteGraphOutputHeight
open RationalHeightBounds PairRationalOracle RationalPairSelection
open RationalDiagonalMaximum BookValueScale BookPoisson BookGraphCoordinates
open GraphClassAlgorithm ConcreteGraphOptimizer GraphComputedFastDP ComputableLocalModel

theorem output_squares_bits {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) (L : ℕ)
    (ha : ∀ i,BitsBound (a i) L) (hb : ∀ i,BitsBound (b i) L)
    (hc : BitsBound c L) (e : BookEdge (Fin m)) :
    BitsBound ((BookDirect.output a b c).z e) (64*(L+1)) := by
  obtain ⟨k,hk⟩ := selectPair_exists (BookDirect.pad a) (BookDirect.pad b) c (by omega)
  obtain ⟨i,j,_,rfl⟩ := (mem_indexedPairTable_iff _ _ _ k).mp
    (selectPair_mem _ _ _ k hk)
  have hh := pairOracle_bits _ _ _ _ _ L
    (pad_bits a L ha i) (pad_bits a L ha j)
    (pad_bits b L hb i) (pad_bits b L hb j) hc
  simp only [BookDirect.output,BookDirect.solveBook,BookDirect.selectBook,hk,
    Option.map_some,Option.getD_some]
  cases e with
  | none => exact hh _ (by simp [BookDirect.squares])
  | some e =>
    cases e with
    | inl v =>
      unfold BookDirect.squares rationalPairLift
      dsimp only
      split_ifs
      all_goals first | exact bits_zero.mono (Nat.zero_le _) | exact hh _ (by simp)
    | inr v =>
      unfold BookDirect.squares rationalPairLift
      dsimp only
      split_ifs
      all_goals first | exact bits_zero.mono (Nat.zero_le _) | exact hh _ (by simp)

theorem bookMatrix_bits {m : ℕ} (o : BookDirect.Output m) (L : ℕ)
    (hz : ∀ e,BitsBound (o.z e) L) (u v : BookVertex (Fin m)) :
    BitsBound (BookDirectMatrix.squaredMatrix o u v) L := by
  unfold BookDirectMatrix.squaredMatrix
  split_ifs
  · exact bits_one.mono (Nat.zero_le _)
  · rcases u with u | u <;> rcases v with v | v
    · cases u <;> cases v
      all_goals first | exact hz _ | exact bits_zero.mono (Nat.zero_le _)
    · cases u <;> exact hz _
    · cases v <;> exact hz _
    · exact bits_zero.mono (Nat.zero_le _)

theorem assembleSquares_bits {I V : Type*} [DecidableEq I] [DecidableEq V]
    (z : I → Matrix V V ℚ) (owner : V → Option I) (L : ℕ)
    (hz : ∀ i u v,BitsBound (z i u v) L) (u v : V) :
    BitsBound (GraphRationalPayload.assembleSquares z owner u v) L := by
  unfold GraphRationalPayload.assembleSquares
  split_ifs
  · exact bits_one.mono (Nat.zero_le _)
  · cases owner u <;> cases owner v
    · exact bits_zero.mono (Nat.zero_le _)
    · exact bits_zero.mono (Nat.zero_le _)
    · exact bits_zero.mono (Nat.zero_le _)
    · dsimp only
      split_ifs
      · exact hz _ _ _
      · exact bits_zero.mono (Nat.zero_le _)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem padded_squares_bits (w : G.edgeSet → ℚ) (L : ℕ)
    (hw : ∀ e,BitsBound (w e) L) {B : Finset (Fin n)} {a b : Fin n}
    (hbook : ChordalBookStructure.BookOn G B a b) (S : Finset (Fin n)) (hSB : S ⊆ B)
    (u v : Fin n) :
    BitsBound (BookPaddedOptimizer.squaredMatrix G w hbook S hSB u v) (64*(L+1)) := by
  have hz (e : BookEdge (Fin n)) :
      BitsBound ((BookPaddedOptimizer.solve G w hbook S hSB).z e) (64*(L+1)) := by
    apply output_squares_bits
    all_goals
      first | intro i | skip
      apply extendRational_bits
      intro f
      exact hw _
  unfold BookPaddedOptimizer.squaredMatrix
  split_ifs
  · exact bookMatrix_bits _ _ hz _ _
  · exact bits_zero.mono (Nat.zero_le _)
  · exact bits_one.mono (Nat.zero_le _)
  · exact bits_zero.mono (Nat.zero_le _)

theorem localSquares_bits (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) (B S : Finset (Fin n)) (u v : Fin n) :
    BitsBound (localSquares G w hG B S u v) (64*(L+1)) := by
  unfold localSquares evaluateLocal
  split_ifs with hB hSB
  · cases selectModel G B (permitted_of_input G hG hB) with
    | book a b hb => exact padded_squares_bits G w L hw hb S hSB u v
    | triangleFree ht =>
      dsimp only
      unfold TriangleFreeConcreteOutput.squaredMatrix TriangleFreeConcreteOutput.squaredMatrixOf
      split_ifs
      all_goals first | exact bits_one.mono (Nat.zero_le _) | exact bits_zero.mono (Nat.zero_le _)
  · dsimp only
    simp only [Matrix.one_apply]
    split_ifs
    · exact bits_one.mono (Nat.zero_le _)
    · exact bits_zero.mono (Nat.zero_le _)
  · dsimp only
    simp only [Matrix.one_apply]
    split_ifs
    · exact bits_one.mono (Nat.zero_le _)
    · exact bits_zero.mono (Nat.zero_le _)

theorem optimize_squares_bits (w : G.edgeSet → ℚ) (hG : classTest G = true)
    (L : ℕ) (hw : ∀ e,BitsBound (w e) L) (u v : Fin n) :
    BitsBound ((optimize G w hG).squares u v) (64*(L+1)) := by
  unfold optimize GraphSelectedPayload.assemble
  apply assembleSquares_bits
  intro B i j
  exact localSquares_bits G w hG L hw _ _ i j

end UnifiedPSD.ConcreteGraphOutputHeight
