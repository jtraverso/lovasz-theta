import RationalMatrixCut
import GraphPSDDecomposition

/-! # Recursive rational PSD decomposition

Both the separating tree and its PSD pieces are extracted from the input.
The rational-entry invariant is propagated through every singular cut.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalPSDDecomposition

open GraphNormalization GraphMatrixCut GraphCutAdapter GraphPSDDecomposition
  FiniteBlockDecomposition RationalMatrixEntries RationalMatrixCut

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem split_on_separation (G : SimpleGraph V) (S : Finset V)
    (cut : Separation G S) (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (hS : RowSupported M S) (hG : GraphSupported G M) (hQ : RationalEntries M) :
    ∃ A B : Matrix V V ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ M = A + B ∧
      RowSupported A cut.left ∧ RowSupported B cut.right ∧
      GraphSupported G A ∧ GraphSupported G B ∧
      RationalEntries A ∧ RationalEntries B := by
  rcases cut.separator_cases with hdisj | ⟨c, hinter⟩
  · have hcross : ∀ u ∈ cut.left, ∀ v, v ∉ cut.left → M u v = 0 := by
      intro u hu v hvL
      by_cases hvS : v ∈ S
      · have hvR := (cut.mem_left_or_right hvS).resolve_left hvL
        have huR : u ∉ cut.right := by
          intro hur
          have hm : u ∈ cut.left ∩ cut.right := Finset.mem_inter.mpr ⟨hu, hur⟩
          simp [hdisj] at hm
        exact hG u v (fun h => hvL (h ▸ hu)) (cut.no_cross u hu huR v hvR hvL)
      · exact column_eq_zero_of_diag_eq_zero M hM (hS v hvS v) u
    let A := mask M cut.left
    let B := mask M (Finset.univ \ cut.left)
    refine ⟨A, B, mask_posSemidef M hM _, mask_posSemidef M hM _,
      mask_add_complement M hM cut.left hcross, ?_, ?_, ?_, ?_, hQ.mask _, hQ.mask _⟩
    · intro u hu v
      exact mask_row_zero M cut.left hu v
    · intro u huR v
      by_cases huL : u ∈ cut.left
      · simp [B, mask_entry, huL]
      · have huS : u ∉ S := fun h => (cut.mem_left_or_right h).elim huL huR
        simp [B, mask_entry, hS u huS v]
    · intro u v huv hnonedge
      simp [A, mask_entry, hG u v huv hnonedge]
    · intro u v huv hnonedge
      simp [B, mask_entry, hG u v huv hnonedge]
  · have hc : c ∈ cut.left ∩ cut.right := by rw [hinter]; simp
    have hcL := (Finset.mem_inter.mp hc).1
    have hcR := (Finset.mem_inter.mp hc).2
    let L := cut.left.erase c
    have hcnot : c ∉ L := by simp [L]
    have hcross : ∀ u ∈ L, ∀ v, v ≠ c → v ∉ L → M u v = 0 := by
      intro u hu v hvc hvL
      have huL : u ∈ cut.left := (Finset.mem_erase.mp hu).2
      have huc : u ≠ c := (Finset.mem_erase.mp hu).1
      have hvnot : v ∉ cut.left := by
        intro hv
        exact hvL (Finset.mem_erase.mpr ⟨hvc, hv⟩)
      by_cases hvS : v ∈ S
      · have hvR := (cut.mem_left_or_right hvS).resolve_left hvnot
        have huR : u ∉ cut.right := by
          intro hur
          have hm : u ∈ cut.left ∩ cut.right := Finset.mem_inter.mpr ⟨huL, hur⟩
          rw [hinter] at hm
          exact huc (Finset.mem_singleton.mp hm)
        exact hG u v (fun h => hvnot (h ▸ huL))
          (cut.no_cross u huL huR v hvR hvnot)
      · exact column_eq_zero_of_diag_eq_zero M hM (hS v hvS v) u
    obtain ⟨A, B, hA, hB, hsum, hleft, hright, hAQ, hBQ⟩ :=
      exists_rational_psd_cut_split M hM hQ c L hcnot hcross
    refine ⟨A, B, hA, hB, hsum, ?_, ?_, ?_, ?_, hAQ, hBQ⟩
    · intro u hu v
      apply hleft u v
      · exact fun h => hu (h.symm ▸ hcL)
      · exact fun h => hu (Finset.mem_erase.mp h).2
    · intro u huR v
      by_cases huL : u ∈ cut.left
      · apply hright u v
        exact Finset.mem_erase.mpr ⟨fun h => huR (h.symm ▸ hcR), huL⟩
      · have huS : u ∉ S := fun h => (cut.mem_left_or_right h).elim huL huR
        exact (split_zero_rows M A B hA hB hsum (hS u huS u) v).2
    · intro u v huv hnonedge
      rw [left_piece_entry M A B hA hB hsum c L hleft hright huv]
      simp [hG u v huv hnonedge]
    · intro u v huv hnonedge
      rw [right_piece_entry M A B hA hB hsum c L hleft hright huv]
      simp [hG u v huv hnonedge]

theorem decompose_on_tree (G : SimpleGraph V) {S : Finset V}
    (tree : Decomposition G S) (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (hS : RowSupported M S) (hG : GraphSupported G M) (hQ : RationalEntries M) :
    ∃ P : Finset V → Matrix V V ℝ,
      (∀ T, (P T).PosSemidef) ∧
      (∀ T, RowSupported (P T) T) ∧
      (∀ T, GraphSupported G (P T)) ∧
      (∀ T, P T ≠ 0 → T ∈ tree.leaves) ∧
      M = ∑ T, P T ∧ (∀ T, RationalEntries (P T)) := by
  induction tree generalizing M with
  | @leaf S hirr =>
      let P : Finset V → Matrix V V ℝ := fun T => if T = S then M else 0
      refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro T
        by_cases hT : T = S
        · simpa [P, hT] using hM
        · simpa [P, hT] using (Matrix.PosSemidef.zero :
            (0 : Matrix V V ℝ).PosSemidef)
      · intro T u hu v
        by_cases hT : T = S
        · subst T
          simpa [P] using hS u hu v
        · simp [P, hT]
      · intro T u v huv hn
        by_cases hT : T = S
        · simpa [P, hT] using hG u v huv hn
        · simp [P, hT]
      · intro T hT
        by_cases heq : T = S
        · subst T
          simp [Decomposition.leaves]
        · exact (hT (by simp [P, heq])).elim
      · simp [P]
      · intro T
        by_cases hT : T = S
        · simpa [P, hT] using hQ
        · simpa [P, hT] using (RationalEntries.zero :
            RationalEntries (0 : Matrix V V ℝ))
  | @node S cut left right ihL ihR =>
      obtain ⟨A, B, hA, hB, hsum, hSA, hSB, hGA, hGB, hAQ, hBQ⟩ :=
        split_on_separation G S cut M hM hS hG hQ
      obtain ⟨P, hP, hPS, hPG, hPL, hsumP, hPQ⟩ := ihL A hA hSA hGA hAQ
      obtain ⟨Q, hQ, hQS, hQG, hQL, hsumQ, hQQ⟩ := ihR B hB hSB hGB hBQ
      refine ⟨fun T => P T + Q T, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro T
        exact (hP T).add (hQ T)
      · intro T u hu v
        simp [Matrix.add_apply, hPS T u hu v, hQS T u hu v]
      · intro T u v huv hn
        simp [Matrix.add_apply, hPG T u v huv hn, hQG T u v huv hn]
      · intro T hT
        change T ∈ left.leaves ∪ right.leaves
        by_cases hp : P T = 0
        · have hq : Q T ≠ 0 := by intro hq; exact hT (by simp [hp, hq])
          exact Finset.mem_union.mpr (Or.inr (hQL T hq))
        · exact Finset.mem_union.mpr (Or.inl (hPL T hp))
      · simpa [Finset.sum_add_distrib, ← hsumP, ← hsumQ] using hsum
      · intro T
        exact (hPQ T).add (hQQ T)

/-- The arbitrary rational supported PSD input yields rational leaf pieces;
neither the tree nor the local matrices are hypotheses. -/
theorem exists_irreducible_rational_psd_decomposition (G : SimpleGraph V)
    (M : Matrix V V ℝ) (hM : M.PosSemidef)
    (hG : GraphSupported G M) (hQ : RationalEntries M) :
    ∃ tree : Decomposition G Finset.univ, ∃ P : Finset V → Matrix V V ℝ,
      (∀ T, (P T).PosSemidef) ∧
      (∀ T, RowSupported (P T) T) ∧
      (∀ T, GraphSupported G (P T)) ∧
      (∀ T, P T ≠ 0 → T ∈ tree.leaves) ∧
      M = ∑ T, P T ∧ (∀ T, RationalEntries (P T)) := by
  obtain ⟨tree⟩ := exists_decomposition G Finset.univ
  refine ⟨tree, ?_⟩
  apply decompose_on_tree G tree M hM
  · intro u hu
    exact (hu (Finset.mem_univ u)).elim
  · exact hG
  · exact hQ

end

end UnifiedPSD.RationalPSDDecomposition
