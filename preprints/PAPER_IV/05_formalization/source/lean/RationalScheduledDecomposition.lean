import RationalPivotTabulated
import ComputableBlockSchedule
import GraphPSDDecomposition

/-! # Effective rational PSD decomposition along computed blocks

The schedule and all numerical pieces are computed. The program stores
one tabulated rational matrix per actual block and a diagonal residual;
all real matrices below occur in its correctness specification.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalScheduledDecomposition

open RationalEffectiveCut GraphPSDDecomposition GraphNormalization
  BlockAllocationDP BlockLeafElimination FiniteBlockDecomposition
  ComputableBlockSchedule ComputableBlockEnumeration

variable {V : Type*} [Fintype V] [LinearOrder V]

def SupportedBy (A : Finset (Finset V)) (Q : Matrix V V ℚ) : Prop :=
  ∀ u v, u ≠ v → Q u v ≠ 0 → ∃ B ∈ A, u ∈ B ∧ v ∈ B

theorem split_preserves_zero (Q : Matrix V V ℚ) (c : V) (L : Finset V)
    (A B : Matrix V V ℚ) (h : RationalPivotTabulated.split Q c L = some (A, B))
    (u v : V) (huv : u ≠ v) (hz : Q u v = 0) : A u v = 0 ∧ B u v = 0 := by
  rw [RationalPivotTabulated.split_eq, RationalEffectiveCut.split] at h
  cases he : RationalEffectiveCut.cutMass Q c L with
  | none => simp [he] at h
  | some a =>
    simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn : ¬ (u = c ∧ v = c) := by
      rintro ⟨hu, hv⟩
      exact huv (hu.trans hv.symm)
    simp [leftMatrix, hn, hz]

omit [Fintype V] in
theorem private_not_other {A : Finset (Finset V)} {B : Finset V} {p u : V}
    (hb : boundary A B ∅ ⊆ {p}) (hu : u ∈ B.erase p)
    (C : Finset V) (hC : C ∈ A.erase B) : u ∉ C := by
  intro huC
  have hmem : u ∈ boundary A B ∅ := by
    exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu).2,
      Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨C, hC, huC⟩))⟩
  exact (Finset.mem_erase.mp hu).1 (Finset.mem_singleton.mp (hb hmem))

omit [Fintype V] in
theorem leaf_cross_zero {A : Finset (Finset V)} {B : Finset V} {p : V}
    (hb : boundary A B ∅ ⊆ {p}) (Q : Matrix V V ℚ) (hQ : SupportedBy A Q) :
    ∀ u ∈ B.erase p, ∀ v, v ≠ p → v ∉ B.erase p → Q u v = 0 := by
  intro u hu v hvp hvB
  by_contra hz
  have huv : u ≠ v := by
    intro he
    exact hvB (he ▸ hu)
  obtain ⟨C, hC, huC, hvC⟩ := hQ u v huv hz
  by_cases hCB : C = B
  · subst C
    exact hvB (Finset.mem_erase.mpr ⟨hvp, hvC⟩)
  · exact private_not_other hb hu C (Finset.mem_erase.mpr ⟨hCB, hC⟩) huC

theorem remainder_supported {A : Finset (Finset V)} {B : Finset V} {p : V}
    (Q P R : Matrix V V ℚ) (hQ : SupportedBy A Q)
    (hsplit : RationalPivotTabulated.split Q p (B.erase p) = some (P, R))
    (hR : (realMatrix R).PosSemidef)
    (hright : ∀ u v, u ∈ B.erase p → R u v = 0) :
    SupportedBy (A.erase B) R := by
  intro u v huv hne
  have hqne : Q u v ≠ 0 := fun hz => hne
    (split_preserves_zero Q p (B.erase p) P R hsplit u v huv hz).2
  obtain ⟨C, hC, huC, hvC⟩ := hQ u v huv hqne
  refine ⟨C, Finset.mem_erase.mpr ⟨?_, hC⟩, huC, hvC⟩
  intro hCB
  subst C
  have hup : u = p := by
    by_contra hup
    exact hne (hright u v (Finset.mem_erase.mpr ⟨hup, huC⟩))
  have hvp : v = p := by
    by_contra hvp
    have hz : R v u = 0 := hright v u (Finset.mem_erase.mpr ⟨hvp, hvC⟩)
    have hsym : (realMatrix R) u v = (realMatrix R) v u := by
      have hs := congrArg (fun T : Matrix V V ℝ => T v u) hR.isHermitian.eq
      simpa using hs
    have hz' : R u v = 0 := by
      have hr : ((R u v : ℚ) : ℝ) = 0 := by
        change (realMatrix R) u v = 0
        rw [hsym]
        simp [realMatrix, hz]
      exact_mod_cast hr
    exact hne hz'
  exact huv (hup.trans hvp.symm)

structure Output (V : Type*) where
  diagonal : Matrix V V ℚ
  piece : Finset V → Matrix V V ℚ

def insertPiece (B : Finset V) (P : Matrix V V ℚ) (out : Output V) : Output V where
  diagonal := out.diagonal
  piece := fun C => if C = B then P else out.piece C

def run : {A : Finset (Finset V)} → Schedule A → Matrix V V ℚ → Option (Output V)
  | _, .nil, Q => some ⟨Q, fun _ => 0⟩
  | _, .cons B p _ _ _ tail, Q => do
    let cut ← RationalPivotTabulated.split Q p (B.erase p)
    let out ← run tail cut.2
    return insertPiece B cut.1 out

structure Certificate (G : SimpleGraph V) (A : Finset (Finset V))
    (Q : Matrix V V ℚ) (out : Output V) : Prop where
  diagonal_psd : (realMatrix out.diagonal).PosSemidef
  diagonal_zero : ∀ u v, u ≠ v → out.diagonal u v = 0
  piece_psd : ∀ C, (realMatrix (out.piece C)).PosSemidef
  piece_rows : ∀ C u, u ∉ C → ∀ v, out.piece C u v = 0
  piece_graph : ∀ C, GraphSupported G (realMatrix (out.piece C))
  outside : ∀ C, C ∉ A → out.piece C = 0
  sum : Q = out.diagonal + ∑ C ∈ A, out.piece C

theorem run_correct (G : SimpleGraph V) {A : Finset (Finset V)}
    (schedule : Schedule A) (Q : Matrix V V ℚ)
    (hQ : (realMatrix Q).PosSemidef) (hA : SupportedBy A Q)
    (hG : GraphSupported G (realMatrix Q)) :
    ∃ out : Output V, run schedule Q = some out ∧ Certificate G A Q out := by
  induction schedule generalizing Q with
  | nil =>
    refine ⟨⟨Q, fun _ => 0⟩, rfl, ?_⟩
    refine ⟨hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      by_contra hz
      obtain ⟨C, hC, _⟩ := hA u v huv hz
      simp at hC
    · intro C
      have he : realMatrix (0 : Matrix V V ℚ) = (0 : Matrix V V ℝ) := by
        ext u v
        simp [realMatrix]
      change (realMatrix (0 : Matrix V V ℚ)).PosSemidef
      rw [he]
      exact Matrix.PosSemidef.zero
    · intro C u hu v
      rfl
    · intro C u v huv hn
      simp [realMatrix]
    · intro C hC
      rfl
    · simp
  | @cons A B p hB hp hb tail ih =>
    obtain ⟨P, R, hsplit, hP, hR, hsum, hleft, hright⟩ :=
      RationalPivotTabulated.split_correct Q hQ p (B.erase p) (by simp)
        (leaf_cross_zero hb Q hA)
    have hAR : SupportedBy (A.erase B) R :=
      remainder_supported Q P R hA hsplit hR hright
    have hGR : GraphSupported G (realMatrix R) := by
      intro u v huv hn
      have hz : Q u v = 0 := by
        have he : (Q u v : ℝ) = 0 := hG u v huv hn
        exact_mod_cast he
      have hr := (split_preserves_zero Q p (B.erase p) P R hsplit u v huv hz).2
      simpa [realMatrix] using congrArg (fun q : ℚ => (q : ℝ)) hr
    have hGP : GraphSupported G (realMatrix P) := by
      intro u v huv hn
      have hz : Q u v = 0 := by
        have he : (Q u v : ℝ) = 0 := hG u v huv hn
        exact_mod_cast he
      have hr := (split_preserves_zero Q p (B.erase p) P R hsplit u v huv hz).1
      simpa [realMatrix] using congrArg (fun q : ℚ => (q : ℝ)) hr
    obtain ⟨out, hout, cert⟩ := ih R hR hAR hGR
    refine ⟨insertPiece B P out, ?_, ?_⟩
    · simp [run, hsplit, hout]
    · refine ⟨cert.diagonal_psd, cert.diagonal_zero, ?_, ?_, ?_, ?_, ?_⟩
      · intro C
        by_cases hCB : C = B
        · simpa [insertPiece, hCB] using hP
        · simpa [insertPiece, hCB] using cert.piece_psd C
      · intro C u hu v
        by_cases hCB : C = B
        · subst C
          have hup : u ≠ p := fun he => hu (he.symm ▸ hp)
          have huL : u ∉ B.erase p := fun he => hu (Finset.mem_erase.mp he).2
          simpa [insertPiece] using hleft u v hup huL
        · simpa [insertPiece, hCB] using cert.piece_rows C u hu v
      · intro C
        by_cases hCB : C = B
        · simpa [insertPiece, hCB] using hGP
        · simpa [insertPiece, hCB] using cert.piece_graph C
      · intro C hC
        have hCB : C ≠ B := fun he => hC (he.symm ▸ hB)
        have hC' : C ∉ A.erase B := fun he => hC (Finset.mem_erase.mp he).2
        simpa [insertPiece, hCB] using cert.outside C hC'
      · have hpieces : (∑ C ∈ A, (insertPiece B P out).piece C) =
            P + ∑ C ∈ A.erase B, out.piece C := by
          calc
            _ = (∑ C ∈ A.erase B, (insertPiece B P out).piece C) +
                (insertPiece B P out).piece B :=
              (Finset.sum_erase_add A (fun C => (insertPiece B P out).piece C) hB).symm
            _ = (∑ C ∈ A.erase B, out.piece C) + P := by
              congr 1
              · apply Finset.sum_congr rfl
                intro C hC
                simp [insertPiece, (Finset.mem_erase.mp hC).1]
              · simp [insertPiece]
            _ = _ := add_comm _ _
        change Q = out.diagonal + ∑ C ∈ A, (insertPiece B P out).piece C
        rw [hpieces, hsum, cert.sum]
        abel

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The actual numerical entry point takes only adjacency and rational
matrix entries. Block computation and leaf choice are internal. -/
def runGraph (Q : Matrix V V ℚ) : Option (Output V) :=
  run (scheduleFromGraph G Finset.univ) (RationalPivotTabulated.matrixTable Q)

theorem graph_supportedBy (Q : Matrix V V ℚ)
    (hG : GraphSupported G (realMatrix Q)) :
    SupportedBy (computedBlocks G Finset.univ) Q := by
  rw [computedBlocks_eq]
  intro u v huv hne
  have hadj : G.Adj u v := by
    by_contra hn
    have hz : Q u v = 0 := by
      have he : (Q u v : ℝ) = 0 := hG u v huv hn
      exact_mod_cast he
    exact hne hz
  obtain ⟨B, hB, _⟩ := edge_exists_unique_block
    (Finset.mem_univ u) (Finset.mem_univ v) hadj
  exact ⟨B, hB.1, hB.2⟩

/-- Every rational supported PSD input has a successful execution, whose
computed matrices give exactly its actual canonical-block decomposition.
The diagonal residual includes all isolated or zero rows. -/
theorem runGraph_correct (Q : Matrix V V ℚ)
    (hQ : (realMatrix Q).PosSemidef) (hG : GraphSupported G (realMatrix Q)) :
    ∃ out : Output V,
      runGraph G Q = some out ∧ Certificate G (blocks G Finset.univ) Q out := by
  obtain ⟨out, hout, cert⟩ := run_correct G (scheduleFromGraph G Finset.univ)
    Q hQ (graph_supportedBy G Q hG) hG
  refine ⟨out, ?_, ?_⟩
  · simpa only [runGraph, RationalPivotTabulated.matrixTable_eq] using hout
  · simpa only [computedBlocks_eq] using cert

end UnifiedPSD.RationalScheduledDecomposition
