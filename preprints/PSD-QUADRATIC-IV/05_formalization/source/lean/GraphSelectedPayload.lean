import GraphRationalPayload
import ComputableBlockSchedule
import GraphRationalityAllocation

/-! # Computed block ownership and rational global squared output -/

open scoped BigOperators

namespace UnifiedPSD.GraphSelectedPayload

open GraphRationalPayload ComputableBlockEnumeration GraphAllocation
open GraphBlockGraphs GraphRationality GraphRationalityRestriction
open GraphPoissonAllocation BlockAllocationStates FiniteBlockDecomposition

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def indices : Finset (Colex (Finset (Fin n))) :=
  (computedBlocks G Finset.univ).image toColex

abbrev Index := ↥(indices G)

def block (B : Index G) : Finset (Fin n) := ofColex B.val

theorem block_mem (B : Index G) : block G B ∈ blocks G Finset.univ := by
  obtain ⟨C,hC,he⟩ := Finset.mem_image.mp B.property
  rw [← computedBlocks_eq G Finset.univ]
  simpa only [block,← he,ofColex_toColex] using hC

theorem block_injective : Function.Injective (block G) := by
  intro B C h
  apply Subtype.ext
  exact (congrArg toColex h)

/-- The block family and ownership search are computed from the graph;
the only numerical input is a local rational squared-coordinate routine. -/
def assemble (s : Selection (Fin n))
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  assembleSquares (fun B : Index G => localSquares (block G B) (s (block G B)))
    (firstOwner (fun B : Index G => s (block G B)))

theorem sum_blocks (f : Finset (Fin n) → ℚ) :
    (∑ B : Index G,f (block G B)) = ∑ B ∈ blocks G Finset.univ,f B := by
  change (∑ B : Index G,f (ofColex B.val)) = _
  rw [Finset.sum_coe_sort (indices G) (fun B => f (ofColex B))]
  rw [indices,Finset.sum_image]
  · simp only [ofColex_toColex,computedBlocks_eq]
  · intro a _ b _ h
    exact congrArg ofColex h

/-- Local realizability and the exact local value certify the computed
rational global output. The executable never receives the real witnesses. -/
theorem assemble_correct (w : G.edgeSet → ℚ) (s : Selection (Fin n))
    (hs : Feasible (blocks G Finset.univ) s)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
    (localSquares : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (hlocal : ∀ B ∈ blocks G Finset.univ,∀ S ⊆ B,
      ∃ R : Matrix (Fin n) (Fin n) ℝ,
        SupportedCorrelation (blockGraph G S) R ∧
        (∀ u v,R u v ^ 2 = (localSquares B S u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R = (localValue B S : ℝ)) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,SupportedCorrelation G R ∧
      (∀ u v,R u v ^ 2 = (assemble G s localSquares u v : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R =
        ((∑ B ∈ blocks G Finset.univ,localValue B (s B) : ℚ) : ℝ) := by
  classical
  let z (B : Index G) := localSquares (block G B) (s (block G B))
  let selections (B : Index G) := s (block G B)
  have hwitness (B : Index G) := hlocal (block G B) (block_mem G B)
    (s (block G B)) (hs.1 _ (block_mem G B))
  choose localR hR hsquares hvalue using hwitness
  have hdisjoint (B C : Index G) (hBC : B ≠ C) :
      Disjoint (selections B) (selections C) :=
    hs.2.2 _ (block_mem G B) _ (block_mem G C) (fun he => hBC (block_injective G he))
  have hzero (B : Index G) (u v : Fin n) (huv : u ≠ v)
      (hout : u ∉ selections B ∨ v ∉ selections B) : z B u v = 0 := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_zero,← hsquares B u v]
    have hrv : localR B u v = 0 := (hR B).2.2 u v huv (by
      intro ha
      rcases hout with hu | hv
      · exact hu ha.2.1
      · exact hv ha.2.2)
    simp [hrv]
  obtain ⟨R,hglobal,hsq⟩ := assembleSquares_realized G z (firstOwner selections)
    (fun B => ⟨localR B,supported_global_of_block G _ _ (hR B),hsquares B⟩)
  refine ⟨R,hglobal,hsq,?_⟩
  have hscore (B : Index G) :
      edgeScore (edgeLeft G) (edgeRight G) w (z B) =
        localValue (block G B) (s (block G B)) := by
    apply Rat.cast_injective (α := ℝ)
    rw [← hvalue B]
    unfold edgeScore objective
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    rw [hsquares B]
  have hout : objective G (fun e => (w e : ℝ)) R =
      (edgeScore (edgeLeft G) (edgeRight G) w
        (assembleSquares z (firstOwner selections)) : ℝ) := by
    unfold objective edgeScore
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    rw [hsq]
  rw [hout,assembled_score (edgeLeft G) (edgeRight G) (edge_ne G) w z selections hdisjoint hzero]
  simp_rw [hscore]
  rw [sum_blocks G (fun B => localValue B (s B))]

end UnifiedPSD.GraphSelectedPayload
