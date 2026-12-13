import GraphSelectedValue
import BlockAllocationStates

/-! # The selected-set state space is exactly the PSD block-allocation maximum -/

open scoped BigOperators

namespace UnifiedPSD.GraphAllocationStateIdentity

open GraphAllocation GraphRationality GraphRationalityAllocation GraphRationalityRestriction
open GraphSelectedValue GraphBlockGraphs GraphPoissonAllocation FiniteBlockDecomposition
open BlockAllocationStates

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def choiceSet (choice : V → Option (BlockIndex G)) (B : BlockIndex G) : Finset V :=
  B.val.filter (fun v => choice v = some B)

def choiceSelection (choice : V → Option (BlockIndex G)) : Selection V :=
  fun B => if hB : B ∈ blocks G Finset.univ then choiceSet G choice ⟨B,hB⟩ else ∅

omit [DecidableRel G.Adj] in
theorem choiceSelection_block (choice : V → Option (BlockIndex G)) (B : BlockIndex G) :
    choiceSelection G choice B.val = choiceSet G choice B := by
  simp [choiceSelection,B.property]

omit [DecidableRel G.Adj] in
theorem choiceSelection_feasible (choice : V → Option (BlockIndex G)) :
    Feasible (blocks G Finset.univ) (choiceSelection G choice) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro B hB
    simp [choiceSelection,hB,choiceSet]
  · intro B hB
    simp [choiceSelection,hB]
  · intro B hB C hC hBC
    rw [Finset.disjoint_left]
    intro v hvB hvC
    simp only [choiceSelection,dite_eq_left hB,dite_eq_left hC,choiceSet,Finset.mem_filter] at hvB hvC
    have he := Option.some.inj (hvB.2.symm.trans hvC.2)
    exact hBC (congrArg Subtype.val he)

/-- Masking a local matrix by the selected vertices is exactly its
assigned signed objective. -/
theorem assigned_objective_eq_mask (w : G.edgeSet → ℝ)
    (choice : V → Option (BlockIndex G)) (B : BlockIndex G)
    (R : Matrix V V ℝ) (hR : SupportedCorrelation (blockGraph G B.val) R) :
    objective (blockGraph G B.val) (assignedWeight G w choice B) R =
      objective G w (correlationMask R (choiceSet G choice B)) := by
  let S := choiceSet G choice B
  have hmask : SupportedCorrelation (blockGraph G B.val) (correlationMask R S) :=
    supported_global_of_block (blockGraph G B.val) S _
      (correlationMask_supported (blockGraph G B.val) R hR S)
  rw [objective_restrict_of_supported G (blockGraph_le G B.val) _ hmask w]
  apply Finset.sum_congr rfl
  intro e _
  have he := edge_adj (blockGraph G B.val) e
  have hl : edgeLeft (blockGraph G B.val) e ∈ S ↔
      choice (edgeLeft (blockGraph G B.val) e) = some B := by
    simp [S,choiceSet,he.2.1]
  have hr : edgeRight (blockGraph G B.val) e ∈ S ↔
      choice (edgeRight (blockGraph G B.val) e) = some B := by
    simp [S,choiceSet,he.2.2]
  rw [correlationMask_entry R S (edge_ne (blockGraph G B.val) e)]
  simp only [assignedWeight,hl,hr]
  split_ifs <;> simp_all

theorem exists_dominating_selected_state (w : G.edgeSet → ℝ)
    (R : Matrix V V ℝ) (hR : SupportedCorrelation G R) :
    ∃ s : Selection V, Feasible (blocks G Finset.univ) s ∧
      objective G w R ≤ ∑ B ∈ blocks G Finset.univ,selectedValue G w (s B) := by
  classical
  obtain ⟨T,hT,choice,hchoice⟩ := exists_dominating_allocation G w R hR
  refine ⟨choiceSelection G choice,choiceSelection_feasible G choice,?_⟩
  apply hchoice.trans
  rw [← Finset.sum_coe_sort (blocks G Finset.univ)
    (fun B : Finset V => selectedValue G w (choiceSelection G choice B))]
  apply Finset.sum_le_sum
  intro B _
  rw [choiceSelection_block,assigned_objective_eq_mask G w choice B (T B) (hT B)]
  apply objective_le_selectedValue G w
  exact correlationMask_supported G (T B)
    (supported_global_of_block G B.val (T B) (hT B)) _

def selectedOwner (s : Selection V) (v : V) : Option (BlockIndex G) :=
  if h : ∃ B : BlockIndex G, v ∈ s B.val then some (Classical.choose h) else none

omit [DecidableRel G.Adj] in
theorem selectedOwner_iff {s : Selection V} (hs : Feasible (blocks G Finset.univ) s)
    (v : V) (B : BlockIndex G) : selectedOwner G s v = some B ↔ v ∈ s B.val := by
  classical
  unfold selectedOwner
  split_ifs with h
  · have hv := Classical.choose_spec h
    constructor
    · intro he
      have hb := Option.some.inj he
      simpa only [hb] using hv
    · intro hvB
      congr 1
      by_contra hne
      have hval : (Classical.choose h).val ≠ B.val := fun he => hne (Subtype.ext he)
      exact Finset.disjoint_left.mp
        (hs.2.2 _ (Classical.choose h).property _ B.property hval) hv hvB
  · constructor
    · simp
    · intro hv
      exact (h ⟨B,hv⟩).elim

omit [DecidableRel G.Adj] in
theorem owner_choiceSet {s : Selection V} (hs : Feasible (blocks G Finset.univ) s)
    (B : BlockIndex G) : choiceSet G (selectedOwner G s) B = s B.val := by
  ext v
  simp only [choiceSet,Finset.mem_filter,selectedOwner_iff G hs]
  exact ⟨fun h => h.2,fun hv => ⟨hs.1 B.val B.property hv,hv⟩⟩

omit [DecidableRel G.Adj] in
theorem mask_eq_of_supported (S : Finset V) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation (blockGraph G S) R) : correlationMask R S = R := by
  ext u v
  by_cases huv : u = v
  · subst v
    by_cases hu : u ∈ S <;> simp [correlationMask,GraphMatrixCut.mask_entry,hu,hR.2.1 u]
  · rw [correlationMask_entry R S huv]
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · simp [hu,hv]
      · have hz := hR.2.2 u v huv (fun h => hv h.2.2)
        simp [hv,hz]
    · have hz := hR.2.2 u v huv (fun h => hu h.2.1)
      simp [hu,hz]

/-- Every compatible selected-set state is realized by an actual global
correlation matrix, attaining the sum of its local selected optima. -/
theorem selected_state_realization (w : G.edgeSet → ℝ)
    (s : Selection V) (hs : Feasible (blocks G Finset.univ) s) :
    ∃ R : Matrix V V ℝ, SupportedCorrelation G R ∧
      objective G w R = ∑ B ∈ blocks G Finset.univ,selectedValue G w (s B) := by
  classical
  have hex (B : BlockIndex G) := selectedValue_attained G w (s B.val)
  choose R hR hvalue using hex
  have hRB (B : BlockIndex G) : SupportedCorrelation (blockGraph G B.val) (R B) := by
    refine ⟨(hR B).1,(hR B).2.1,?_⟩
    intro u v huv hn
    apply (hR B).2.2 u v huv
    intro ha
    exact hn ⟨ha.1,hs.1 B.val B.property ha.2.1,hs.1 B.val B.property ha.2.2⟩
  let choice := selectedOwner G s
  refine ⟨allocatedMatrix R choice,allocatedMatrix_supported G R
    (fun B => supported_global_of_block G B.val (R B) (hRB B)) choice,?_⟩
  rw [allocated_objective_eq_sum G w R hRB,
    ← Finset.sum_coe_sort (blocks G Finset.univ) (fun B : Finset V => selectedValue G w (s B))]
  apply Finset.sum_congr rfl
  intro B _
  rw [assigned_objective_eq_mask G w choice B (R B) (hRB B)]
  change objective G w (correlationMask (R B) (choiceSet G (selectedOwner G s) B)) = _
  rw [owner_choiceSet G hs B,mask_eq_of_supported G _ _ (hR B),hvalue B]

end

end UnifiedPSD.GraphAllocationStateIdentity
