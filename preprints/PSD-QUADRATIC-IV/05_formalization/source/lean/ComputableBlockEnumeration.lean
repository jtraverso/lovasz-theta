import FiniteBoolTests
import BlockConnectivityFormula
import FiniteConnectivityAlgorithm

/-!
# Computing the canonical blocks by vertex-deletion connectivity

The executable tests call the explicit pair-table connectivity algorithm.
No powerset, walk enumeration, maximality oracle, or separator oracle is
used to compute the block family.
-/

namespace UnifiedPSD.ComputableBlockEnumeration

open FiniteBlockDecomposition VertexInseparability BlockConnectivityFormula
open FiniteConnectivityAlgorithm

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def deletionTest (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) : Bool :=
  FiniteBoolTests.all S fun c => if huc : u ≠ c then if hvc : v ≠ c then
    connectedTest (G.induce ((S.erase c : Finset V) : Set V))
      ⟨u,Finset.mem_erase.mpr ⟨huc,hu⟩⟩ ⟨v,Finset.mem_erase.mpr ⟨hvc,hv⟩⟩
    else true else true

theorem deletionTest_eq_true (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
    deletionTest G S u v hu hv = true ↔
      ∀ c ∈ S,∀ (huc : u ≠ c) (hvc : v ≠ c),
        (G.induce ((S.erase c : Finset V) : Set V)).Reachable
          ⟨u,Finset.mem_erase.mpr ⟨huc,hu⟩⟩ ⟨v,Finset.mem_erase.mpr ⟨hvc,hv⟩⟩ := by
  rw [deletionTest,FiniteBoolTests.all_eq_true]
  constructor
  · intro h c hc huc hvc
    have hh := h c hc
    simp only [dite_eq_left huc,dite_eq_left hvc,connectedTest_eq_true] at hh
    exact hh
  · intro h c hc
    split_ifs with huc hvc
    · exact (connectedTest_eq_true _ _ _).mpr (h c hc huc hvc)
    · rfl
    · rfl

def inseparableTest (S : Finset V) (u v : V) : Bool :=
  if hu : u ∈ S then if hv : v ∈ S then
    connectedTest (G.induce (S : Set V)) ⟨u,hu⟩ ⟨v,hv⟩ && deletionTest G S u v hu hv
  else false else false

@[simp] theorem inseparableTest_eq_true (S : Finset V) (u v : V) :
    inseparableTest G S u v = true ↔ Inseparable G S u v := by
  unfold inseparableTest
  split_ifs with hu hv
  · rw [Bool.and_eq_true,connectedTest_eq_true,deletionTest_eq_true]
    exact ⟨fun h => ⟨hu,hv,h.1,h.2⟩,fun h => ⟨h.connected,h.deleted⟩⟩
  · simp only [false_iff]
    exact fun h => hv h.right_mem
  · simp only [false_iff]
    exact fun h => hu h.left_mem

def computedEdgeBlock (S : Finset V) (a b : V) : Finset V :=
  S.filter (fun v => inseparableTest G S a v && inseparableTest G S b v = true)

theorem computedEdgeBlock_eq (S : Finset V) (a b : V) :
    computedEdgeBlock G S a b = edgeBlockSet G S a b := by
  classical
  ext v
  simp [computedEdgeBlock,edgeBlockSet]

def computedBlocks (S : Finset V) : Finset (Finset V) :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).image
    (fun p => computedEdgeBlock G S p.1 p.2)

/-- Executable construction equals the canonical maximal induced block
family used in the PSD and allocation theorems. -/
theorem computedBlocks_eq (S : Finset V) : computedBlocks G S = blocks G S := by
  classical
  ext B
  constructor
  · intro hB
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hp,hab⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨C,hC,_⟩ := edge_exists_unique_block ha hb hab
    rw [computedEdgeBlock_eq,edgeBlockSet_eq hC.1 hab hC.2.1 hC.2.2]
    exact hC.1
  · intro hB
    have hb := mem_blocks_iff.mp hB
    obtain ⟨a,ha,b,hbB,hab⟩ := irreducible_has_edge hb.2.2.1 hb.2.1
    apply Finset.mem_image.mpr
    refine ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb.1 ha,hb.1 hbB⟩,hab⟩,?_⟩
    rw [computedEdgeBlock_eq,edgeBlockSet_eq hB hab ha hbB]

/-- The actual generated block family has at most one output per ordered
input edge. This bounds the schedule length without enumerating subsets. -/
theorem computedBlocks_card_le (S : Finset V) :
    (computedBlocks G S).card ≤ S.card ^ 2 := by
  calc
    (computedBlocks G S).card ≤ ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card :=
      Finset.card_image_le
    _ ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
    _ = S.card ^ 2 := by rw [Finset.card_product,pow_two]

end UnifiedPSD.ComputableBlockEnumeration
