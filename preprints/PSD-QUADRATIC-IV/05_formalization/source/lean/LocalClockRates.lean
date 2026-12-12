import LocalClockConditionalExpectation

/-! # Conflict rates and exact conditional marginals -/

open scoped BigOperators

namespace UnifiedPSD.LocalClockRates

open GraphPairCapacity GraphLocalClockState LocalClockConditionalQ
open LocalClockConditionalExpectation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def conflicts (e : G.edgeSet) : Finset G.edgeSet := Finset.univ.filter (Conflict G e)

def conflictRate (x : G.edgeSet → ℝ) (e : G.edgeSet) : ℝ := ∑ f ∈ conflicts G e, x f

def raceRate (x : G.edgeSet → ℝ) (e : G.edgeSet) : ℝ := conflictRate G x e + x e

def raceMarginal (x : G.edgeSet → ℝ) (e : G.edgeSet) : ℝ := x e / raceRate G x e

theorem conflictRate_nonneg (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e) (e : G.edgeSet) :
    0 ≤ conflictRate G x e := Finset.sum_nonneg (fun f _ => hx f)

theorem raceRate_pos (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e) (e : G.edgeSet) :
    0 < raceRate G x e := add_pos_of_nonneg_of_pos
      (conflictRate_nonneg G x (fun e => (hx e).le) e) (hx e)

theorem raceMarginal_pos (x : G.edgeSet → ℝ) (hx : ∀ e, 0 < x e) (e : G.edgeSet) :
    0 < raceMarginal G x e := div_pos (hx e) (raceRate_pos G x hx e)

theorem outsideRate_eq_conflictRate (x : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (hS : IsMatching G S) (e : G.edgeSet) (he : e ∈ S) :
    outsideRate G x S e = conflictRate G x e := by
  unfold outsideRate conflictRate
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j _ k _ hjk
    exact Subtype.ext hjk
  · intro f hf
    have hconf := (Finset.mem_filter.mp hf).2
    have hnot := conflict_not_mem G S hS e he f hconf
    exact ⟨⟨f, hnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconf⟩, rfl⟩
  · intro j _
    rfl

theorem conditionalMarginal_eq_raceMarginal (x : G.edgeSet → ℝ)
    (S : Finset G.edgeSet) (hS : IsMatching G S) (e : G.edgeSet) (he : e ∈ S) :
    conditionalMarginal G x S e = raceMarginal G x e := by
  unfold conditionalMarginal raceMarginal raceRate
  rw [outsideRate_eq_conflictRate G x S hS e he]

end

end UnifiedPSD.LocalClockRates
