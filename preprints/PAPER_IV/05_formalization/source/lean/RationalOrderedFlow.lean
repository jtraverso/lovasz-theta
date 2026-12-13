import RationalComputedFlow

/-! Executable transport of rational maximum flow to a finite ordered
node type. The node enumeration is the increasing finite enumeration,
not `Fintype.equivFin` or a chosen bijection. -/

open scoped BigOperators

namespace UnifiedPSD.RationalOrderedFlow

open Contrib.MaxFlowMinCut

variable {N : Type*} [Fintype N] [LinearOrder N]

def nodeEquiv (N : Type*) [Fintype N] [LinearOrder N] : Fin (Fintype.card N) ≃ N :=
  (Fintype.orderIsoFinOfCardEq N rfl).toEquiv

def flow (c : N → N → ℚ) (a z : N) : N → N → ℚ :=
  let e := nodeEquiv N
  let f := RationalComputedFlow.flow (fun i j => c (e i) (e j)) (e.symm a) (e.symm z)
  fun u v => f (e.symm u) (e.symm v)

theorem flow_realizes (Net : Network N) (c : N → N → ℚ)
    (hcap : ∀ i j, Net.cap i j = (c i j : ℝ)) :
    ∃ P : Flow Net,
      (∀ i j, P.f i j = (flow c Net.s Net.t i j : ℝ)) ∧
      ∀ P' : Flow Net, P'.value ≤ P.value := by
  let e := nodeEquiv N
  let NetF : Network (Fin (Fintype.card N)) := {
    cap := fun i j => Net.cap (e i) (e j)
    capNonneg := fun i j => Net.capNonneg (e i) (e j)
    s := e.symm Net.s
    t := e.symm Net.t
    st := fun h => Net.st (e.symm.injective h) }
  let cf := fun i j => c (e i) (e j)
  obtain ⟨PF, heq, hmax⟩ := RationalComputedFlow.flow_realizes NetF cf
    (fun i j => hcap (e i) (e j))
  let P : Flow Net := {
    f := fun u v => PF.f (e.symm u) (e.symm v)
    skew := fun u v => PF.skew (e.symm u) (e.symm v)
    capacitated := by
      intro u v
      simpa only [NetF, Equiv.apply_symm_apply] using PF.capacitated (e.symm u) (e.symm v)
    conserved := by
      intro u hus hut
      rw [← e.sum_comp (fun v => PF.f (e.symm u) (e.symm v))]
      simp only [Equiv.symm_apply_apply]
      exact PF.conserved (e.symm u) (fun h => hus (e.symm.injective h))
        (fun h => hut (e.symm.injective h)) }
  have hvalue : P.value = PF.value := by
    change (∑ v, PF.f (e.symm Net.s) (e.symm v)) = ∑ j, PF.f NetF.s j
    rw [← e.sum_comp (fun v => PF.f (e.symm Net.s) (e.symm v))]
    simp only [Equiv.symm_apply_apply]
    rfl
  refine ⟨P, ?_, ?_⟩
  · intro u v
    exact heq (e.symm u) (e.symm v)
  · intro P'
    let P'F : Flow NetF := {
      f := fun i j => P'.f (e i) (e j)
      skew := fun i j => P'.skew (e i) (e j)
      capacitated := fun i j => P'.capacitated (e i) (e j)
      conserved := by
        intro i his hit
        rw [e.sum_comp (fun v => P'.f (e i) v)]
        apply P'.conserved (e i)
        · intro he
          exact his (e.injective (he.trans (e.apply_symm_apply Net.s).symm))
        · intro he
          exact hit (e.injective (he.trans (e.apply_symm_apply Net.t).symm)) }
    have hvalue' : P'F.value = P'.value := by
      change (∑ j, P'.f (e (e.symm Net.s)) (e j)) = ∑ v, P'.f Net.s v
      rw [Equiv.apply_symm_apply, e.sum_comp]
    rw [hvalue]
    simpa only [hvalue'] using hmax P'F

end UnifiedPSD.RationalOrderedFlow
