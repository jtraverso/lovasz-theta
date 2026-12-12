import GeneralPairCapacity
import Mathlib.Data.Finset.Pairwise

open scoped BigOperators

namespace UnifiedPSD.GeneralPairCapacity

open PoissonRankTwo

noncomputable section

variable {E Ω Ω' : Type*} [Fintype E] [DecidableEq E] [Fintype Ω] [Fintype Ω']

def pushforwardWeight [DecidableEq Ω'] (f : Ω → Ω') (w : Ω → ℝ) (ω' : Ω') : ℝ :=
  ∑ ω, if f ω = ω' then w ω else 0

theorem pushforwardWeight_sum [DecidableEq Ω'] (f : Ω → Ω') (w : Ω → ℝ)
    (test : Ω' → ℝ) :
    (∑ ω', pushforwardWeight f w ω' * test ω') = ∑ ω, w ω * test (f ω) := by
  simp only [pushforwardWeight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Reindex a finite probability law along any map that preserves its states.
Many indices may describe the same matching; their masses are added. -/
def pushforwardLaw [DecidableEq Ω'] (states : Ω → Finset E) (states' : Ω' → Finset E)
    (f : Ω → Ω') (hf : ∀ ω, states' (f ω) = states ω)
    (z : E → ℝ) (law : FinitePoissonLaw states z) : FinitePoissonLaw states' z where
  weight := pushforwardWeight f law.weight
  nonneg := by
    intro ω'
    apply Finset.sum_nonneg
    intro ω _
    split
    · exact law.nonneg ω
    · exact le_refl 0
  normalized := by
    have h := pushforwardWeight_sum f law.weight (fun _ => (1 : ℝ))
    simpa only [mul_one, law.normalized] using h
  marginal := by
    intro e
    have h := pushforwardWeight_sum f law.weight
      (fun ω' => if e ∈ states' ω' then 1 else 0)
    simp_rw [hf] at h
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h, law.marginal]
  poisson := by
    intro a ha
    rw [pushforwardWeight_sum]
    simp_rw [hf]
    exact law.poisson a ha

omit [Fintype E] in
theorem pairState_card_le_two (C : E → E → Prop) [DecidableRel C]
    (ω : Option (E ⊕ (E × E))) : (pairState C ω).card ≤ 2 := by
  cases ω with
  | none => simp [pairState]
  | some a =>
    cases a with
    | inl e => simp [pairState]
    | inr p =>
      rcases p with ⟨e, f⟩
      by_cases h : C e f
      · simpa only [pairState, h, ite_true] using (Finset.card_le_two (a := e) (b := f))
      · simp [pairState, h]

omit [Fintype E] in
theorem pairState_pairwise (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e) (ω : Option (E ⊕ (E × E))) :
    (pairState C ω : Set E).Pairwise C := by
  cases ω with
  | none => simp [pairState]
  | some a =>
    cases a with
    | inl e => simp [pairState]
    | inr p =>
      by_cases h : C p.1 p.2
      · simp [pairState, h, Set.pairwise_pair, hsym p.1 p.2 h]
      · simp [pairState, h]

omit [Fintype E] in
/-- Every compatible set of cardinality at most two occurs in the canonical
state space. This justifies its use for all rank-two matching laws. -/
theorem pairState_complete (C : E → E → Prop) [DecidableRel C]
    (s : Finset E) (hcard : s.card ≤ 2) (hcompat : (s : Set E).Pairwise C) :
    ∃ ω, pairState C ω = s := by
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · have hs : s = ∅ := Finset.card_eq_zero.mp hzero
    exact ⟨none, by simp [pairState, hs]⟩
  · obtain ⟨e, hs⟩ := Finset.card_eq_one.mp hone
    exact ⟨some (.inl e), by simp [pairState, hs]⟩
  · obtain ⟨e, f, hne, hs⟩ := Finset.card_eq_two.mp htwo
    have hef : C e f := hcompat (by simp [hs]) (by simp [hs]) hne
    exact ⟨some (.inr (e, f)), by simp [pairState, hef, hs]⟩

/-- The necessity direction applies to any finite representation of the law,
not only to the canonical empty/singleton/pair indexing. -/
def pairMassesOfAnyLaw (C : E → E → Prop) [DecidableRel C]
    (hsym : ∀ e f, C e f → C f e)
    (htri : ∀ e f g, C e f → C f g → C g e → False)
    (states : Ω → Finset E) (hcard : ∀ ω, (states ω).card ≤ 2)
    (hcompat : ∀ ω, (states ω : Set E).Pairwise C)
    (z : E → ℝ) (law : FinitePoissonLaw states z) : FeasiblePairMasses C z := by
  classical
  let f : Ω → Option (E ⊕ (E × E)) := fun ω =>
    Classical.choose (pairState_complete C (states ω) (hcard ω) (hcompat ω))
  have hf : ∀ ω, pairState C (f ω) = states ω := fun ω =>
    Classical.choose_spec (pairState_complete C (states ω) (hcard ω) (hcompat ω))
  exact pairMassesOfLaw C hsym htri z
    (pushforwardLaw states (pairState C) f hf z law)

end

end UnifiedPSD.GeneralPairCapacity
