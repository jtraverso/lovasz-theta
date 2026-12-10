import UnifiedPSD.BlockComposition
import UnifiedPSD.PoissonRankTwo

/-!
# Complete finite categorical gluing of Poisson matching laws

This module derives finite generating-product expansions from the outcome
sets themselves and computes inclusion moments for an actual independent
categorical choice process. It proves the conditional product bound for fixed
local matchings, then averages their independent laws. The final constructor
`glueFinitePoissonLaw` supplies normalized nonnegative weights, exact marginals,
and every nonnegative product-Poisson test for the actual unlabeled output.
No expansion or global composition inequality is postulated.
-/

open scoped BigOperators

namespace UnifiedPSD.MatchingGenerating

open BlockComposition
open PoissonRankTwo

noncomputable section

section GeneratingExpansion

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

def inclusionMass (w : Ω → ℝ) (states : Ω → Finset E) (F : Finset E) : ℝ :=
  finiteMass w (fun ω => F ⊆ states ω)

theorem state_product_expansion (state : Finset E) (a : E → ℝ) :
    (∏ e ∈ state, (1 + a e)) =
      ∑ F : Finset E, if F ⊆ state then ∏ e ∈ F, a e else 0 := by
  classical
  rw [Finset.prod_one_add, ← Finset.sum_filter, Finset.filter_subset_univ]

/-- Exact powerset expansion of the generating product of any actual finite
law, using its actual inclusion masses. No probability hypothesis is needed. -/
theorem generating_eq_inclusion (w : Ω → ℝ) (states : Ω → Finset E)
    (a : E → ℝ) :
    (∑ ω, w ω * ∏ e ∈ states ω, (1 + a e)) =
      ∑ F : Finset E, inclusionMass w states F * ∏ e ∈ F, a e := by
  classical
  simp_rw [state_product_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  unfold inclusionMass finiteMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hF : F ⊆ states ω <;> simp [hF]

/-- Inclusion-moment domination gives the stronger finite product bound.
The subsequent categorical results establish this premise for actual laws. -/
theorem generating_le_product_of_inclusion (w : Ω → ℝ)
    (states : Ω → Finset E) (z a : E → ℝ)
    (ha : ∀ e, 0 ≤ a e)
    (hinc : ∀ F, inclusionMass w states F ≤ ∏ e ∈ F, z e) :
    (∑ ω, w ω * ∏ e ∈ states ω, (1 + a e)) ≤
      ∏ e, (1 + z e * a e) := by
  rw [generating_eq_inclusion]
  calc
    (∑ F : Finset E, inclusionMass w states F * ∏ e ∈ F, a e) ≤
        ∑ F : Finset E, (∏ e ∈ F, z e) * ∏ e ∈ F, a e := by
      apply Finset.sum_le_sum
      intro F _
      exact mul_le_mul_of_nonneg_right (hinc F)
        (Finset.prod_nonneg (fun e _ => ha e))
    _ = ∏ e, (1 + z e * a e) := by
      simp only [← Finset.prod_mul_distrib]
      rw [Finset.prod_one_add, Finset.powerset_univ]

omit [DecidableEq E] in
theorem finite_product_le_exp (z a : E → ℝ)
    (hz : ∀ e, 0 ≤ z e) (ha : ∀ e, 0 ≤ a e) :
    (∏ e, (1 + z e * a e)) ≤ Real.exp (∑ e, z e * a e) := by
  calc
    (∏ e, (1 + z e * a e)) ≤ ∏ e, Real.exp (z e * a e) :=
      Finset.prod_le_prod₀
        (fun e _ => add_nonneg zero_le_one (mul_nonneg (hz e) (ha e)))
        (fun e _ => by simpa [add_comm] using Real.add_one_le_exp (z e * a e))
    _ = Real.exp (∑ e, z e * a e) := (Real.exp_sum Finset.univ _).symm

end GeneratingExpansion

section CoordinateEvents

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- Actual joint event masses under the product distribution factor into
one-coordinate event masses. -/
theorem independentWeight_event_mass (p : V → C → ℝ)
    (event : V → C → Prop) :
    finiteMass (independentWeight p) (fun x => ∀ v, event v (x v)) =
      ∏ v, finiteMass (p v) (event v) := by
  classical
  have h := independentWeight_product_expectation p
    (fun v c => if event v c then 1 else 0)
  have hleft (x : V → C) :
      independentWeight p x * (∏ v, if event v (x v) then (1 : ℝ) else 0) =
        if ∀ v, event v (x v) then independentWeight p x else 0 := by
    rw [Fintype.prod_boole]
    by_cases hx : ∀ v, event v (x v) <;> simp [hx]
  have hright (v : V) :
      (∑ c, p v c * (if event v c then (1 : ℝ) else 0)) =
        finiteMass (p v) (event v) := by
    simp [finiteMass, mul_ite]
  calc
    finiteMass (independentWeight p) (fun x => ∀ v, event v (x v)) =
        ∑ x, independentWeight p x *
          (∏ v, if event v (x v) then (1 : ℝ) else 0) := by
      unfold finiteMass
      apply Finset.sum_congr rfl
      intro x _
      rw [hleft]
      by_cases hx : ∀ v, event v (x v) <;> simp [hx]
    _ = ∏ v, finiteMass (p v) (event v) := by
      simpa only [hright] using h

end CoordinateEvents

section CategoricalInclusion

variable {V E B : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]

/-- A candidate edge survives when all of its resource vertices select its
color. Graph edges are the case with a two-element resource set. -/
def categoricalState (resources : E → Finset V) (color : E → B)
    (choice : V → Option B) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ∀ v ∈ resources e, choice v = some (color e))

def vertexDemand (resources : E → Finset V) (color : E → B)
    (F : Finset E) (v : V) (c : Option B) : Prop :=
  ∀ e ∈ F, v ∈ resources e → c = some (color e)

omit [DecidableEq E] [Fintype B] in
theorem categorical_subset_iff (resources : E → Finset V) (color : E → B)
    (F : Finset E) (choice : V → Option B) :
    F ⊆ categoricalState resources color choice ↔
      ∀ v, vertexDemand resources color F v (choice v) := by
  classical
  constructor
  · intro hF v e he hv
    exact (Finset.mem_filter.mp (hF he)).2 v hv
  · intro hF e he
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ e, fun v hv => hF v e he hv⟩

omit [DecidableEq E] in
/-- Exact inclusion moments of the actual categorical process. Conflicting
color demands are retained in the formula and automatically have mass zero. -/
theorem categorical_inclusion_exact (p : V → Option B → ℝ)
    (resources : E → Finset V) (color : E → B) (F : Finset E) :
    inclusionMass (independentWeight p) (categoricalState resources color) F =
      ∏ v, finiteMass (p v) (vertexDemand resources color F v) := by
  classical
  have hevent :
      (fun choice => F ⊆ categoricalState resources color choice) =
        (fun choice => ∀ v, vertexDemand resources color F v (choice v)) := by
    funext choice
    exact propext (categorical_subset_iff resources color F choice)
  unfold inclusionMass
  rw [hevent]
  exact independentWeight_event_mass p _

omit [DecidableEq E] in
/-- The exact one-edge marginal is the product of its vertex-choice masses. -/
theorem categorical_marginal (p : V → Option B → ℝ)
    (hp : ∀ v, ∑ c, p v c = 1)
    (resources : E → Finset V) (color : E → B) (e : E) :
    inclusionMass (independentWeight p) (categoricalState resources color) {e} =
      ∏ v ∈ resources e, p v (some (color e)) := by
  classical
  rw [categorical_inclusion_exact]
  have hv (v : V) :
      finiteMass (p v) (vertexDemand resources color {e} v) =
        if v ∈ resources e then p v (some (color e)) else 1 := by
    by_cases hve : v ∈ resources e
    · simp [finiteMass, vertexDemand, hve]
    · simp [finiteMass, vertexDemand, hve, hp]
  simp_rw [hv]
  simp

/-- Distinct candidates sharing a vertex have different colors. For the
block construction this follows from the local matching property. -/
def SeparatedColors (resources : E → Finset V) (color : E → B) : Prop :=
  ∀ e f v, e ≠ f → v ∈ resources e → v ∈ resources f → color e ≠ color f

theorem finiteMass_nonneg {C : Type*} [Fintype C] (p : C → ℝ)
    (hp : ∀ c, 0 ≤ p c) (event : C → Prop) : 0 ≤ finiteMass p event := by
  classical
  unfold finiteMass
  apply Finset.sum_nonneg
  intro c _
  by_cases hc : event c <;> simp [hc, hp]

omit [Fintype V] [Fintype E] in
/-- At a vertex, two distinct demanded colors have zero joint mass; zero or
one demanded colors give equality. This proves the required moment bound. -/
theorem vertexDemand_mass_le (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (resources : E → Finset V) (color : E → B)
    (hsep : SeparatedColors resources color) (F : Finset E) (v : V) :
    finiteMass (p v) (vertexDemand resources color F v) ≤
      ∏ e ∈ F, if v ∈ resources e then p v (some (color e)) else 1 := by
  classical
  by_cases hex : ∃ e ∈ F, v ∈ resources e
  · obtain ⟨e, he, hve⟩ := hex
    by_cases hother : ∃ f ∈ F, v ∈ resources f ∧ f ≠ e
    · obtain ⟨f, hf, hvf, hfe⟩ := hother
      have hfalse (c : Option B) : ¬ vertexDemand resources color F v c := by
        intro hc
        exact hsep e f v (Ne.symm hfe) hve hvf
          (Option.some.inj ((hc e he hve).symm.trans (hc f hf hvf)))
      have hzero : finiteMass (p v) (vertexDemand resources color F v) = 0 := by
        simp [finiteMass, hfalse]
      rw [hzero]
      apply Finset.prod_nonneg
      intro i _
      split_ifs
      · exact hp v _
      · exact zero_le_one
    · have hdem : vertexDemand resources color F v =
          (fun c => c = some (color e)) := by
        funext c
        apply propext
        constructor
        · intro hc
          exact hc e he hve
        · intro hc f hf hvf
          have hfe : f = e := by
            by_contra hne
            exact hother ⟨f, hf, hvf, hne⟩
          simpa [hfe] using hc
      have hprod :
          (∏ i ∈ F, if v ∈ resources i then p v (some (color i)) else 1) =
            p v (some (color e)) := by
        rw [Finset.prod_eq_single e]
        · simp [hve]
        · intro i hi hie
          have hvi : v ∉ resources i := fun hvi => hother ⟨i, hi, hvi, hie⟩
          simp [hvi]
        · intro hnot
          exact (hnot he).elim
      rw [hdem, hprod]
      simp [finiteMass]
  · have hdem (c : Option B) : vertexDemand resources color F v c := by
      intro e he hve
      exact (hex ⟨e, he, hve⟩).elim
    have hprod :
        (∏ e ∈ F, if v ∈ resources e then p v (some (color e)) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      have hve : v ∉ resources e := fun hve => hex ⟨e, he, hve⟩
      simp [hve]
    simp [finiteMass, hdem, hnorm, hprod]

/-- The actual categorical sampler has negative inclusion moments whenever
the fixed local candidate sets are matchings within each color. -/
theorem categorical_inclusion_le (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (resources : E → Finset V) (color : E → B)
    (hsep : SeparatedColors resources color) (F : Finset E) :
    inclusionMass (independentWeight p) (categoricalState resources color) F ≤
      ∏ e ∈ F, ∏ v ∈ resources e, p v (some (color e)) := by
  rw [categorical_inclusion_exact]
  calc
    (∏ v, finiteMass (p v) (vertexDemand resources color F v)) ≤
        ∏ v, ∏ e ∈ F, if v ∈ resources e then p v (some (color e)) else 1 :=
      Finset.prod_le_prod₀
        (fun v _ => finiteMass_nonneg (p v) (hp v) _)
        (fun v _ => vertexDemand_mass_le p hp hnorm resources color hsep F v)
    _ = ∏ e ∈ F, ∏ v, if v ∈ resources e then p v (some (color e)) else 1 :=
      Finset.prod_comm
    _ = ∏ e ∈ F, ∏ v ∈ resources e, p v (some (color e)) := by simp

/-- The conditional product bound required before averaging independent local
block matchings. Both the output and its inclusion moments are constructed. -/
theorem categorical_generating_le_product (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (resources : E → Finset V) (color : E → B)
    (hsep : SeparatedColors resources color) (a : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) :
    (∑ choice, independentWeight p choice *
        ∏ e ∈ categoricalState resources color choice, (1 + a e)) ≤
      ∏ e, (1 + (∏ v ∈ resources e, p v (some (color e))) * a e) := by
  exact generating_le_product_of_inclusion _ _ _ a ha
    (categorical_inclusion_le p hp hnorm resources color hsep)

omit [Fintype B] in
theorem categoricalState_matching (resources : E → Finset V) (color : E → B)
    (hsep : SeparatedColors resources color) (choice : V → Option B) :
    matchingSupport (fun v e => v ∈ resources e)
      (fun e => e ∈ categoricalState resources color choice) := by
  intro e f he hf v hve hvf
  by_contra hne
  have heq := (Finset.mem_filter.mp he).2 v hve
  have hfq := (Finset.mem_filter.mp hf).2 v hvf
  exact hsep e f v hne hve hvf (Option.some.inj (heq.symm.trans hfq))

end CategoricalInclusion

section BlockCandidates

variable {V E B S : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Fintype S]

abbrev BlockCandidate (states : B → S → Finset E) (x : B → S) :=
  {be : B × E // be.2 ∈ states be.1 (x be.1)}

def gluedState (states : B → S → Finset E) (resources : E → Finset V)
    (choice : V → Option B) (x : B → S) : Finset E :=
  (categoricalState
    (fun c : BlockCandidate states x => resources c.1.2)
    (fun c => c.1.1) choice).image (fun c => c.1.2)

omit [Fintype S] in
theorem gluedState_mem_iff (states : B → S → Finset E)
    (resources : E → Finset V) (choice : V → Option B) (x : B → S) (e : E) :
    e ∈ gluedState states resources choice x ↔
      ∃ b, e ∈ states b (x b) ∧ ∀ v ∈ resources e, choice v = some b := by
  unfold gluedState
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, hce⟩
    refine ⟨c.1.1, ?_, ?_⟩
    · simpa [hce] using c.2
    · intro v hv
      have hvc : v ∈ resources c.1.2 := by simpa [hce] using hv
      exact (Finset.mem_filter.mp hc).2 v hvc
  · rintro ⟨b, he, hchoice⟩
    refine ⟨⟨(b, e), he⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchoice⟩

omit [Fintype S] in
theorem gluedState_matching (states : B → S → Finset E)
    (resources : E → Finset V)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ resources e)
      (fun e => e ∈ states b s)) (choice : V → Option B) (x : B → S) :
    matchingSupport (fun v e => v ∈ resources e)
      (fun e => e ∈ gluedState states resources choice x) := by
  have h := retainedSupport_matching (fun v e => v ∈ resources e) choice
    (fun b e => e ∈ states b (x b)) (fun b => hmatch b (x b))
  intro e f he hf v hve hvf
  exact h e f ((gluedState_mem_iff states resources choice x e).mp he)
    ((gluedState_mem_iff states resources choice x f).mp hf) v hve hvf

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Fintype S] in
theorem blockCandidate_separated (states : B → S → Finset E)
    (resources : E → Finset V)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ resources e)
      (fun e => e ∈ states b s)) (x : B → S) :
    SeparatedColors (fun c : BlockCandidate states x => resources c.1.2)
      (fun c => c.1.1) := by
  intro c d v hne hvc hvd hcolor
  have hd : d.1.2 ∈ states c.1.1 (x c.1.1) := by
    simpa [hcolor] using d.2
  have hedge : c.1.2 = d.1.2 :=
    hmatch c.1.1 (x c.1.1) c.1.2 d.1.2 c.2 hd v hvc hvd
  exact hne (Subtype.ext (Prod.ext hcolor hedge))

omit [Fintype S] in
/-- A retained edge has a unique origin whenever it has at least one vertex. -/
theorem candidate_projection_injective (states : B → S → Finset E)
    (resources : E → Finset V) (hne : ∀ e, (resources e).Nonempty)
    (choice : V → Option B) (x : B → S) :
    Set.InjOn (fun c : BlockCandidate states x => c.1.2)
      (categoricalState (fun c : BlockCandidate states x => resources c.1.2) (fun c => c.1.1) choice) := by
  intro c hc d hd hed
  obtain ⟨v, hvc⟩ := hne c.1.2
  have hvd : v ∈ resources d.1.2 := by simpa [hed] using hvc
  have hcq := (Finset.mem_filter.mp hc).2 v hvc
  have hdq := (Finset.mem_filter.mp hd).2 v hvd
  have hcolor : c.1.1 = d.1.1 := Option.some.inj (hcq.symm.trans hdq)
  exact Subtype.ext (Prod.ext hcolor hed)

omit [DecidableEq B] [Fintype S] in
theorem candidate_product_by_blocks (states : B → S → Finset E)
    (x : B → S) (f : B → E → ℝ) :
    (∏ c : BlockCandidate states x, f c.1.1 c.1.2) =
      ∏ b, ∏ e ∈ states b (x b), f b e := by
  classical
  rw [← Finset.prod_subtype (Finset.univ.filter
    (fun be : B × E => be.2 ∈ states be.1 (x be.1))) (by simp)
    (fun be : B × E => f be.1 be.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp

omit [Fintype S] in
/-- The actual unlabeled output generator is bounded, conditionally on all
local matching outcomes, by the product of their retained edge factors. -/
theorem gluedState_conditional_product (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (states : B → S → Finset E) (resources : E → Finset V)
    (hne : ∀ e, (resources e).Nonempty)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ resources e)
      (fun e => e ∈ states b s)) (x : B → S) (a : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) :
    (∑ choice, independentWeight p choice *
        ∏ e ∈ gluedState states resources choice x, (1 + a e)) ≤
      ∏ b, ∏ e ∈ states b (x b),
        (1 + (∏ v ∈ resources e, p v (some b)) * a e) := by
  classical
  have h := categorical_generating_le_product p hp hnorm
    (fun c : BlockCandidate states x => resources c.1.2) (fun c => c.1.1)
    (blockCandidate_separated states resources hmatch x)
    (fun c => a c.1.2) (fun c => ha c.1.2)
  have hgen (choice : V → Option B) :
      (∏ e ∈ gluedState states resources choice x, (1 + a e)) =
        ∏ c ∈ categoricalState (fun c : BlockCandidate states x => resources c.1.2)
          (fun c => c.1.1) choice, (1 + a c.1.2) := by
    unfold gluedState
    exact Finset.prod_image (candidate_projection_injective states resources hne choice x)
  simp_rw [hgen]
  exact h.trans_eq (candidate_product_by_blocks states x
    (fun b e => 1 + (∏ v ∈ resources e, p v (some b)) * a e))

def retentionFactor (p : V → Option B → ℝ) (resources : E → Finset V)
    (b : B) (e : E) : ℝ := ∏ v ∈ resources e, p v (some b)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] in
theorem retentionFactor_nonneg (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (resources : E → Finset V) (b : B) (e : E) :
    0 ≤ retentionFactor p resources b e :=
  Finset.prod_nonneg (fun v _ => hp v _)

/-- Full product-Poisson bound for the actual categorical gluing of independent
local finite matching laws. The proof first conditions on local outcomes,
uses the proved conditional product bound, and then factors their independent
expectations. No averaging of exponential bounds is used. -/
theorem gluedState_poisson (p : V → Option B → ℝ) (q : B → S → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (hq : ∀ b s, 0 ≤ q b s)
    (states : B → S → Finset E) (resources : E → Finset V)
    (hne : ∀ e, (resources e).Nonempty)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ resources e)
      (fun e => e ∈ states b s))
    (z : B → E → ℝ)
    (hlocal : ∀ b (t : E → ℝ), (∀ e, 0 ≤ t e) →
      (∑ s, q b s * ∏ e ∈ states b s, (1 + t e)) ≤
        Real.exp (∑ e, z b e * t e))
    (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) :
    (∑ x : B → S, independentWeight q x *
        ∑ choice, independentWeight p choice *
          ∏ e ∈ gluedState states resources choice x, (1 + a e)) ≤
      Real.exp (∑ e, (∑ b, retentionFactor p resources b e * z b e) * a e) := by
  have hβ : ∀ b e, 0 ≤ retentionFactor p resources b e :=
    retentionFactor_nonneg p hp resources
  calc
    (∑ x : B → S, independentWeight q x *
        ∑ choice, independentWeight p choice *
          ∏ e ∈ gluedState states resources choice x, (1 + a e)) ≤
        ∑ x : B → S, independentWeight q x *
          ∏ b, ∏ e ∈ states b (x b),
            (1 + retentionFactor p resources b e * a e) := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left
        (gluedState_conditional_product p hp hnorm states resources hne hmatch x a ha)
        (independentWeight_nonneg q hq x)
    _ = ∏ b, ∑ s, q b s * ∏ e ∈ states b s,
        (1 + retentionFactor p resources b e * a e) :=
      independentWeight_product_expectation q
        (fun b s => ∏ e ∈ states b s,
          (1 + retentionFactor p resources b e * a e))
    _ ≤ ∏ b, Real.exp (∑ e, z b e * (retentionFactor p resources b e * a e)) := by
      apply Finset.prod_le_prod₀
      · intro b _
        apply Finset.sum_nonneg
        intro s _
        exact mul_nonneg (hq b s) (Finset.prod_nonneg (fun e _ =>
          add_nonneg zero_le_one (mul_nonneg (hβ b e) (ha e))))
      · intro b _
        exact hlocal b (fun e => retentionFactor p resources b e * a e)
          (fun e => mul_nonneg (hβ b e) (ha e))
    _ = Real.exp (∑ b, ∑ e, z b e * (retentionFactor p resources b e * a e)) :=
      (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (∑ e, (∑ b, retentionFactor p resources b e * z b e) * a e) := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ac_rfl

omit [Fintype S] in
theorem gluedState_two_endpoint_event (states : B → S → Finset E)
    (left right : E → V) (choice : V → Option B) (x : B → S) (e : E) :
    e ∈ gluedState states (fun f => {left f, right f}) choice x ↔
      ∃ b, edgeOrigin (fun b s => e ∈ states b s) (left e) (right e) b (choice, x) := by
  rw [gluedState_mem_iff]
  constructor
  · rintro ⟨b, he, hc⟩
    exact ⟨b, hc (left e) (by simp), hc (right e) (by simp), he⟩
  · rintro ⟨b, hl, hr, he⟩
    refine ⟨b, he, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    · simpa [hv] using hl
    · simpa [hv] using hr

theorem finiteMass_eq_sum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (event : Ω → Prop) [DecidablePred event] :
    finiteMass w event = ∑ ω, if event ω then w ω else 0 := by
  unfold finiteMass
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : event ω <;> simp [hω]

/-- Complete finite-law constructor for the categorical gluing of local
Poisson matching laws. Distinct endpoints explicitly connect edge origins,
incidence matching support, and the two vertex retention factors. -/
def glueFinitePoissonLaw (p : V → Option B → ℝ)
    (hp : ∀ v c, 0 ≤ p v c) (hnorm : ∀ v, ∑ c, p v c = 1)
    (states : B → S → Finset E) (left right : E → V)
    (hdistinct : ∀ e, left e ≠ right e)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ states b s))
    (z : B → E → ℝ) (laws : ∀ b, FinitePoissonLaw (states b) (z b)) :
    FinitePoissonLaw
      (fun ω : (V → Option B) × (B → S) =>
        gluedState states (fun e => {left e, right e}) ω.1 ω.2)
      (fun e => ∑ b, p (left e) (some b) * p (right e) (some b) * z b e) := by
  classical
  let q : B → S → ℝ := fun b => (laws b).weight
  have hq : ∀ b s, 0 ≤ q b s := fun b s => (laws b).nonneg s
  have hqnorm : ∀ b, ∑ s, q b s = 1 := fun b => (laws b).normalized
  refine
    { weight := fun ω => independentWeight p ω.1 * independentWeight q ω.2
      nonneg := fun ω => mul_nonneg (independentWeight_nonneg p hp ω.1)
        (independentWeight_nonneg q hq ω.2)
      normalized := ?_
      marginal := ?_
      poisson := ?_ }
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, independentWeight_sum q hqnorm, mul_one]
    exact independentWeight_sum p hnorm
  · intro e
    have hm := retainedEdge_marginal p q hnorm hqnorm
      (fun b s => e ∈ states b s) (left e) (right e) (hdistinct e)
    have hlocalmass (b : B) : finiteMass (q b) (fun s => e ∈ states b s) = z b e := by
      rw [finiteMass_eq_sum]
      exact (laws b).marginal e
    calc
      (∑ ω : (V → Option B) × (B → S),
          if e ∈ gluedState states (fun f => {left f, right f}) ω.1 ω.2 then
            independentWeight p ω.1 * independentWeight q ω.2 else 0) =
          finiteMass
            (fun ω : (V → Option B) × (B → S) =>
              independentWeight p ω.1 * independentWeight q ω.2)
            (fun ω => ∃ b, edgeOrigin (fun b s => e ∈ states b s)
              (left e) (right e) b ω) := by
        unfold finiteMass
        apply Finset.sum_congr rfl
        intro ω _
        have hiff := gluedState_two_endpoint_event states left right ω.1 ω.2 e
        by_cases he : e ∈ gluedState states (fun f => {left f, right f}) ω.1 ω.2
        · simp [he, hiff.mp he]
        · have hn : ¬ ∃ b, edgeOrigin (fun b s => e ∈ states b s)
              (left e) (right e) b ω := fun h => he (hiff.mpr h)
          simp [he, hn]
      _ = ∑ b, p (left e) (some b) * p (right e) (some b) *
          finiteMass (q b) (fun s => e ∈ states b s) := hm
      _ = ∑ b, p (left e) (some b) * p (right e) (some b) * z b e := by
        simp only [hlocalmass]
  · intro a ha
    have hne (e : E) : ({left e, right e} : Finset V).Nonempty :=
      ⟨left e, by simp⟩
    have hl := gluedState_poisson p q hp hnorm hq states
      (fun e => {left e, right e}) hne hmatch z
      (fun b t ht => (laws b).poisson t ht) a ha
    have hβ (b : B) (e : E) :
        retentionFactor p (fun e => {left e, right e}) b e =
          p (left e) (some b) * p (right e) (some b) := by
      simp [retentionFactor, hdistinct e]
    have hgen :
        (∑ ω : (V → Option B) × (B → S),
          (independentWeight p ω.1 * independentWeight q ω.2) *
            ∏ e ∈ gluedState states (fun f => {left f, right f}) ω.1 ω.2, (1 + a e)) =
        ∑ x : B → S, independentWeight q x *
          ∑ choice, independentWeight p choice *
            ∏ e ∈ gluedState states (fun f => {left f, right f}) choice x, (1 + a e) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro choice _
      ac_rfl
    rw [hgen]
    simpa only [hβ] using hl

end BlockCandidates

end

end UnifiedPSD.MatchingGenerating
