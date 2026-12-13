import UnifiedPSD.DeterministicSelection
import UnifiedPSD.MatchingGenerating

/-!
# One explicit categorical allocation and its two consequences

The expected allocated vector is proved from the actual endpoint indicators;
it is not supplied as a barycenter hypothesis. The same categorical weights
then compose finite Poisson laws. Matrix realization and recursive graph
decomposition are separate statements, not hidden premises of a graph theorem.
-/

open scoped BigOperators

namespace UnifiedPSD.AllocationPrinciple

open BlockComposition MatchingGenerating PoissonRankTwo

noncomputable section

variable {B V E S : Type*} [Fintype B] [Fintype V] [Fintype E] [Fintype S]
  [DecidableEq B] [DecidableEq V] [DecidableEq E]

omit [DecidableEq B] in
/-- Distinct exponents in distinct pieces preserve one vertex budget. -/
theorem heterogeneous_rpow_budget (d p : B → ℝ)
    (hd : ∀ b, 0 ≤ d b) (hbudget : ∑ b, d b ≤ 1) (hp : ∀ b, 1 ≤ p b) :
    (∀ b, 0 ≤ (d b) ^ (p b)) ∧ (∑ b, (d b) ^ (p b)) ≤ 1 := by
  constructor
  · intro b
    exact Real.rpow_nonneg (hd b) (p b)
  · calc
      (∑ b, (d b) ^ (p b)) ≤ ∑ b, d b := by
        apply Finset.sum_le_sum
        intro b _
        exact Real.rpow_le_self_of_le_one (hd b)
          (budget_coordinate_le_one d hd hbudget b) (hp b)
      _ ≤ 1 := hbudget

def allocatedCoordinate (q : B → E → ℝ) (left right : E → V)
    (choice : V → Option B) (e : E) : ℝ :=
  ∑ b, (if choice (left e) = some b then 1 else 0) *
    (if choice (right e) = some b then 1 else 0) * q b e

def targetCoordinate (α : V → B → ℝ) (q : B → E → ℝ)
    (left right : E → V) (e : E) : ℝ :=
  ∑ b, α (left e) b * α (right e) b * q b e

theorem endpoint_indicator_moment (p : V → Option B → ℝ)
    (hnorm : ∀ v, ∑ c, p v c = 1) (u v : V) (hne : u ≠ v) (b : B) :
    (∑ choice : V → Option B, independentWeight p choice *
      (if choice u = some b then 1 else 0) *
      (if choice v = some b then 1 else 0)) = p u (some b) * p v (some b) := by
  have h := independentWeight_two_coordinate_expectation p hnorm u v hne
    (fun c => if c = some b then 1 else 0)
    (fun c => if c = some b then 1 else 0)
  simpa [mul_ite] using h

omit [Fintype E] [DecidableEq E] in
/-- Exact first moment of the explicitly allocated coordinates. -/
theorem allocated_barycenter (α : V → B → ℝ) (q : B → E → ℝ)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) (e : E) :
    (∑ choice : V → Option B,
      independentWeight (fun v => categoricalWeight (α v)) choice *
        allocatedCoordinate q left right choice e) =
      targetCoordinate α q left right e := by
  classical
  unfold allocatedCoordinate targetCoordinate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ choice : V → Option B,
        independentWeight (fun v => categoricalWeight (α v)) choice *
          ((if choice (left e) = some b then 1 else 0) *
            (if choice (right e) = some b then 1 else 0) * q b e)) =
        (∑ choice : V → Option B,
          independentWeight (fun v => categoricalWeight (α v)) choice *
            (if choice (left e) = some b then 1 else 0) *
            (if choice (right e) = some b then 1 else 0)) * q b e := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro choice _
      ring
    _ = α (left e) b * α (right e) b * q b e := by
      rw [endpoint_indicator_moment _ (fun v => categoricalWeight_sum (α v))
        (left e) (right e) (hdistinct e) b]
      rfl

omit [DecidableEq E] in
/-- Signed selection follows without assuming the first-moment identity. -/
theorem allocated_signed_selection (α : V → B → ℝ) (q : B → E → ℝ)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1) (w : E → ℝ) :
    ∃ choice : V → Option B,
      (∑ e, w e * targetCoordinate α q left right e) ≤
        ∑ e, w e * allocatedCoordinate q left right choice e := by
  let p : V → Option B → ℝ := fun v => categoricalWeight (α v)
  have hp : ∀ v c, 0 ≤ p v c := fun v => categoricalWeight_nonneg (α v) (hα v) (hbudget v)
  have hpn : ∀ v, ∑ c, p v c = 1 := fun v => categoricalWeight_sum (α v)
  obtain ⟨choice, hchoice⟩ := DeterministicSelection.exists_linear_objective_ge_barycenter
    (independentWeight p) (allocatedCoordinate q left right) w
    (independentWeight_nonneg p hp) (independentWeight_sum p hpn)
  refine ⟨choice, ?_⟩
  simpa only [p, allocated_barycenter α q left right hdistinct] using hchoice

/-- The identical vertex budgets construct an actual finite Poisson law. -/
def allocatedPoissonLaw (α : V → B → ℝ)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (states : B → S → Finset E) (left right : E → V)
    (hdistinct : ∀ e, left e ≠ right e)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ states b s))
    (z : B → E → ℝ) (laws : ∀ b, FinitePoissonLaw (states b) (z b)) :
    FinitePoissonLaw
      (fun ω : (V → Option B) × (B → S) =>
        gluedState states (fun e => {left e, right e}) ω.1 ω.2)
      (targetCoordinate α z left right) := by
  exact glueFinitePoissonLaw (fun v => categoricalWeight (α v))
    (fun v => categoricalWeight_nonneg (α v) (hα v) (hbudget v))
    (fun v => categoricalWeight_sum (α v)) states left right hdistinct hmatch z laws

/-- One explicitly constructed allocation gives the two mathematical endpoints.
No rationality, graph decomposition, or global optimum is assumed here. -/
theorem common_budget_principle (α : V → B → ℝ) (q : B → E → ℝ)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (states : B → S → Finset E) (left right : E → V)
    (hdistinct : ∀ e, left e ≠ right e)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ states b s))
    (z : B → E → ℝ) (laws : ∀ b, FinitePoissonLaw (states b) (z b)) (w : E → ℝ) :
    (∃ choice : V → Option B,
      (∑ e, w e * targetCoordinate α q left right e) ≤
        ∑ e, w e * allocatedCoordinate q left right choice e) ∧
    Nonempty (FinitePoissonLaw
      (fun ω : (V → Option B) × (B → S) =>
        gluedState states (fun e => {left e, right e}) ω.1 ω.2)
      (targetCoordinate α z left right)) := by
  exact ⟨allocated_signed_selection α q left right hdistinct hα hbudget w,
    ⟨allocatedPoissonLaw α hα hbudget states left right hdistinct hmatch z laws⟩⟩

end

end UnifiedPSD.AllocationPrinciple
