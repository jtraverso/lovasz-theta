import OAI.Combinatorics.PerfectMatching.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Exact reduction of optional weighted matching to complete perfect matching.

The input edge set consists of sorted pairs. A matching is completed on two
copies of the vertices by copying its edges to both sides and using vertical
edges at uncovered vertices. Only original allowed edges have nonzero weight.
Projection therefore preserves the value of every perfect matching, including
with signed weights. No large penalty or positivity assumption is needed.
-/

open scoped BigOperators
namespace UnifiedPSD.SortedMatchingDoubling
open OAI.BinaryMatching OAI.MatchingEntropy

variable {n : ℕ}

def Incident (v : Fin n) (e : Pair n) : Prop := e.val.1 = v ∨ e.val.2 = v

instance (v : Fin n) (e : Pair n) : Decidable (Incident v e) :=
  inferInstanceAs (Decidable (e.val.1 = v ∨ e.val.2 = v))

def IsMatching (M : Finset (Pair n)) : Prop :=
  ∀ v e, e ∈ M → Incident v e → ∀ f, f ∈ M → Incident v f → e = f

def Covered (M : Finset (Pair n)) (v : Fin n) : Prop :=
  ∃ e ∈ M, Incident v e

instance (M : Finset (Pair n)) (v : Fin n) : Decidable (Covered M v) :=
  inferInstanceAs (Decidable (∃ e ∈ M, Incident v e))

def leftPair (e : Pair n) : Pair (n + n) :=
  ⟨(Fin.castAdd n e.val.1, Fin.castAdd n e.val.2), e.property⟩

def rightPair (e : Pair n) : Pair (n + n) :=
  ⟨(Fin.natAdd n e.val.1, Fin.natAdd n e.val.2), by
    change n + e.val.1.val < n + e.val.2.val
    exact Nat.add_lt_add_left e.property n⟩

def verticalPair (v : Fin n) : Pair (n + n) :=
  ⟨(Fin.castAdd n v, Fin.natAdd n v), by
    change v.val < n + v.val
    have hv := v.isLt
    omega⟩

theorem leftPair_injective : Function.Injective (@leftPair n) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact congrArg (fun g : Pair (n + n) => g.val.1.val) h
  · exact congrArg (fun g : Pair (n + n) => g.val.2.val) h

theorem rightPair_injective : Function.Injective (@rightPair n) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · have hh := congrArg (fun g : Pair (n + n) => g.val.1.val) h
    change n + e.val.1.val = n + f.val.1.val at hh
    omega
  · have hh := congrArg (fun g : Pair (n + n) => g.val.2.val) h
    change n + e.val.2.val = n + f.val.2.val at hh
    omega

theorem leftPair_ne_rightPair (e f : Pair n) : leftPair e ≠ rightPair f := by
  intro h
  have hh := congrArg (fun g : Pair (n + n) => g.val.1.val) h
  change e.val.1.val = n + f.val.1.val at hh
  have he := e.val.1.isLt
  omega

theorem leftPair_ne_verticalPair (e : Pair n) (v : Fin n) :
    leftPair e ≠ verticalPair v := by
  intro h
  have hh := congrArg (fun g : Pair (n + n) => g.val.2.val) h
  change e.val.2.val = n + v.val at hh
  have he := e.val.2.isLt
  omega

@[simp] theorem incident_left_left (v : Fin n) (e : Pair n) :
    Incident (Fin.castAdd n v) (leftPair e) ↔ Incident v e := by
  simp [Incident, leftPair, Fin.ext_iff]

@[simp] theorem incident_right_right (v : Fin n) (e : Pair n) :
    Incident (Fin.natAdd n v) (rightPair e) ↔ Incident v e := by
  simp [Incident, rightPair, Fin.ext_iff]

@[simp] theorem not_incident_left_right (v : Fin n) (e : Pair n) :
    ¬ Incident (Fin.castAdd n v) (rightPair e) := by
  intro h
  rcases h with h | h
  · have hh := congrArg Fin.val h
    change n + e.val.1.val = v.val at hh
    have hv := v.isLt
    omega
  · have hh := congrArg Fin.val h
    change n + e.val.2.val = v.val at hh
    have hv := v.isLt
    omega

@[simp] theorem not_incident_right_left (v : Fin n) (e : Pair n) :
    ¬ Incident (Fin.natAdd n v) (leftPair e) := by
  intro h
  rcases h with h | h
  · have hh := congrArg Fin.val h
    change e.val.1.val = n + v.val at hh
    have he := e.val.1.isLt
    omega
  · have hh := congrArg Fin.val h
    change e.val.2.val = n + v.val at hh
    have he := e.val.2.isLt
    omega

@[simp] theorem incident_left_vertical (v a : Fin n) :
    Incident (Fin.castAdd n v) (verticalPair a) ↔ a = v := by
  constructor
  · intro h
    rcases h with h | h
    · apply Fin.ext
      exact congrArg (fun x : Fin (n + n) => x.val) h
    · have hh := congrArg Fin.val h
      change n + a.val = v.val at hh
      have hv := v.isLt
      omega
  · rintro rfl
    exact Or.inl rfl

@[simp] theorem incident_right_vertical (v a : Fin n) :
    Incident (Fin.natAdd n v) (verticalPair a) ↔ a = v := by
  constructor
  · intro h
    rcases h with h | h
    · have hh := congrArg Fin.val h
      change a.val = n + v.val at hh
      have ha := a.isLt
      omega
    · apply Fin.ext
      have hh := congrArg Fin.val h
      change n + a.val = n + v.val at hh
      omega
  · rintro rfl
    exact Or.inr rfl

def completion (M : Finset (Pair n)) : Finset (Pair (n + n)) :=
  (M.image leftPair ∪ M.image rightPair) ∪
    ((Finset.univ.filter fun v => ¬ Covered M v).image verticalPair)

theorem left_mem_completion {M : Finset (Pair n)} {e : Pair n} (he : e ∈ M) :
    leftPair e ∈ completion M := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))

theorem right_mem_completion {M : Finset (Pair n)} {e : Pair n} (he : e ∈ M) :
    rightPair e ∈ completion M := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))

theorem vertical_mem_completion {M : Finset (Pair n)} {v : Fin n}
    (hv : ¬ Covered M v) : verticalPair v ∈ completion M := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)

theorem completion_left_unique {M : Finset (Pair n)} (hM : IsMatching M) (v : Fin n) :
    ∃! e, e ∈ completion M ∧ Incident (Fin.castAdd n v) e := by
  by_cases hv : Covered M v
  · obtain ⟨a, ha, hav⟩ := hv
    refine ⟨leftPair a, ⟨left_mem_completion ha, (incident_left_left v a).mpr hav⟩, ?_⟩
    intro f hf
    rcases Finset.mem_union.mp hf.1 with hf' | hf'
    · rcases Finset.mem_union.mp hf' with hf' | hf'
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf'
        exact congrArg leftPair (hM v b hb ((incident_left_left v b).mp hf.2) a ha hav)
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf'
        exact (not_incident_left_right v b hf.2).elim
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf'
      have hbv := (incident_left_vertical v b).mp hf.2
      exact ((Finset.mem_filter.mp hb).2 (hbv ▸ ⟨a, ha, hav⟩)).elim
  · refine ⟨verticalPair v, ⟨vertical_mem_completion hv, (incident_left_vertical v v).mpr rfl⟩, ?_⟩
    intro f hf
    rcases Finset.mem_union.mp hf.1 with hf' | hf'
    · rcases Finset.mem_union.mp hf' with hf' | hf'
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf'
        exact (hv ⟨b, hb, (incident_left_left v b).mp hf.2⟩).elim
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf'
        exact (not_incident_left_right v b hf.2).elim
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf'
      exact congrArg verticalPair ((incident_left_vertical v b).mp hf.2)

theorem completion_right_unique {M : Finset (Pair n)} (hM : IsMatching M) (v : Fin n) :
    ∃! e, e ∈ completion M ∧ Incident (Fin.natAdd n v) e := by
  by_cases hv : Covered M v
  · obtain ⟨a, ha, hav⟩ := hv
    refine ⟨rightPair a, ⟨right_mem_completion ha, (incident_right_right v a).mpr hav⟩, ?_⟩
    intro f hf
    rcases Finset.mem_union.mp hf.1 with hf' | hf'
    · rcases Finset.mem_union.mp hf' with hf' | hf'
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf'
        exact (not_incident_right_left v b hf.2).elim
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf'
        exact congrArg rightPair (hM v b hb ((incident_right_right v b).mp hf.2) a ha hav)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf'
      have hbv := (incident_right_vertical v b).mp hf.2
      exact ((Finset.mem_filter.mp hb).2 (hbv ▸ ⟨a, ha, hav⟩)).elim
  · refine ⟨verticalPair v, ⟨vertical_mem_completion hv, (incident_right_vertical v v).mpr rfl⟩, ?_⟩
    intro f hf
    rcases Finset.mem_union.mp hf.1 with hf' | hf'
    · rcases Finset.mem_union.mp hf' with hf' | hf'
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf'
        exact (not_incident_right_left v b hf.2).elim
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf'
        exact (hv ⟨b, hb, (incident_right_right v b).mp hf.2⟩).elim
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf'
      exact congrArg verticalPair ((incident_right_vertical v b).mp hf.2)

theorem completion_perfect {M : Finset (Pair n)} (hM : IsMatching M) :
    (completeGraph (n + n)).IsPerfectMatching (completion M) := by
  intro v
  exact Fin.addCases (completion_left_unique hM) (completion_right_unique hM) v

@[simp] theorem leftPair_mem_completion (M : Finset (Pair n)) (e : Pair n) :
    leftPair e ∈ completion M ↔ e ∈ M := by
  constructor
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp he
        exact leftPair_injective hea ▸ ha
      · obtain ⟨a, _, hea⟩ := Finset.mem_image.mp he
        exact (leftPair_ne_rightPair e a hea.symm).elim
    · obtain ⟨a, _, hea⟩ := Finset.mem_image.mp he
      exact (leftPair_ne_verticalPair e a hea.symm).elim
  · exact left_mem_completion

def projection (A : Finset (Pair n)) (M : Finset (Pair (n + n))) : Finset (Pair n) :=
  A.filter fun e => leftPair e ∈ M

theorem projection_subset (A : Finset (Pair n)) (M : Finset (Pair (n + n))) :
    projection A M ⊆ A := Finset.filter_subset _ _

theorem projection_matching (A : Finset (Pair n)) {M : Finset (Pair (n + n))}
    (hM : (completeGraph (n + n)).IsPerfectMatching M) : IsMatching (projection A M) := by
  intro v e he hev f hf hfv
  apply leftPair_injective
  exact (hM (Fin.castAdd n v)).unique
    ⟨(Finset.mem_filter.mp he).2, (incident_left_left v e).mpr hev⟩
    ⟨(Finset.mem_filter.mp hf).2, (incident_left_left v f).mpr hfv⟩

theorem projection_completion {A M : Finset (Pair n)} (hMA : M ⊆ A) :
    projection A (completion M) = M := by
  ext e
  simp only [projection, Finset.mem_filter, leftPair_mem_completion]
  exact ⟨fun h => h.2, fun h => ⟨hMA h, h⟩⟩

def liftedWeight (A : Finset (Pair n)) (w : Pair n → ℤ) (e : Pair (n + n)) : ℤ :=
  ∑ a ∈ A, if leftPair a = e then w a else 0

theorem score_projection (A : Finset (Pair n)) (w : Pair n → ℤ)
    (M : Finset (Pair (n + n))) :
    (∑ e ∈ M, liftedWeight A w e) = ∑ e ∈ projection A M, w e := by
  unfold liftedWeight
  rw [Finset.sum_comm]
  simp [projection, Finset.sum_filter]

theorem score_completion {A M : Finset (Pair n)} (hMA : M ⊆ A) (w : Pair n → ℤ) :
    (∑ e ∈ completion M, liftedWeight A w e) = ∑ e ∈ M, w e := by
  rw [score_projection, projection_completion hMA]

/-- The actual finite-input decision reduction, with no matching oracle
or graph realization supplied as a hypothesis. -/
theorem threshold_iff (A : Finset (Pair n)) (w : Pair n → ℤ) (K : ℤ) :
    (∃ M, M ⊆ A ∧ IsMatching M ∧ K ≤ ∑ e ∈ M, w e) ↔
      ∃ M : (completeGraph (n + n)).Matching, K ≤ ∑ e ∈ M.val, liftedWeight A w e := by
  constructor
  · rintro ⟨M, hMA, hM, hK⟩
    refine ⟨⟨completion M, completion_perfect hM⟩, ?_⟩
    simpa only [score_completion hMA] using hK
  · rintro ⟨M, hK⟩
    refine ⟨projection A M.val, projection_subset A M.val, projection_matching A M.property, ?_⟩
    rwa [score_projection] at hK

end UnifiedPSD.SortedMatchingDoubling
