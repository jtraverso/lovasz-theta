import AllocationMessages

/-! # Actual selected-set configurations and leaf-block compatibility -/

open scoped BigOperators

namespace UnifiedPSD.BlockAllocationStates

open BlockLeafElimination

variable {V : Type*} [DecidableEq V]

abbrev Selection (V : Type*) := Finset V → Finset V

def Feasible (A : Finset (Finset V)) (s : Selection V) : Prop :=
  (∀ B ∈ A, s B ⊆ B) ∧ (∀ B ∉ A, s B = ∅) ∧
    ∀ B ∈ A, ∀ C ∈ A, B ≠ C → Disjoint (s B) (s C)

def Used (A : Finset (Finset V)) (s : Selection V) (v : V) : Prop :=
  ∃ B ∈ A, v ∈ s B

instance (A : Finset (Finset V)) (s : Selection V) (v : V) : Decidable (Used A s v) :=
  inferInstanceAs (Decidable (∃ B ∈ A, v ∈ s B))

def remove (s : Selection V) (B : Finset V) : Selection V := Function.update s B ∅

def insert (s : Selection V) (B S : Finset V) : Selection V := Function.update s B S

omit [DecidableEq V] in
theorem empty_feasible : Feasible (∅ : Finset (Finset V)) (fun _ => ∅) := by
  simp [Feasible]

theorem remove_feasible {A : Finset (Finset V)} {s : Selection V}
    (hs : Feasible A s) (B : Finset V) : Feasible (A.erase B) (remove s B) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro C hC
    have hh := Finset.mem_erase.mp hC
    simpa [remove,hh.1] using hs.1 C hh.2
  · intro C hC
    by_cases hc : C = B
    · subst C; simp [remove]
    · have hn : C ∉ A := fun ha => hC (Finset.mem_erase.mpr ⟨hc,ha⟩)
      simp [remove,hc,hs.2.1 C hn]
  · intro C hC D hD hCD
    have hc := Finset.mem_erase.mp hC
    have hd := Finset.mem_erase.mp hD
    simpa [remove,hc.1,hd.1] using hs.2.2 C hc.2 D hd.2 hCD

theorem insert_remove (s : Selection V) (B : Finset V) : insert (remove s B) B (s B) = s := by
  ext C
  by_cases hc : C = B <;> simp [insert,remove,hc]

theorem used_insert {A : Finset (Finset V)} {B : Finset V} (hB : B ∈ A)
    (s : Selection V) (S : Finset V) (v : V) :
    Used A (insert s B S) v ↔ v ∈ S ∨ Used (A.erase B) s v := by
  classical
  constructor
  · rintro ⟨C,hC,hv⟩
    by_cases hc : C = B
    · subst C
      exact Or.inl (by simpa [insert] using hv)
    · exact Or.inr ⟨C,Finset.mem_erase.mpr ⟨hc,hC⟩,by simpa [insert,hc] using hv⟩
  · rintro (hv | ⟨C,hC,hv⟩)
    · exact ⟨B,hB,by simpa [insert] using hv⟩
    · have hc := Finset.mem_erase.mp hC
      exact ⟨C,hc.2,by simpa [insert,hc.1] using hv⟩

/-- Only the single attachment vertex of a leaf can already be used by
the remaining selected blocks. -/
theorem used_in_leaf_eq_parent {A : Finset (Finset V)} {B : Finset V} {p v : V}
    (hboundary : boundary A B ∅ ⊆ {p})
    {s : Selection V} (hs : Feasible (A.erase B) s)
    (hvB : v ∈ B) (hvused : Used (A.erase B) s v) : v = p := by
  obtain ⟨C,hC,hvC⟩ := hvused
  apply Finset.mem_singleton.mp
  apply hboundary
  exact Finset.mem_inter.mpr ⟨hvB,Finset.mem_union.mpr (Or.inl
    (Finset.mem_biUnion.mpr ⟨C,hC,hs.1 C hC hvC⟩))⟩

theorem insert_feasible_iff {A : Finset (Finset V)} {B S : Finset V} {p : V}
    (hB : B ∈ A) (hS : S ⊆ B) (hboundary : boundary A B ∅ ⊆ {p})
    {s : Selection V} (hs : Feasible (A.erase B) s) :
    Feasible A (insert s B S) ↔ (p ∈ S → ¬ Used (A.erase B) s p) := by
  classical
  constructor
  · intro h hp ⟨C,hC,hpC⟩
    have hc := Finset.mem_erase.mp hC
    have hd := h.2.2 B hB C hc.2 hc.1.symm
    apply Finset.disjoint_left.mp hd
    · simpa [insert] using hp
    · simpa [insert,hc.1] using hpC
  · intro hparent
    refine ⟨?_,?_,?_⟩
    · intro C hC
      by_cases hc : C = B
      · subst C; simpa [insert] using hS
      · simpa [insert,hc] using hs.1 C (Finset.mem_erase.mpr ⟨hc,hC⟩)
    · intro C hC
      have hc : C ≠ B := fun he => hC (he ▸ hB)
      have hn : C ∉ A.erase B := fun hh => hC (Finset.mem_of_mem_erase hh)
      simp [insert,hc,hs.2.1 C hn]
    · intro C hC D hD hCD
      by_cases hc : C = B
      · subst C
        have hd : D ≠ B := hCD.symm
        rw [Finset.disjoint_left]
        intro v hvS hvD
        have hvS' : v ∈ S := by simpa [insert] using hvS
        have hvD' : v ∈ s D := by simpa [insert,hd] using hvD
        have hvU : Used (A.erase B) s v := ⟨D,Finset.mem_erase.mpr ⟨hd,hD⟩,hvD'⟩
        have hvp := used_in_leaf_eq_parent hboundary hs (hS hvS') hvU
        subst v
        exact hparent hvS' hvU
      · by_cases hd : D = B
        · subst D
          rw [Finset.disjoint_right]
          intro v hvS hvC
          have hvS' : v ∈ S := by simpa [insert] using hvS
          have hvC' : v ∈ s C := by simpa [insert,hc] using hvC
          have hvU : Used (A.erase B) s v := ⟨C,Finset.mem_erase.mpr ⟨hc,hC⟩,hvC'⟩
          have hvp := used_in_leaf_eq_parent hboundary hs (hS hvS') hvU
          subst v
          exact hparent hvS' hvU
        · simpa [insert,hc,hd] using hs.2.2 C (Finset.mem_erase.mpr ⟨hc,hC⟩)
            D (Finset.mem_erase.mpr ⟨hd,hD⟩) hCD

variable [Fintype V]

noncomputable def score (A : Finset (Finset V)) (localValue : Finset V → Finset V → ℚ)
    (F0 F1 : V → ℚ) (s : Selection V) : ℚ := by
  classical
  exact (∑ B ∈ A,localValue B (s B)) +
    ∑ v, if Used A s v then F1 v else F0 v

def outside (B : Finset V) (F : V → ℚ) : V → ℚ := fun v => if v ∈ B then 0 else F v

/-- Exact score factorization at a leaf, before maximizing its selected
set. The rest interacts only through the attachment vertex p. -/
theorem score_insert {A : Finset (Finset V)} {B S : Finset V} {p : V}
    (hB : B ∈ A) (hp : p ∈ B) (hS : S ⊆ B) (hboundary : boundary A B ∅ ⊆ {p})
    {s : Selection V} (hs : Feasible (A.erase B) s)
    (localValue : Finset V → Finset V → ℚ) (F0 F1 : V → ℚ) :
    score A localValue F0 F1 (insert s B S) =
      score (A.erase B) localValue (outside B F0) (outside B F1) s +
      (if p ∈ S ∨ Used (A.erase B) s p then F1 p else F0 p) +
      (localValue B S + ∑ v ∈ B.erase p,if v ∈ S then F1 v else F0 v) := by
  classical
  have hfactor : (∑ C ∈ A,localValue C (insert s B S C)) =
      localValue B S + ∑ C ∈ A.erase B,localValue C (s C) := by
    rw [← Finset.add_sum_erase A _ hB]
    simp only [insert,Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro C hC
    simp [Function.update_of_ne (Finset.mem_erase.mp hC).1]
  have hpoint (v : V) :
      (if Used A (insert s B S) v then F1 v else F0 v) =
      (if Used (A.erase B) s v then outside B F1 v else outside B F0 v) +
      (if v = p then (if p ∈ S ∨ Used (A.erase B) s p then F1 p else F0 p) else 0) +
      (if v ∈ B.erase p then (if v ∈ S then F1 v else F0 v) else 0) := by
    simp only [used_insert hB]
    by_cases hvp : v = p
    · subst v
      simp [outside,hp]
    · by_cases hvB : v ∈ B
      · have hvU : ¬ Used (A.erase B) s v := fun hh =>
          hvp (used_in_leaf_eq_parent hboundary hs hvB hh)
        simp [outside,hvp,hvB,hvU]
      · have hvS : v ∉ S := fun hh => hvB (hS hh)
        simp [outside,hvp,hvB,hvS]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun v _ => hpoint v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have hlast : (∑ v : V, if v ∈ B.erase p then (if v ∈ S then F1 v else F0 v) else 0) =
      ∑ v ∈ B.erase p,if v ∈ S then F1 v else F0 v := by
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun v => v ∈ B.erase p) = B.erase p := by ext v; simp
    rw [he]
  have hparent : (∑ v : V, if v = p then
      (if p ∈ S ∨ Used (A.erase B) s p then F1 p else F0 p) else 0) =
      (if p ∈ S ∨ Used (A.erase B) s p then F1 p else F0 p) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro v _ hvp; simp [hvp]
    · intro hh; exact (hh (Finset.mem_univ p)).elim
  rw [hparent,hlast] at hsum
  simp only [score]
  rw [hfactor,hsum]
  ring

end UnifiedPSD.BlockAllocationStates
