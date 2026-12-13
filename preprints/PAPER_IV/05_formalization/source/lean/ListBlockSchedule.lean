import ComputableBlockSchedule

/-! # Leaf schedules from a polynomial list of candidate block masks

Repeated masks and empty slots are allowed. The scan selects the first
candidate with a valid parent and erases all its copies. Its proof produces
an ordinary `Schedule` with exactly the computed list of steps.
-/

namespace UnifiedPSD.ListBlockSchedule

open FiniteBlockDecomposition BlockLeafElimination BlockAllocationDP

variable {n : ℕ}

def family (cs : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  cs.toFinset.erase ∅

theorem boundary_member (cs : List (Finset (Fin n))) (B : Finset (Fin n)) (v : Fin n) :
    v ∈ boundary (family cs) B ∅ ↔
      v ∈ B ∧ ∃ C ∈ cs, C ≠ B ∧ v ∈ C := by
  simp only [boundary,family,Finset.union_empty,Finset.mem_inter,Finset.mem_biUnion,
    Finset.mem_erase,List.mem_toFinset]
  constructor
  · rintro ⟨hvB,C,⟨hCB,hC,hmem⟩,hvC⟩
    exact ⟨hvB,C,hmem,hCB,hvC⟩
  · rintro ⟨hvB,C,hmem,hCB,hvC⟩
    have hC : C ≠ ∅ := by intro he; simp [he] at hvC
    exact ⟨hvB,C,⟨hCB,hC,hmem⟩,hvC⟩

def parentOK (cs : List (Finset (Fin n))) (B : Finset (Fin n)) (p : Fin n) : Bool :=
  decide (p ∈ B ∧ boundary (family cs) B ∅ ⊆ {p})

def parent (cs : List (Finset (Fin n))) (B : Finset (Fin n)) : Option (Fin n) :=
  (List.finRange n).find? (parentOK cs B)

def leaf (cs : List (Finset (Fin n))) : Option (Finset (Fin n)) :=
  cs.find? (fun B => (parent cs B).isSome)

def next (cs : List (Finset (Fin n))) : Option (Finset (Fin n) × Fin n) :=
  (leaf cs).bind (fun B => (parent cs B).map (fun p => (B,p)))

theorem parent_spec {cs : List (Finset (Fin n))} {B : Finset (Fin n)} {p : Fin n}
    (h : parent cs B = some p) : p ∈ B ∧ boundary (family cs) B ∅ ⊆ {p} := by
  have hp : parentOK cs B p = true := List.find?_some h
  simpa only [parentOK,decide_eq_true_eq] using hp

theorem parent_exists {cs : List (Finset (Fin n))} {B : Finset (Fin n)}
    (h : ∃ p ∈ B, boundary (family cs) B ∅ ⊆ {p}) : (parent cs B).isSome = true := by
  rw [parent, List.isSome_find?, List.any_eq_true]
  obtain ⟨p,hp,hb⟩ := h
  exact ⟨p,List.mem_finRange p,by simpa only [parentOK,decide_eq_true_eq] using And.intro hp hb⟩

theorem next_spec {cs : List (Finset (Fin n))} {B : Finset (Fin n)} {p : Fin n}
    (h : next cs = some (B,p)) : B ∈ family cs ∧ p ∈ B ∧ boundary (family cs) B ∅ ⊆ {p} := by
  unfold next at h
  cases hl : leaf cs with
  | none => simp [hl] at h
  | some C =>
    cases hp : parent cs C with
    | none => simp [hl,hp] at h
    | some q =>
      simp only [hl,hp,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      have hpar := parent_spec hp
      refine ⟨Finset.mem_erase.mpr ⟨?_,List.mem_toFinset.mpr (List.mem_of_find?_eq_some hl)⟩,
        hpar.1,hpar.2⟩
      intro he
      simpa [he] using hpar.1

theorem next_exists (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (cs : List (Finset (Fin n))) (hcs : family cs ⊆ blocks G S)
    (hne : (family cs).Nonempty) : ∃ B p, next cs = some (B,p) := by
  obtain ⟨B,hB,hboundary⟩ := blocks_have_leaf (family cs) hcs hne ∅ (by simp)
  have hsize := (mem_blocks_iff.mp (hcs hB)).2.1
  have hparent := parent_exists (exists_parent (Finset.card_pos.mp (by omega)) hboundary)
  have hleaf : (leaf cs).isSome = true := by
    rw [leaf,List.isSome_find?,List.any_eq_true]
    exact ⟨B,List.mem_toFinset.mp (Finset.mem_erase.mp hB).2,hparent⟩
  obtain ⟨C,hC⟩ := Option.isSome_iff_exists.mp hleaf
  have hCp := List.find?_some hC
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hCp
  exact ⟨C,p,by simp only [next,hC,hp,Option.bind_some,Option.map_some]⟩

theorem next_none_of_empty {cs : List (Finset (Fin n))} (h : family cs = ∅) : next cs = none := by
  cases he : next cs with
  | none => rfl
  | some bp =>
    have hb := (next_spec he).1
    simp [h] at hb

def eraseCopies (cs : List (Finset (Fin n))) (B : Finset (Fin n)) : List (Finset (Fin n)) :=
  cs.map (fun C => if C = B then ∅ else C)

theorem family_eraseCopies (cs : List (Finset (Fin n))) (B : Finset (Fin n)) :
    family (eraseCopies cs B) = (family cs).erase B := by
  ext C
  simp only [family,eraseCopies,Finset.mem_erase,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨hC, D,hD,he⟩
    by_cases hDB : D = B
    · simp only [hDB,ite_true] at he
      exact (hC he.symm).elim
    · simp only [hDB,ite_false] at he
      subst C
      exact ⟨hDB,hC,hD⟩
  · rintro ⟨hCB,hC,hmem⟩
    exact ⟨hC,C,hmem,by simp only [hCB,ite_false]⟩

def run : ℕ → List (Finset (Fin n)) → List (Finset (Fin n) × Fin n)
  | 0,_ => []
  | k+1,cs => match next cs with
      | none => []
      | some (B,p) => (B,p)::run k (eraseCopies cs B)

def remaining : ℕ → List (Finset (Fin n)) → List (Finset (Fin n))
  | 0,cs => cs
  | k+1,cs => match next cs with
      | none => cs
      | some (B,_) => remaining k (eraseCopies cs B)

theorem eraseCopies_length (cs : List (Finset (Fin n))) (B : Finset (Fin n)) :
    (eraseCopies cs B).length = cs.length := List.length_map ..

theorem remaining_length (k : ℕ) (cs : List (Finset (Fin n))) :
    (remaining k cs).length = cs.length := by
  induction k generalizing cs with
  | zero => rfl
  | succ k ih =>
    simp only [remaining]
    split
    · rfl
    · rw [ih,eraseCopies_length]

theorem run_length_le (k : ℕ) (cs : List (Finset (Fin n))) :
    (run k cs).length ≤ k := by
  induction k generalizing cs with
  | zero => simp [run]
  | succ k ih =>
    simp only [run]
    split
    · simp
    · simp only [List.length_cons]
      exact Nat.add_le_add_right (ih _) 1

def scheduleList : {A : Finset (Finset (Fin n))} → Schedule A → List (Finset (Fin n) × Fin n)
  | _,.nil => []
  | _,.cons B p _ _ _ tail => (B,p)::scheduleList tail

theorem scheduleList_length {A : Finset (Finset (Fin n))} (s : Schedule A) :
    (scheduleList s).length = A.card := by
  have h : (scheduleList s).length = s.length := by
    induction s with
    | nil => rfl
    | cons B p hB hp hb tail ih =>
      simp only [scheduleList,List.length_cons,Schedule.length,ih]
  exact h.trans (Schedule.length_eq_card s)

theorem scheduleList_cast {A B : Finset (Finset (Fin n))} (h : A = B) (s : Schedule A) :
    scheduleList (h ▸ s) = scheduleList s := by
  cases h
  rfl

/-- A polynomial list scan returns the steps of a genuine leaf schedule. -/
theorem run_correct (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (cs : List (Finset (Fin n))) (hcs : family cs ⊆ blocks G S) (k : ℕ)
    (hk : (family cs).card ≤ k) :
    ∃ schedule : Schedule (family cs), scheduleList schedule = run k cs := by
  induction k generalizing cs with
  | zero =>
    have he : family cs = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    rw [he]
    exact ⟨.nil,rfl⟩
  | succ k ih =>
    by_cases he : family cs = ∅
    · have hn := next_none_of_empty he
      rw [he]
      exact ⟨.nil,by simp only [scheduleList,run,hn]⟩
    · have hne := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨B,p,hnext⟩ := next_exists G S cs hcs hne
      obtain ⟨hB,hp,hbound⟩ := next_spec hnext
      have hsub : family (eraseCopies cs B) ⊆ blocks G S := by
        rw [family_eraseCopies]
        exact (Finset.erase_subset B (family cs)).trans hcs
      have hcard : (family (eraseCopies cs B)).card ≤ k := by
        rw [family_eraseCopies,Finset.card_erase_of_mem hB]
        omega
      obtain ⟨tail0,htail0⟩ := ih (eraseCopies cs B) hsub hcard
      let tail : Schedule ((family cs).erase B) := (family_eraseCopies cs B) ▸ tail0
      have htail : scheduleList tail = run k (eraseCopies cs B) := by
        rw [show scheduleList tail = scheduleList tail0 from scheduleList_cast _ _]
        exact htail0
      refine ⟨.cons B p hB hp hbound tail,?_⟩
      simp only [scheduleList,run,hnext,htail]

end UnifiedPSD.ListBlockSchedule
