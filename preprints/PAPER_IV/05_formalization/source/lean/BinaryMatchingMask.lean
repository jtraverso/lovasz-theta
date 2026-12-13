import BinaryOptionalEncoding
import BinaryFiniteBool
import BinaryMatrixTransform

/-! # Polynomial updates of a matching incidence mask

Each edge deletion, insertion and endpoint exclusion is a stored matrix
transformation. The semantic equalities hold for every finite edge set;
no matching or optimization hypothesis is used by these machines.
-/

namespace UnifiedPSD.BinaryMatchingMask
open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open BinaryFiniteBool BinaryOptionalEncoding OptionalMatchingAlgorithm WeightedMatchingRecovery

abbrev Word := List Bool
variable {n : ℕ}
local instance : LinearOrder (Pair n) := edgeOrder n
local instance : DecidableEq (Pair n) := (edgeOrder n).toDecidableEq

def same (e : Pair n) (i j : Fin n) : Prop :=
  (i=e.val.1 ∧ j=e.val.2) ∨ (i=e.val.2 ∧ j=e.val.1)
instance (e : Pair n) (i j : Fin n) : Decidable (same e i j) := inferInstanceAs (Decidable (_ ∨ _))

def incident (e : Pair n) (i j : Fin n) : Prop :=
  i=e.val.1 ∨ i=e.val.2 ∨ j=e.val.1 ∨ j=e.val.2
instance (e : Pair n) (i j : Fin n) : Decidable (incident e i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem same_symm (e : Pair n) (i j : Fin n) : same e i j ↔ same e j i := by
  unfold same
  tauto

theorem incident_symm (e : Pair n) (i j : Fin n) : incident e i j ↔ incident e j i := by
  unfold incident
  tauto

theorem same_at (e f : Pair n) : same e f.val.1 f.val.2 ↔ f=e := by
  constructor
  · rintro (h | h)
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · have hf := f.property
      rw [h.1,h.2] at hf
      exact (lt_asymm hf e.property).elim
  · rintro rfl
    exact Or.inl ⟨rfl,rfl⟩

theorem same_diag (e : Pair n) (i : Fin n) : ¬same e i i := by
  rintro (h | h)
  · exact (ne_of_lt e.property) (h.1.symm.trans h.2)
  · exact (ne_of_lt e.property) (h.2.symm.trans h.1)

theorem incident_at (e f : Pair n) : incident e f.val.1 f.val.2 ↔ ¬Compatible e f := by
  simp only [incident,Compatible,not_and_or,not_not]
  aesop

theorem pairMatrix_transform (w w' : Pair n → ℚ) (F : Fin n → Fin n → ℚ → ℚ)
    (hsym : ∀ i j q,F i j q=F j i q) (hdiag : ∀ i,F i i 0=0)
    (hedge : ∀ e,w' e=F e.val.1 e.val.2 (w e)) (i j : Fin n) :
    pairMatrix w' i j = F i j (pairMatrix w i j) := by
  by_cases hij : i < j
  · simp only [pairMatrix,dite_eq_left hij]
    exact hedge ⟨(i,j),hij⟩
  · by_cases hji : j < i
    · simp only [pairMatrix,dite_eq_right hij,dite_eq_left hji]
      rw [hsym i j]
      exact hedge ⟨(j,i),hji⟩
    · have he : i=j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rw [pairMatrix_diag,pairMatrix_diag,hdiag]

theorem mask_erase (A : Finset (Pair n)) (e : Pair n) (i j : Fin n) :
    maskMatrix (A.erase e) i j = if same e i j then 0 else maskMatrix A i j := by
  apply pairMatrix_transform _ _ (fun i j q => if same e i j then 0 else q)
  · intro i j q
    simp only [same_symm e i j]
  · intro i
    split_ifs <;> rfl
  · intro f
    simp only [same_at]
    by_cases hf : f=e <;> simp [hf]

theorem mask_insert (A : Finset (Pair n)) (e : Pair n) (i j : Fin n) :
    maskMatrix (insert e A) i j = if same e i j then 1 else maskMatrix A i j := by
  apply pairMatrix_transform _ _ (fun i j q => if same e i j then 1 else q)
  · intro i j q
    simp only [same_symm e i j]
  · intro i
    simp only [same_diag,ite_false]
  · intro f
    simp only [same_at]
    by_cases hf : f=e <;> simp [hf]

theorem mask_remainder (A : Finset (Pair n)) (e : Pair n) (i j : Fin n) :
    maskMatrix (compatibleRemainder Compatible A e) i j =
      if incident e i j then 0 else maskMatrix A i j := by
  apply pairMatrix_transform _ _ (fun i j q => if incident e i j then 0 else q)
  · intro i j q
    simp only [incident_symm e i j]
  · intro i
    split_ifs <;> rfl
  · intro f
    simp only [incident_at]
    by_cases hc : Compatible e f
    · have hfe : f≠e := by rintro rfl; exact hc.1 rfl
      simp [compatibleRemainder,hc,hfe]
    · simp [compatibleRemainder,hc]

def edgeFirst : Word → Word := extractPrefix ∘ BinaryMatrixTransform.context
def edgeSecond : Word → Word := discardPrefix ∘ BinaryMatrixTransform.context
noncomputable def edgeFirst_computes : PolyComputes edgeFirst :=
  BinaryMatrixTransform.context_computes.comp extractPrefix_computes
noncomputable def edgeSecond_computes : PolyComputes edgeSecond :=
  BinaryMatrixTransform.context_computes.comp discardPrefix_computes

theorem natural_bits_inj {a b : ℕ} : a.bits = b.bits ↔ a=b := by
  constructor
  · intro h
    have hv := congrArg OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic.value h
    simpa only [OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic.value_bits] using hv
  · rintro rfl
    rfl

def eqWord (a b : Word) : Bool := wordEq (pairBits (a,b))
noncomputable def eqWord_computes {a b : Word → Word} (ha : PolyComputes a) (hb : PolyComputes b) :
    PolyComputes (fun x => [eqWord (a x) (b x)]) := (ha.pair hb).comp wordEq_computes

def sameEntry (x : Word) : Bool :=
  (eqWord (BinaryMatrixTransform.row x) (edgeFirst x) &&
    eqWord (BinaryMatrixTransform.col x) (edgeSecond x)) ||
  (eqWord (BinaryMatrixTransform.row x) (edgeSecond x) &&
    eqWord (BinaryMatrixTransform.col x) (edgeFirst x))

noncomputable def sameEntry_computes : PolyComputes (fun x => [sameEntry x]) :=
  or_computes
    (and_computes (eqWord_computes BinaryMatrixTransform.row_computes edgeFirst_computes)
      (eqWord_computes BinaryMatrixTransform.col_computes edgeSecond_computes))
    (and_computes (eqWord_computes BinaryMatrixTransform.row_computes edgeSecond_computes)
      (eqWord_computes BinaryMatrixTransform.col_computes edgeFirst_computes))

def incidentEntry (x : Word) : Bool :=
  eqWord (BinaryMatrixTransform.row x) (edgeFirst x) ||
  eqWord (BinaryMatrixTransform.row x) (edgeSecond x) ||
  eqWord (BinaryMatrixTransform.col x) (edgeFirst x) ||
  eqWord (BinaryMatrixTransform.col x) (edgeSecond x)

noncomputable def incidentEntry_computes : PolyComputes (fun x => [incidentEntry x]) :=
  or_computes
    (or_computes
      (or_computes (eqWord_computes BinaryMatrixTransform.row_computes edgeFirst_computes)
        (eqWord_computes BinaryMatrixTransform.row_computes edgeSecond_computes))
      (eqWord_computes BinaryMatrixTransform.col_computes edgeFirst_computes))
    (eqWord_computes BinaryMatrixTransform.col_computes edgeSecond_computes)

theorem sameEntry_input (e : Pair n) (A : Finset (Pair n)) (i j : Fin n) :
    sameEntry (BinaryMatrixTransform.callback (BinaryPairCoordinates.code e) (maskMatrix A) i j) =
      decide (same e i j) := by
  simp only [sameEntry,eqWord,wordEq_pair,edgeFirst,edgeSecond,Function.comp_apply,
    BinaryMatrixTransform.context,BinaryMatrixTransform.row,BinaryMatrixTransform.col,
    BinaryMatrixTransform.callback,BinaryMatrixTransform.pack,extractPrefix_pairBits,discardPrefix_pairBits,BinaryPairCoordinates.code,
    natural_bits_inj,Fin.val_inj,←Bool.decide_and,←Bool.decide_or]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

theorem incidentEntry_input (e : Pair n) (A : Finset (Pair n)) (i j : Fin n) :
    incidentEntry (BinaryMatrixTransform.callback (BinaryPairCoordinates.code e) (maskMatrix A) i j) =
      decide (incident e i j) := by
  simp only [incidentEntry,eqWord,wordEq_pair,edgeFirst,edgeSecond,Function.comp_apply,
    BinaryMatrixTransform.context,BinaryMatrixTransform.row,BinaryMatrixTransform.col,
    BinaryMatrixTransform.callback,BinaryMatrixTransform.pack,extractPrefix_pairBits,discardPrefix_pairBits,BinaryPairCoordinates.code,
    natural_bits_inj,Fin.val_inj,←Bool.decide_or,or_assoc]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

noncomputable def eraseEntry (x : Word) : Word :=
  if sameEntry x then BinaryRational.encode 0 else BinaryMatrixTransform.entry x
noncomputable def insertEntry (x : Word) : Word :=
  if sameEntry x then BinaryRational.encode 1 else BinaryMatrixTransform.entry x
noncomputable def remainderEntry (x : Word) : Word :=
  if incidentEntry x then BinaryRational.encode 0 else BinaryMatrixTransform.entry x
noncomputable def eraseEntry_computes : PolyComputes eraseEntry :=
  sameEntry_computes.cond (const_computes (BinaryRational.encode 0)) BinaryMatrixTransform.entry_computes
noncomputable def insertEntry_computes : PolyComputes insertEntry :=
  sameEntry_computes.cond (const_computes (BinaryRational.encode 1)) BinaryMatrixTransform.entry_computes
noncomputable def remainderEntry_computes : PolyComputes remainderEntry :=
  incidentEntry_computes.cond (const_computes (BinaryRational.encode 0)) BinaryMatrixTransform.entry_computes

noncomputable def erase : Word → Word := BinaryMatrixTransform.run eraseEntry
noncomputable def insert : Word → Word := BinaryMatrixTransform.run insertEntry
noncomputable def remainder : Word → Word := BinaryMatrixTransform.run remainderEntry
noncomputable def erase_computes : PolyComputes erase := BinaryMatrixTransform.run_computes eraseEntry_computes
noncomputable def insert_computes : PolyComputes insert := BinaryMatrixTransform.run_computes insertEntry_computes
noncomputable def remainder_computes : PolyComputes remainder := BinaryMatrixTransform.run_computes remainderEntry_computes

def input (A : Finset (Pair n)) (e : Pair n) : Word :=
  BinaryMatrixTransform.pack (BinaryPairCoordinates.code e) (maskMatrix A)

theorem erase_input (A : Finset (Pair n)) (e : Pair n) :
    erase (input A e) = RationalMatrix.encode (maskMatrix (A.erase e)) := by
  apply BinaryMatrixTransform.run_pack
  intro i j
  simp only [eraseEntry,sameEntry_input,
    BinaryMatrixTransform.entry_callback (BinaryPairCoordinates.code e) (maskMatrix A) i j,
    mask_erase,decide_eq_true_eq]
  split_ifs <;> rfl

theorem insert_input (A : Finset (Pair n)) (e : Pair n) :
    insert (input A e) = RationalMatrix.encode (maskMatrix (Insert.insert e A)) := by
  apply BinaryMatrixTransform.run_pack
  intro i j
  simp only [insertEntry,sameEntry_input,
    BinaryMatrixTransform.entry_callback (BinaryPairCoordinates.code e) (maskMatrix A) i j,
    mask_insert,decide_eq_true_eq]
  split_ifs <;> rfl

theorem remainder_input (A : Finset (Pair n)) (e : Pair n) :
    remainder (input A e) = RationalMatrix.encode (maskMatrix (compatibleRemainder Compatible A e)) := by
  apply BinaryMatrixTransform.run_pack
  intro i j
  simp only [remainderEntry,incidentEntry_input,
    BinaryMatrixTransform.entry_callback (BinaryPairCoordinates.code e) (maskMatrix A) i j,
    mask_remainder,decide_eq_true_eq]
  split_ifs <;> rfl

end UnifiedPSD.BinaryMatchingMask
