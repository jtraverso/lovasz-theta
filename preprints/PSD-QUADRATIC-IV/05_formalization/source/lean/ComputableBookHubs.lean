import GraphLocalRecognition
import Mathlib.Data.Finset.Max

/-! # Executable extraction of the hubs certified by the book test -/

namespace UnifiedPSD.ComputableBookHubs

open GraphLocalRecognition ChordalBookStructure

variable {V : Type*} [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two hubs are found by two finite scans and minima. The proof of
recognition justifies nonemptiness; it does not select the output. -/
def selectBookHubs (B : Finset V) (h : bookTest G B = true) :
    {p : V × V // BookOn G B p.1 p.2} := by
  let A := B.filter (fun a => FiniteBoolTests.any B (fun b => hubTest G B a b) = true)
  have hA : A.Nonempty := by
    obtain ⟨a,b,hab⟩ := (bookTest_eq_true G B).mp h
    exact ⟨a,Finset.mem_filter.mpr ⟨hab.first_mem,
      (FiniteBoolTests.any_eq_true _ _).mpr ⟨b,hab.second_mem,(hubTest_eq_true G B a b).mpr hab⟩⟩⟩
  let a := A.min' hA
  have ha : a ∈ A := A.min'_mem hA
  let C := B.filter (fun b => hubTest G B a b = true)
  have hC : C.Nonempty := by
    obtain ⟨b,hb,hab⟩ := (FiniteBoolTests.any_eq_true _ _).mp (Finset.mem_filter.mp ha).2
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,hab⟩⟩
  let b := C.min' hC
  have hb : b ∈ C := C.min'_mem hC
  exact ⟨(a,b),(hubTest_eq_true G B a b).mp (Finset.mem_filter.mp hb).2⟩

/-- Input recognition and the returned explicit hubs have identical
success conditions. -/
def findBookHubs (B : Finset V) : Option {p : V × V // BookOn G B p.1 p.2} :=
  if h : bookTest G B = true then some (selectBookHubs G B h) else none

@[simp] theorem findBookHubs_isSome (B : Finset V) :
    (findBookHubs G B).isSome = bookTest G B := by
  unfold findBookHubs
  split_ifs with h
  · simp only [Option.isSome_some,h]
  · simp only [Option.isSome_none]
    exact (Bool.eq_false_iff.mpr h).symm

end UnifiedPSD.ComputableBookHubs
