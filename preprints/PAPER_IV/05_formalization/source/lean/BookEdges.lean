import BookGraphCoordinates
import UnifiedPSD.BookPoisson
import GraphTriangle

/-! Canonical unordered edges and explicit edge labels for a book. -/

open scoped BigOperators

namespace UnifiedPSD.BookEdges

open BookGraphCoordinates BookPoisson GraphAllocation GraphReciprocal GraphTriangle

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance : DecidableRel (@bookGraph ι).Adj := Classical.decRel _

def edgeLabel : BookEdge ι → (@bookGraph ι).edgeSet
  | none => ⟨s(firstHub, secondHub), by simp [SimpleGraph.mem_edgeSet, bookGraph, firstHub, secondHub]⟩
  | some (.inl i) => ⟨s(firstHub, Sum.inr i), by simp [SimpleGraph.mem_edgeSet, bookGraph, firstHub]⟩
  | some (.inr i) => ⟨s(secondHub, Sum.inr i), by simp [SimpleGraph.mem_edgeSet, bookGraph, secondHub]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem edgeLabel_injective : Function.Injective (edgeLabel (ι := ι)) := by
  intro e f h
  have he := congrArg Subtype.val h
  cases e with
  | none => cases f with
    | none => rfl
    | some f => cases f <;> simp [edgeLabel, firstHub, secondHub] at he
  | some e => cases f with
    | none => cases e <;> simp [edgeLabel, firstHub, secondHub] at he
    | some f =>
      cases e <;> cases f <;> simp [edgeLabel, firstHub, secondHub] at he
      all_goals subst_vars; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem edgeLabel_surjective : Function.Surjective (edgeLabel (ι := ι)) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i u v
  have h := bookGraph.mem_edgeSet.mp he
  cases u with
  | inl b => cases v with
    | inl c =>
      cases b <;> cases c <;> simp [bookGraph] at h
      all_goals refine ⟨none, ?_⟩; apply Subtype.ext; simp [edgeLabel, firstHub, secondHub]
    | inr i =>
      cases b with
      | false => exact ⟨some (.inl i), Subtype.ext rfl⟩
      | true => exact ⟨some (.inr i), Subtype.ext rfl⟩
  | inr i => cases v with
    | inl b =>
      cases b with
      | false => refine ⟨some (.inl i), ?_⟩; apply Subtype.ext; exact Sym2.eq_swap
      | true => refine ⟨some (.inr i), ?_⟩; apply Subtype.ext; exact Sym2.eq_swap
    | inr j => exact False.elim h

def edgeEquiv : BookEdge ι ≃ (@bookGraph ι).edgeSet :=
  Equiv.ofBijective edgeLabel ⟨edgeLabel_injective, edgeLabel_surjective⟩

omit [Fintype ι] [DecidableEq ι] in
theorem edge_value (R : Matrix (BookVertex ι) (BookVertex ι) ℝ)
    (hR : SupportedCorrelation bookGraph R) (e : BookEdge ι) :
    R (edgeLeft bookGraph (edgeLabel e)) (edgeRight bookGraph (edgeLabel e)) =
      match e with
      | none => R firstHub secondHub
      | some (.inl i) => R firstHub (.inr i)
      | some (.inr i) => R secondHub (.inr i) := by
  cases e with
  | none => exact edgeOfAdj_value bookGraph R hR (by change false ≠ true; decide : bookGraph.Adj firstHub secondHub)
  | some e => cases e with
    | inl i => exact edgeOfAdj_value bookGraph R hR (by trivial : bookGraph.Adj firstHub (.inr i))
    | inr i => exact edgeOfAdj_value bookGraph R hR (by trivial : bookGraph.Adj secondHub (.inr i))

omit [DecidableEq ι] in
theorem sum_edges (f : (@bookGraph ι).edgeSet → ℝ) :
    (∑ e, f e) = f (edgeLabel none) +
      (∑ i, f (edgeLabel (some (.inl i)))) + ∑ i, f (edgeLabel (some (.inr i))) := by
  rw [← edgeEquiv.sum_comp]
  change (∑ e : BookEdge ι, f (edgeLabel e)) = _
  simp [Fintype.sum_option, Fintype.sum_sum_type, add_assoc]

end

end UnifiedPSD.BookEdges
