import WidthTwoLaw
import GraphEmbeddingRetention
import GraphTriangle
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Exact retention on complete bipartite graphs with two hubs

Every PSD matrix supplies the two-row budget constraints by Bessel. The
width-two law is transported to actual graph matchings. The reverse bound
comes from an induced square, with the matrix extension proved separately.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphK2m

open GraphAllocation GraphGramCut GraphPairCapacity GraphPoweredRetention GraphReciprocal
open GraphTriangle EdgeLawTransport GeneralPairCapacity CappedTwoSupport

noncomputable section

variable (I : Type*) [Fintype I] [DecidableEq I]

abbrev graph := completeBipartiteGraph Bool I

instance : DecidableRel (graph I).Adj := fun u v =>
  inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))

instance : DecidableRel (completeBipartiteGraph (Fin 2) I).Adj := fun u v =>
  inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))

def edgeLabel (e : Bool × I) : (graph I).edgeSet :=
  ⟨s(Sum.inl e.1, Sum.inr e.2), by simp [graph, completeBipartiteGraph]⟩

omit [Fintype I] [DecidableEq I] in
theorem edgeLabel_injective : Function.Injective (edgeLabel I) := by
  intro e f h
  have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases he with ⟨hb, hi⟩ | ⟨hf, _⟩
  · exact Prod.ext (Sum.inl.inj hb) (Sum.inr.inj hi)
  · cases hf

omit [Fintype I] [DecidableEq I] in
theorem edgeLabel_surjective : Function.Surjective (edgeLabel I) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i u v
  have ha := (graph I).mem_edgeSet.mp he
  cases u with
  | inl b =>
    cases v with
    | inl c => simp [graph, completeBipartiteGraph] at ha
    | inr i => exact ⟨(b, i), rfl⟩
  | inr i =>
    cases v with
    | inl b =>
      refine ⟨(b, i), ?_⟩
      apply Subtype.ext
      exact Sym2.eq_swap
    | inr j => simp [graph, completeBipartiteGraph] at ha

def edgeEquiv : (Bool × I) ≃ (graph I).edgeSet :=
  Equiv.ofBijective (edgeLabel I) ⟨edgeLabel_injective I, edgeLabel_surjective I⟩

omit [Fintype I] in
theorem edgeLabel_compatible (e f : Bool × I) :
    EdgeCompatible (graph I) (edgeLabel I e) (edgeLabel I f) ↔ WidthTwoLaw.Compatible e f := by
  change Disjoint {Sum.inl e.1, Sum.inr e.2} {Sum.inl f.1, Sum.inr f.2} ↔ _
  simp [Finset.disjoint_left, WidthTwoLaw.Compatible, and_comm]

def pairStateGraph (ω : Option ((Bool × I) ⊕ ((Bool × I) × (Bool × I)))) : MatchingState (graph I) :=
  ⟨(pairState WidthTwoLaw.Compatible ω).map (edgeEquiv I).toEmbedding, by
    intro e he f hf hef
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hf
    exact (edgeLabel_compatible I i j).mpr
      (pairState_pairwise WidthTwoLaw.Compatible WidthTwoLaw.compatible_symm ω hi hj
        (fun hij => hef (congrArg (edgeLabel I) hij)))⟩

theorem poisson_of_pairLaw (z : Bool × I → ℝ)
    (h : Nonempty (PoissonRankTwo.FinitePoissonLaw (pairState WidthTwoLaw.Compatible) z)) :
    PoissonAdmissible (graph I) (fun e => z ((edgeEquiv I).symm e)) := by
  obtain ⟨law⟩ := h
  have hlaw := mapLaw (edgeEquiv I).toEmbedding (pairState WidthTwoLaw.Compatible) z law
  have hz : extendByZero (edgeEquiv I).toEmbedding z = fun e => z ((edgeEquiv I).symm e) := by
    funext e
    obtain ⟨i, rfl⟩ := (edgeEquiv I).surjective e
    change extendByZero (edgeEquiv I).toEmbedding z ((edgeEquiv I).toEmbedding i) =
      z ((edgeEquiv I).symm ((edgeEquiv I) i))
    rw [extendByZero_apply, Equiv.symm_apply_apply]
  rw [hz] at hlaw
  exact ⟨pushforwardLaw _ (fun s : MatchingState (graph I) => s.val)
    (pairStateGraph I) (fun _ => rfl) _ hlaw⟩

def squaredRow (R : Matrix (Bool ⊕ I) (Bool ⊕ I) ℝ) (b : Bool) (i : I) : ℝ :=
  R (Sum.inl b) (Sum.inr i) ^ 2

/-- Both row budgets and every column budget come from the original PSD matrix. -/
theorem squaredRow_budgets (R : Matrix (Bool ⊕ I) (Bool ⊕ I) ℝ)
    (hR : SupportedCorrelation (graph I) R) :
    (∀ b i, 0 ≤ squaredRow I R b i) ∧ (∀ b, (∑ i, squaredRow I R b i) ≤ 1) ∧
      ∀ i, squaredRow I R false i + squaredRow I R true i ≤ 1 := by
  obtain ⟨U, rfl⟩ := exists_gram_realization R hR.1
  have hn (u : Bool ⊕ I) : ‖U u‖ = 1 := by
    have hd := hR.2.1 u
    rw [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hd
    nlinarith [norm_nonneg (U u)]
  have hleaves : Orthonormal ℝ (fun i : I => U (Sum.inr i)) := by
    refine ⟨fun i => hn (Sum.inr i), ?_⟩
    intro i j hij
    exact hR.2.2 (Sum.inr i) (Sum.inr j) (fun h => hij (Sum.inr.inj h))
      (by simp [graph, completeBipartiteGraph])
  have hhubs : Orthonormal ℝ (fun b : Bool => U (Sum.inl b)) := by
    refine ⟨fun b => hn (Sum.inl b), ?_⟩
    intro b c hbc
    exact hR.2.2 (Sum.inl b) (Sum.inl c) (fun h => hbc (Sum.inl.inj h))
      (by simp [graph, completeBipartiteGraph])
  refine ⟨fun _ _ => sq_nonneg _, ?_, ?_⟩
  · intro b
    have h := hleaves.sum_inner_products_le (s := Finset.univ) (U (Sum.inl b))
    simpa only [squaredRow, Matrix.gram_apply, Real.norm_eq_abs, sq_abs, hn, one_pow,
      real_inner_comm] using h
  · intro i
    have h := hhubs.sum_inner_products_le (s := Finset.univ) (U (Sum.inr i))
    simpa only [squaredRow, Matrix.gram_apply, Real.norm_eq_abs, sq_abs, hn, one_pow,
      Fintype.sum_bool, add_comm] using h

omit [Fintype I] [DecidableEq I] in
theorem edgeLabel_value (R : Matrix (Bool ⊕ I) (Bool ⊕ I) ℝ)
    (hR : SupportedCorrelation (graph I) R) (b : Bool) (i : I) :
    R (edgeLeft (graph I) (edgeLabel I (b, i))) (edgeRight (graph I) (edgeLabel I (b, i))) =
      R (Sum.inl b) (Sum.inr i) :=
  edgeOfAdj_value (graph I) R hR (by simp [graph, completeBipartiteGraph])

omit [Fintype I] [DecidableEq I] in
theorem poweredEdge_label (R : Matrix (Bool ⊕ I) (Bool ⊕ I) ℝ)
    (hR : SupportedCorrelation (graph I) R) (r : ℝ) (b : Bool) (i : I) :
    poweredEdge (graph I) R r (edgeLabel I (b, i)) = squaredRow I R b i ^ (r / 2) := by
  unfold poweredEdge
  rw [edgeLabel_value I R hR]
  unfold squaredRow
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring

/-- A graph law at every factor retained by the square. -/
theorem retention_of_square [Nontrivial I] (R : Matrix (Bool ⊕ I) (Bool ⊕ I) ℝ)
    (hR : SupportedCorrelation (graph I) R) (r t : ℝ) (hr : 2 ≤ r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : t ≤ kappa GraphC4.square r) :
    PoissonAdmissible (graph I) (fun e => t * poweredEdge (graph I) R r e) := by
  have hb := squaredRow_budgets I R hR
  have hcap : squaredRow I R true ∈ cappedSimplex (squaredRow I R false) :=
    ⟨fun i => ⟨hb.1 true i, by linarith [hb.2.2 i]⟩, hb.2.1 true⟩
  have hp : 1 ≤ r / 2 := by linarith
  have htwop : 2 * (r / 2) = r := by ring
  have hlaw := poisson_of_pairLaw I _ (WidthTwoLaw.exists_poisson_law
    (squaredRow I R false) (squaredRow I R true) (hb.1 false) (hb.2.1 false) hcap
    t (r / 2) ht0 ht1 hp (by simpa only [htwop] using ht))
  have heq : (fun e => t * poweredEdge (graph I) R r e) =
      fun e => WidthTwoLaw.rowVector (fun i => t * squaredRow I R false i ^ (r / 2))
        (fun i => t * squaredRow I R true i ^ (r / 2)) ((edgeEquiv I).symm e) := by
    funext e
    obtain ⟨⟨b, i⟩, rfl⟩ := (edgeEquiv I).surjective e
    rw [Equiv.symm_apply_apply]
    change t * poweredEdge (graph I) R r (edgeLabel I (b, i)) = _
    rw [poweredEdge_label I R hR r b i]
    cases b <;> rfl
  rw [heq]
  exact hlaw


def squareMap (i j : I) : Fin 4 → Bool ⊕ I :=
  ![Sum.inl false, Sum.inr i, Sum.inl true, Sum.inr j]

omit [Fintype I] [DecidableEq I] in
theorem squareMap_injective (i j : I) (hij : i ≠ j) : Function.Injective (squareMap I i j) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [squareMap, Ne.symm hij]

def squareEmbedding (i j : I) (hij : i ≠ j) : GraphC4.square ↪g graph I where
  toFun := squareMap I i j
  inj' := squareMap_injective I i j hij
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [squareMap, graph, completeBipartiteGraph, GraphC4.square]

/-- Proposition 4.8 for actual complete bipartite graphs with two hubs. -/
theorem kappa_eq_square [Nontrivial I] (r : ℝ) (hr : 2 ≤ r) :
    kappa (graph I) r = kappa GraphC4.square r := by
  apply le_antisymm
  · obtain ⟨i, j, hij⟩ := exists_pair_ne I
    exact GraphEmbeddingRetention.kappa_antitone (squareEmbedding I i j hij) r
  · apply (le_kappa_iff (graph I) r (kappa GraphC4.square r)
      (kappa_nonneg GraphC4.square r) (kappa_le_one GraphC4.square r)).mpr
    intro R hR
    exact retention_of_square I R hR r (kappa GraphC4.square r) hr
      (kappa_nonneg GraphC4.square r) (kappa_le_one GraphC4.square r) le_rfl

/-- The same exact curve on Mathlib's `K₂,m` vertex convention. -/
theorem kappa_completeBipartite_fin_two [Nontrivial I] (r : ℝ) (hr : 2 ≤ r) :
    kappa (completeBipartiteGraph (Fin 2) I) r = kappa (SimpleGraph.cycleGraph 4) r := by
  let iso := SimpleGraph.completeBipartiteGraphCongr finTwoEquiv (Equiv.refl I)
  have heq : kappa (completeBipartiteGraph (Fin 2) I) r = kappa (graph I) r :=
    le_antisymm (GraphEmbeddingRetention.kappa_antitone iso.symm.toEmbedding r)
      (GraphEmbeddingRetention.kappa_antitone iso.toEmbedding r)
  rw [heq, kappa_eq_square I r hr]
  simp only [GraphC4.square_eq_cycleGraph]

end

end UnifiedPSD.GraphK2m
