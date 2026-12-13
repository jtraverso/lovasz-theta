import GraphCliqueRetention
import Poisson.GeneralMassOptimum
import Poisson.Odd

/-! Exact transport between published Poisson finite laws and graph matchings. -/

open scoped BigOperators

namespace UnifiedPSD.PoissonGraphBridge

open GraphPairCapacity GeneralPairCapacity EdgeLawTransport PoissonRankTwo
  PoissonMatching PoissonRoute

noncomputable section

section FiniteLaws

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

theorem transform_univ (w : Ω → ℝ) (M : Ω → Finset E) (a : E → ℝ) :
    transform w M Finset.univ a = ∑ ω, w ω * ∏ e ∈ M ω, (1 + a e) := by
  unfold transform
  apply Finset.sum_congr rfl
  intro ω _
  congr 1
  have hp : (∏ e ∈ Finset.univ, (1 + if e ∈ M ω then a e else 0)) =
      ∏ e ∈ M ω, (1 + if e ∈ M ω then a e else 0) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro e _ he
    simp [he]
  rw [hp]
  exact Finset.prod_congr rfl (fun e he => by simp [he])

theorem law_inclusion_single (M : Ω → Finset E) (z : E → ℝ)
    (law : FinitePoissonLaw M z) (e : E) : inclusionMass law.weight M {e} = z e := by
  simpa [inclusionMass] using law.marginal e

theorem law_total_mass (M : Ω → Finset E) (z : E → ℝ)
    (law : FinitePoissonLaw M z) :
    (∑ ω, law.weight ω * ((M ω).card : ℝ)) = ∑ e, z e := by
  have hc (ω : Ω) : ((M ω).card : ℝ) = ∑ e : E, if e ∈ M ω then (1 : ℝ) else 0 := by simp
  simp_rw [hc, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [law.marginal]

def finiteLawOfSource (w : Ω → ℝ) (M : Ω → Finset E) (z : E → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hn : ∑ ω, w ω = 1)
    (hm : ∀ e, inclusionMass w M {e} = z e)
    (hp : ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      transform w M Finset.univ a ≤ Real.exp (∑ e, z e * a e)) :
    FinitePoissonLaw M z where
  weight := w
  nonneg := hw
  normalized := hn
  marginal := fun e => by simpa [inclusionMass] using hm e
  poisson := fun a ha => by simpa only [transform_univ] using hp a ha

end FiniteLaws

section PairEdges

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev PairBlock (V : Type*) [DecidableEq V] := {s : Finset V // s.card = 2}

def edgeToBlock (e : (⊤ : SimpleGraph V).edgeSet) : PairBlock V :=
  ⟨e.val.toFinset, Sym2.card_toFinset_of_not_isDiag _
    ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.property)⟩

omit [Fintype V] in
theorem edgeToBlock_injective : Function.Injective (edgeToBlock (V := V)) := by
  intro e f h
  apply Subtype.ext
  apply Sym2.ext
  intro v
  have hh := congrArg Subtype.val h
  change e.val.toFinset = f.val.toFinset at hh
  rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hh]

omit [Fintype V] in
theorem edgeToBlock_surjective : Function.Surjective (edgeToBlock (V := V)) := by
  intro b
  obtain ⟨u, v, huv, hb⟩ := Finset.card_eq_two.mp b.property
  refine ⟨⟨s(u, v), huv⟩, ?_⟩
  apply Subtype.ext
  change s(u, v).toFinset = b.val
  rw [Sym2.toFinset_mk_eq, hb]

def edgeBlockEquiv : (⊤ : SimpleGraph V).edgeSet ≃ PairBlock V :=
  Equiv.ofBijective edgeToBlock ⟨edgeToBlock_injective, edgeToBlock_surjective⟩

omit [Fintype V] in
theorem edgeBlock_compatible (e f : (⊤ : SimpleGraph V).edgeSet) :
    EdgeCompatible ⊤ e f ↔ Disjoint (edgeBlockEquiv e).val (edgeBlockEquiv f).val := Iff.rfl

omit [Fintype V] in
theorem mapped_matching (s : MatchingState (⊤ : SimpleGraph V)) :
    pairCompatible (fun e f : PairBlock V => Disjoint e.val f.val)
      (s.val.map edgeBlockEquiv.toEmbedding) := by
  intro e he f hf hef
  obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
  obtain ⟨f', hf', rfl⟩ := Finset.mem_map.mp hf
  exact s.property he' hf' (fun h => hef (congrArg edgeBlockEquiv h))

def matchingFromBlocks (s : Finset (PairBlock V))
    (hs : pairCompatible (fun e f : PairBlock V => Disjoint e.val f.val) s) :
    MatchingState (⊤ : SimpleGraph V) :=
  ⟨s.map edgeBlockEquiv.symm.toEmbedding, by
    intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_map.mp hf
    have h := hs e' he' f' hf' (fun h => hef (congrArg edgeBlockEquiv.symm h))
    exact (edgeBlock_compatible _ _).mpr (by simpa using h)⟩

variable {Ω : Type*} [Fintype Ω]

/-- The canonical graph law constructed from an actual matching law on
unordered two-element subsets. No graph matching law is supplied as input. -/
theorem graphLaw_of_pairBlocks (M : Ω → Finset (PairBlock V)) (z : PairBlock V → ℝ)
    (hM : ∀ ω, pairCompatible (fun e f : PairBlock V => Disjoint e.val f.val) (M ω))
    (law : FinitePoissonLaw M z) :
    PoissonAdmissible (⊤ : SimpleGraph V) (fun e => z (edgeBlockEquiv e)) := by
  let states := fun ω => (M ω).map edgeBlockEquiv.symm.toEmbedding
  have ml := mapLaw edgeBlockEquiv.symm.toEmbedding M z law
  have he : extendByZero edgeBlockEquiv.symm.toEmbedding z = fun e => z (edgeBlockEquiv e) := by
    funext e
    have hh := extendByZero_apply edgeBlockEquiv.symm.toEmbedding z (edgeBlockEquiv e)
    simpa using hh
  rw [he] at ml
  exact ⟨pushforwardLaw states (fun s : MatchingState (⊤ : SimpleGraph V) => s.val)
    (fun ω => matchingFromBlocks (M ω) (hM ω)) (fun _ => rfl) _ ml⟩

/-- Conversely a graph law transports to the exact edge representation
used by the published Poisson optimum theorem. -/
def pairBlockLaw (z : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (law : FinitePoissonLaw (fun s : MatchingState (⊤ : SimpleGraph V) => s.val) z) :
    FinitePoissonLaw (fun s : MatchingState (⊤ : SimpleGraph V) => s.val.map edgeBlockEquiv.toEmbedding)
      (fun b => z (edgeBlockEquiv.symm b)) := by
  have ml := mapLaw edgeBlockEquiv.toEmbedding (fun s : MatchingState (⊤ : SimpleGraph V) => s.val) z law
  have he : extendByZero edgeBlockEquiv.toEmbedding z = fun b => z (edgeBlockEquiv.symm b) := by
    funext b
    have hh := extendByZero_apply edgeBlockEquiv.toEmbedding z (edgeBlockEquiv.symm b)
    simpa using hh
  rwa [he] at ml

end PairEdges

end

end UnifiedPSD.PoissonGraphBridge
