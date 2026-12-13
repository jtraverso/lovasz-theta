import ChordalSeparators
import GraphK4Rationality
import GraphGemRationality

/-! # Explicit induced obstructions used by the chordal classification -/

namespace UnifiedPSD.ChordalForbidden

variable {V : Type*} {G : SimpleGraph V}

def NoK4 (G : SimpleGraph V) : Prop :=
  ¬ Nonempty (GraphK4Rationality.complete ↪g G)

def NoGem (G : SimpleGraph V) : Prop :=
  ¬ Nonempty (GraphGemRationality.gem ↪g G)

theorem noK4_induce (h : NoK4 G) (S : Set V) : NoK4 (G.induce S) := by
  rintro ⟨e⟩
  exact h ⟨(SimpleGraph.Embedding.induce S).comp e⟩

theorem noGem_induce (h : NoGem G) (S : Set V) : NoGem (G.induce S) := by
  rintro ⟨e⟩
  exact h ⟨(SimpleGraph.Embedding.induce S).comp e⟩

/-- Four distinct pairwise adjacent vertices give an induced K4. -/
theorem hasK4_of_clique {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : G.Adj a b) (eac : G.Adj a c) (ead : G.Adj a d)
    (ebc : G.Adj b c) (ebd : G.Adj b d) (ecd : G.Adj c d) :
    Nonempty (GraphK4Rationality.complete ↪g G) := by
  let f : Fin 4 → V := ![a,b,c,d]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine ⟨{ toEmbedding := ⟨f, hf⟩, map_rel_iff' := ?_ }⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [f, GraphK4Rationality.complete, eab, eac, ead, ebc, ebd, ecd,
      eab.symm, eac.symm, ead.symm, ebc.symm, ebd.symm, ecd.symm]

/-- A simplicial vertex in a K4-free graph has at most two neighbors. -/
theorem neighbors_card_le_two [DecidableEq V] [DecidableRel G.Adj]
    (hK : NoK4 G) (S : Finset V) (v : V)
    (hsimp : ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) :
    (S.filter (G.Adj v)).card ≤ 2 := by
  classical
  by_contra h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (by omega :
    2 < (S.filter (G.Adj v)).card)
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hc' := Finset.mem_filter.mp hc
  exact hK (hasK4_of_clique ha'.2.ne hb'.2.ne hc'.2.ne hab hac hbc
    ha'.2 hb'.2 hc'.2
    (hsimp a ha'.1 b hb'.1 ha'.2 hb'.2 hab)
    (hsimp a ha'.1 c hc'.1 ha'.2 hc'.2 hac)
    (hsimp b hb'.1 c hc'.1 hb'.2 hc'.2 hbc))

/-- The apex and an induced four-vertex path give the actual gem graph. -/
theorem hasGem_of_pattern {o a b c d : V}
    (hoa : o ≠ a) (hob : o ≠ b) (hoc : o ≠ c) (hod : o ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eoa : G.Adj o a) (eob : G.Adj o b) (eoc : G.Adj o c) (eod : G.Adj o d)
    (eab : G.Adj a b) (ebc : G.Adj b c) (ecd : G.Adj c d)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nbd : ¬ G.Adj b d) :
    Nonempty (GraphGemRationality.gem ↪g G) := by
  let f : Fin 5 → V := ![o,a,b,c,d]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  refine ⟨{ toEmbedding := ⟨f, hf⟩, map_rel_iff' := ?_ }⟩
  intro i j
  have nca : ¬ G.Adj c a := fun h => nac h.symm
  have nda : ¬ G.Adj d a := fun h => nad h.symm
  have ndb : ¬ G.Adj d b := fun h => nbd h.symm
  fin_cases i <;> fin_cases j <;>
    simp [f, GraphGemRationality.gem, eoa, eob, eoc, eod,
      eab, ebc, ecd, eoa.symm, eob.symm, eoc.symm, eod.symm,
      eab.symm, ebc.symm, ecd.symm, nac, nad, nbd, nca, nda, ndb]

end UnifiedPSD.ChordalForbidden
