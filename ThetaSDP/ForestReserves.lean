module

public import ThetaSDP.ReservedDuality
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Convex.Combination

/-! Forest completion by Schur products of bridge-cut correlations.
The diagonal of the all-positive completion is retained for every request. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A bridge has a cut whose sign changes only on that edge. -/
theorem bridge_cut_sign (G : SimpleGraph V) (e : Sym2 V) (hb : G.IsBridge e) :
    ∃ s : V → ℝ, (∀ i, s i*s i=1) ∧
      ∀ i j, G.Adj i j → s i*s j=if s(i,j)=e then -1 else 1 := by
  classical
  obtain ⟨u,v⟩ := e
  let H := G.deleteEdges {s(u,v)}
  have huv : ¬H.Reachable u v := hb
  let f : V → ℝ := fun i => if H.Reachable u i then 1 else -1
  refine ⟨f,fun i => by by_cases hi : H.Reachable u i <;> simp [f,hi],?_⟩
  intro i j hij
  by_cases he : s(i,j)=s(u,v)
  · rw [if_pos he]
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [f,huv,SimpleGraph.Reachable.refl]
    · simp [f,huv,SimpleGraph.Reachable.refl]
  · rw [if_neg he]
    have ha : H.Adj i j := SimpleGraph.deleteEdges_adj.mpr ⟨hij,by simpa using he⟩
    have hreach : H.Reachable u i ↔ H.Reachable u j :=
      ⟨fun h => h.trans ha.reachable,fun h => h.trans ha.symm.reachable⟩
    by_cases hi : H.Reachable u i
    · simp [f,hi,hreach.mp hi]
    · have hj : ¬H.Reachable u j := fun h => hi (hreach.mpr h)
      simp [f,hi,hj]

/-- The bridge cut can realize any one correlation in [-1,1] while
leaving every other prescribed edge equal to one. -/
theorem bridge_correlation_patch (G : SimpleGraph V) (e : Sym2 V)
    (hb : G.IsBridge e) (t : ℝ) (ht : |t|≤1) :
    ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i,X i i=1) ∧
      ∀ i j, G.Adj i j → X i j=if s(i,j)=e then t else 1 := by
  classical
  obtain ⟨f,hf,he⟩ := bridge_cut_sign G e hb
  let X : Matrix V V ℝ := ((1+t)/2) • allOnes+((1-t)/2) • Matrix.vecMulVec f f
  have h1 : 0≤(1+t)/2 := by have h := (abs_le.mp ht).1; linarith
  have h2 : 0≤(1-t)/2 := by have h := (abs_le.mp ht).2; linarith
  have hp : (Matrix.vecMulVec f f).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star f
  refine ⟨X,(posSemidef_allOnes.smul h1).add (hp.smul h2),?_,?_⟩
  · intro i
    change (1+t)/2*1+(1-t)/2*(f i*f i)=1
    rw [hf]
    ring
  · intro i j hij
    change (1+t)/2*1+(1-t)/2*(f i*f j)=_
    rw [he i j hij]
    split <;> ring

/-- A finite entrywise product of PSD matrices is PSD. -/
theorem psd_entry_product {P : Type*} (s : Finset P) (X : P → Matrix V V ℝ)
    (h : ∀ p∈s,(X p).PosSemidef) :
    (Matrix.of fun i j => ∏ p∈s,X p i j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      change (allOnes : Matrix V V ℝ).PosSemidef
      exact posSemidef_allOnes
  | @insert p s hp ih =>
      have h1 := h p (Finset.mem_insert_self _ _)
      have h2 := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
      have h3 := h1.hadamard h2
      convert h3 using 1
      ext i j
      simp [Finset.prod_insert hp,Matrix.hadamard]

/-- Every unit edge request on an acyclic graph extends to a correlation
matrix. No choice of diagonal after the request is needed. -/
theorem forest_unit_correlation (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (T : Matrix V V ℝ) (hT : T.IsHermitian)
    (ht : ∀ i j,G.Adj i j → |T i j|≤1) :
    ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i,X i i=1) ∧
      ∀ i j,G.Adj i j → X i j=T i j := by
  classical
  let t : Sym2 V → ℝ := Sym2.lift ⟨fun i j => T i j,fun i j => by
    simpa using hT.apply j i⟩
  have hbound (e : Sym2 V) (he : e∈G.edgeFinset) : |t e|≤1 := by
    obtain ⟨i,j⟩ := e
    exact ht i j (by simpa using he)
  have hb (e : Sym2 V) (he : e∈G.edgeFinset) : G.IsBridge e :=
    (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hG) (by simpa using he)
  choose X hX hXd hXe using fun e : {e // e∈G.edgeFinset} =>
    bridge_correlation_patch G e.val (hb e.val e.property) (t e.val) (hbound e.val e.property)
  let Z : Matrix V V ℝ := Matrix.of fun i j => ∏ e : {e // e∈G.edgeFinset}, X e i j
  refine ⟨Z,psd_entry_product Finset.univ X (fun e _ => hX e),?_,?_⟩
  · intro i
    simp [Z,hXd]
  · intro i j hij
    let e : {e // e∈G.edgeFinset} := ⟨s(i,j),by simpa using hij⟩
    change (∏ p : {e // e∈G.edgeFinset},X p i j)=T i j
    rw [Finset.prod_eq_single e]
    · rw [hXe e i j hij]
      simp [e,t]
    · intro p _ hp
      rw [hXe p i j hij,if_neg]
      intro h
      exact hp (Subtype.ext h.symm)
    · simp

/-- A single positive-corner completion suffices for every weighted
box on a forest. The diagonal is fixed before any request. -/
theorem forest_weighted_reserve [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (W A : Matrix V V ℝ)
    (hW : W.IsHermitian) (hn : ∀ i j,G.Adj i j → 0≤W i j)
    (hp : A.PosSemidef) (hA : ∀ i j,G.Adj i j → A i j=W i j) :
    ∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j,G.Adj i j → |T i j|≤W i j) →
      ∃ X : Matrix V V ℝ,X.PosSemidef ∧ (∀ i,X i i=A i i) ∧
        ∀ i j,G.Adj i j → X i j=T i j := by
  classical
  intro T hT ht
  let R : Matrix V V ℝ := fun i j => T i j/W i j
  have hR : R.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    have h1 : T j i=T i j := by simpa using hT.apply i j
    have h2 : W j i=W i j := by simpa using hW.apply i j
    change T j i/W j i=T i j/W i j
    rw [h1,h2]
  have hr (i j : V) (he : G.Adj i j) : |R i j|≤1 := by
    change |T i j/W i j|≤1
    by_cases hz : W i j=0
    · simp [hz]
    · rw [abs_div,abs_of_nonneg (hn i j he)]
      exact (div_le_iff₀ (lt_of_le_of_ne (hn i j he) (Ne.symm hz))).mpr (by simpa using ht i j he)
  obtain ⟨C,hC,hCd,hCe⟩ := forest_unit_correlation G hG R hR hr
  refine ⟨A.hadamard C,hp.hadamard hC,?_,?_⟩
  · intro i
    change A i i*C i i=A i i
    rw [hCd,mul_one]
  · intro i j he
    change A i j*C i j=T i j
    rw [hA i j he,hCe i j he]
    change W i j*(T i j/W i j)=T i j
    by_cases hz : W i j=0
    · have h := ht i j he
      rw [hz] at h
      have h0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
      simp [hz,h0]
    · field_simp

/-- No price of reserving on forests, at every positive trace budget.
The direction from a common diagonal to adaptive completion is immediate. -/
theorem forest_reserved_iff_adaptive [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (B : ℝ) :
    (∃ d : V → ℝ, (∑ i,d i)=B ∧
      ∀ T : Matrix V V ℝ,T.IsHermitian →
        (∀ i j,G.Adj i j → |T i j|≤1) →
        ∃ X : Matrix V V ℝ,X.PosSemidef ∧ (∀ i,X i i=d i) ∧
          ∀ i j,G.Adj i j → X i j=T i j) ↔
    (∀ T : Matrix V V ℝ,T.IsHermitian →
      (∀ i j,G.Adj i j → |T i j|≤1) →
      ∃ X : Matrix V V ℝ,X.PosSemidef ∧ X.trace=B ∧
        ∀ i j,G.Adj i j → X i j=T i j) := by
  constructor
  · rintro ⟨d,hd,h⟩ T hT ht
    obtain ⟨X,hX,hXd,hXe⟩ := h T hT ht
    refine ⟨X,hX,?_,hXe⟩
    change (∑ i,X i i)=B
    simp_rw [hXd]
    exact hd
  · intro h
    have hJ : (allOnes : Matrix V V ℝ).IsHermitian := posSemidef_allOnes.isHermitian
    obtain ⟨A,hA,htr,hAe⟩ := h allOnes hJ (fun i j _ => by simp [allOnes])
    refine ⟨fun i => A i i,htr,?_⟩
    exact forest_weighted_reserve G hG allOnes A hJ (fun i j _ => by simp [allOnes])
      hA hAe

end ThetaSDP
