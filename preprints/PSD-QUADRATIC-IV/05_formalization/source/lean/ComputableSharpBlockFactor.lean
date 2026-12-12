import GraphCommonBlockModels
import GraphLocalRecognition

/-! # Computing the sharp rational block factor at exponent two

On the common block class, vertex count, triangle testing, and edge parity
distinguish bridges, nontrivial books, pentagons, and width-two blocks.
No graph isomorphism is used by the numerical program.
-/

namespace UnifiedPSD.ComputableSharpBlockFactor

open GraphCommonBlockModels GraphLocalRecognition GraphBlockGraphs
open BookGraphCoordinates

variable {V W : Type*} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

def factor (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  if Fintype.card V ≤ 2 then 1
  else if triangleFreeTest G Finset.univ then
    if G.edgeFinset.card % 2 = 1 then 1 else 7 / 8
  else 1 / 3

theorem triangleTest_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    triangleFreeTest G Finset.univ = true ↔ G.CliqueFree 3 := by
  rw [triangleFreeTest_eq_true]
  have h : blockGraph G Finset.univ = G := by
    ext u v
    simp [blockGraph]
  rw [h]

omit [DecidableEq V] [DecidableEq W] in
theorem triangleTest_iso (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    triangleFreeTest G Finset.univ = triangleFreeTest H Finset.univ := by
  have he : triangleFreeTest G Finset.univ = true ↔
      triangleFreeTest H Finset.univ = true := by
    simp only [triangleFreeTest,FiniteBoolTests.all_eq_true,Finset.mem_univ,
      forall_const,decide_eq_true_eq]
    constructor
    · intro h a b c habc
      exact h (f.symm a) (f.symm b) (f.symm c)
        ⟨f.symm.map_rel_iff.mpr habc.1,f.symm.map_rel_iff.mpr habc.2.1,f.symm.map_rel_iff.mpr habc.2.2⟩
    · intro h a b c habc
      exact h (f a) (f b) (f c)
        ⟨f.map_rel_iff.mpr habc.1,f.map_rel_iff.mpr habc.2.1,f.map_rel_iff.mpr habc.2.2⟩
  cases hG : triangleFreeTest G Finset.univ <;>
    cases hH : triangleFreeTest H Finset.univ <;> simp_all

omit [DecidableEq V] [DecidableEq W] in
theorem factor_iso (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    factor G = factor H := by
  have hc := Fintype.card_congr f.toEquiv
  simp only [factor,hc,triangleTest_iso G H f,f.card_edgeFinset_eq]

theorem factor_book (m : ℕ) :
    factor (@bookGraph (Fin m)) = if m = 0 then 1 else 1 / 3 := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [factor]
  · have hc : ¬ Fintype.card (BookVertex (Fin m)) ≤ 2 := by
      simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
      omega
    have ht : triangleFreeTest (@bookGraph (Fin m)) Finset.univ = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have h := (triangleTest_iff (@bookGraph (Fin m))).mp ht
      let leaf : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
      apply h {Sum.inl false,Sum.inl true,Sum.inr leaf}
      apply SimpleGraph.is3Clique_iff.mpr
      exact ⟨Sum.inl false,Sum.inl true,Sum.inr leaf,
        by simp [bookGraph],by simp [bookGraph],by simp [bookGraph],rfl⟩
    simp [factor,ht,hm]

theorem factor_pentagon : factor PentagonPSD.pentagon = 1 := by
  have ht := (triangleTest_iff PentagonPSD.pentagon).mpr pentagon_triangleFree
  have he : PentagonPSD.pentagon.edgeFinset.card = 5 := by
    rw [SimpleGraph.edgeFinset_card,← Fintype.card_congr GraphPentagon.edgeEquiv]
    exact Fintype.card_fin 5
  simp [factor,ht,he]

theorem factor_width (m : ℕ) (hm : 2 ≤ m) : factor (GraphK2m.graph (Fin m)) = 7 / 8 := by
  have hc : ¬ Fintype.card (Bool ⊕ Fin m) ≤ 2 := by
    simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    omega
  have ht := (triangleTest_iff (GraphK2m.graph (Fin m))).mpr
    (completeBipartite_triangleFree (Fin m))
  have he : (GraphK2m.graph (Fin m)).edgeFinset.card = 2 * m := by
    rw [SimpleGraph.edgeFinset_card]
    rw [← Fintype.card_congr (GraphK2m.edgeEquiv (Fin m))]
    simp
  simp [factor,ht,he,show m ≠ 0 by omega]

omit [DecidableEq V] in
theorem factor_model (G : SimpleGraph V) [DecidableRel G.Adj] (model : Model G) :
    (factor G : ℝ) = model.factor 2 := by
  classical
  cases model with
  | book m iso =>
    rw [← factor_iso _ G iso,factor_book]
    simp only [Model.factor]
    split_ifs <;> norm_num
  | pentagon iso =>
    rw [← factor_iso _ G iso,factor_pentagon]
    norm_num [Model.factor]
  | width m hm iso =>
    rw [← factor_iso _ G iso,factor_width m hm]
    simpa [Model.factor] using GraphC4.kappa_square_two.symm

def blockFactor (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : ℚ :=
  factor (G.induce (B : Set V))

omit [Fintype V] [DecidableEq V] in
theorem blockFactor_model (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (model : Model (G.induce (B : Set V))) :
    (blockFactor G B : ℝ) = model.factor 2 := factor_model _ model

end UnifiedPSD.ComputableSharpBlockFactor
