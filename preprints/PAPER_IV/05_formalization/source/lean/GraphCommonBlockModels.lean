import GraphMatchingRank
import GraphTriangleFreeOracle
import GraphBookRetention
import GraphRationalOptimizer

/-! Actual finite graph models for the common arithmetic/probabilistic
class of Corollary 5.3, with their sharp constants and rational optimizers. -/

namespace UnifiedPSD.GraphCommonBlockModels
open GraphMatchingRank GraphPairCapacity GraphPoweredRetention GraphRationalOptimizer
  BookGraphCoordinates GraphEmbeddingRetention

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

inductive Model : Type _
  | book (m : ℕ) (iso : (@bookGraph (Fin m)) ≃g G)
  | pentagon (iso : PentagonPSD.pentagon ≃g G)
  | width (m : ℕ) (hm : 2 ≤ m) (iso : GraphK2m.graph (Fin m) ≃g G)

variable {G}

def Model.factor (model : Model G) (r : ℝ) : ℝ :=
  match model with
  | .book m _ => if m = 0 then 1 else 1 / 3
  | .pentagon _ => 1
  | .width _ _ _ => kappa GraphC4.square r

theorem kappa_iso {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (f : G ≃g H) (r : ℝ) :
    kappa G r = kappa H r :=
  le_antisymm (kappa_antitone f.symm.toEmbedding r) (kappa_antitone f.toEmbedding r)

theorem Model.matchingNumber_le_two (model : Model G) : matchingNumber G ≤ 2 := by
  cases model with
  | book m iso =>
    rw [← matchingNumber_iso iso]
    exact book_matchingNumber_le_two
  | pentagon iso =>
    rw [← matchingNumber_iso iso]
    exact pentagon_matchingNumber_le_two
  | width m _ iso =>
    rw [← matchingNumber_iso iso]
    exact completeBipartite_matchingNumber_le_two (Fin m)

theorem Model.kappa_eq_factor (model : Model G) (r : ℝ) (hr : 2 ≤ r) :
    kappa G r = model.factor r := by
  cases model with
  | book m iso =>
    rw [← kappa_iso iso]
    by_cases hm : m = 0
    · subst m
      simpa [Model.factor] using GraphBookRetention.kappa_book_no_leaves (ι := Fin 0) r (by linarith)
    · let : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      simpa [Model.factor, hm] using GraphBookRetention.kappa_book (ι := Fin m) r hr
  | pentagon iso =>
    rw [← kappa_iso iso]
    exact GraphPentagon.kappa_pentagon r hr
  | width m hm iso =>
    let : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    rw [← kappa_iso iso]
    exact GraphK2m.kappa_eq_square (Fin m) r hr

theorem pentagon_triangleFree : PentagonPSD.pentagon.CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [PentagonPSD.pentagon]

theorem completeBipartite_triangleFree (I : Type*) :
    (GraphK2m.graph I).CliqueFree 3 := by
  classical
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  cases a <;> cases b <;> cases c <;> simp_all [GraphK2m.graph, completeBipartiteGraph]

theorem Model.rationalOptimizers (model : Model G) : RationalOptimizers G := by
  cases model with
  | book m iso =>
    exact rationalOptimizers_iso iso.symm rationalOptimizers_book
  | pentagon iso =>
    exact rationalOptimizers_iso iso.symm
      (GraphTriangleFreeOracle.rationalOptimizers _ pentagon_triangleFree)
  | width m _ iso =>
    exact rationalOptimizers_iso iso.symm
      (GraphTriangleFreeOracle.rationalOptimizers _ (completeBipartite_triangleFree (Fin m)))

end
end UnifiedPSD.GraphCommonBlockModels
