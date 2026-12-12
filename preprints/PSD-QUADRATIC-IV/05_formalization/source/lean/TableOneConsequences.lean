import GraphChordalRationality
import GraphFullThreshold
import GraphHouse

/-! The negative rationality and triangular upper-bound entries of Table 1.
The remaining entries are the named family theorems already audited. -/

namespace UnifiedPSD.TableOneConsequences

open GraphRationality GraphPoweredRetention

noncomputable section

/-- Every complete graph of order at least four contains the same induced
four-clique carrying the certified irrational objective. -/
theorem complete_not_universallyRational {n : ℕ} (hn : 4 ≤ n) :
    ¬ UniversallyRational (⊤ : SimpleGraph (Fin n)) := by
  intro h
  let f : GraphK4Rationality.complete ↪g (⊤ : SimpleGraph (Fin n)) := {
    toEmbedding := Fin.castLEEmb hn
    map_rel_iff' := by
      intro i j
      simp [GraphK4Rationality.complete]
  }
  exact GraphChordalRationality.universallyRational_noK4 h ⟨f⟩

theorem gem_retention_le_third (r : ℝ) :
    kappa GraphGemRationality.gem r ≤ 1 / 3 :=
  GraphFullThreshold.triangle_kappa_le_third GraphGemRationality.gem
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) r

theorem house_retention_le_third (r : ℝ) :
    kappa GraphHouse.house r ≤ 1 / 3 :=
  GraphFullThreshold.triangle_kappa_le_third GraphHouse.house
    (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide) r

end
end UnifiedPSD.TableOneConsequences
