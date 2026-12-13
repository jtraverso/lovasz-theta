import GraphTriangleFreeOracle
import GraphBookRetention
import TriangleElliptope

/-! The actual two-edge path contradicts full retention for every 0<r<2,
although a bridge retains every powered entry. -/

open scoped BigOperators
namespace UnifiedPSD.GraphSubquadraticObstruction
open GraphAllocation GraphReciprocal GraphPoweredRetention GraphPairCapacity
  GraphTriangle TriangleElliptope GeneralPairCapacity PoissonRankTwo

noncomputable section

def path : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i; simp⟩

instance : DecidableRel path.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

def vectors : Fin 3 → PlaneUnit.Vec :=
  ![(Real.sqrt (1 / 2), Real.sqrt (1 / 2)), (1, 0), (0, 1)]

def witness : Matrix (Fin 3) (Fin 3) ℝ := Matrix.gram ℝ (fun i => planeVector (vectors i))

theorem witness_entry (i j : Fin 3) : witness i j = PlaneUnit.dot (vectors i) (vectors j) :=
  planeVector_inner _ _

theorem witness_supported : SupportedCorrelation path witness := by
  have hs : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨Matrix.posSemidef_gram ℝ _, ?_, ?_⟩
  · intro i
    rw [witness_entry]
    fin_cases i
    · change Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) +
        Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1
      nlinarith
    · norm_num [vectors, PlaneUnit.dot]
    · norm_num [vectors, PlaneUnit.dot]
  · intro i j hij hn
    rw [witness_entry]
    fin_cases i <;> fin_cases j <;> simp_all [path, vectors, PlaneUnit.dot]

def leftEdge : path.edgeSet := edgeOfAdj path (by decide : path.Adj 0 1)
def rightEdge : path.edgeSet := edgeOfAdj path (by decide : path.Adj 0 2)

theorem edge_distinct : leftEdge ≠ rightEdge := by
  intro h
  have he := congrArg Subtype.val h
  norm_num [leftEdge, rightEdge, edgeOfAdj, Sym2.eq_iff] at he

theorem edges_conflict : ¬ EdgeCompatible path leftEdge rightEdge := by
  intro h
  exact (Finset.disjoint_left.mp h) (by decide : (0 : Fin 3) ∈ leftEdge.val.toFinset)
    (by decide : (0 : Fin 3) ∈ rightEdge.val.toFinset)

theorem witness_edges (r : ℝ) :
    poweredEdge path witness r leftEdge = (1 / 2 : ℝ) ^ (r / 2) ∧
    poweredEdge path witness r rightEdge = (1 / 2 : ℝ) ^ (r / 2) := by
  have he : |Real.sqrt (1 / 2 : ℝ)| ^ r = (1 / 2 : ℝ) ^ (r / 2) := by
    rw [← PSDEdmonds.square_rpow_eq_abs_rpow, Real.sq_sqrt (by norm_num)]
  constructor
  · unfold poweredEdge leftEdge
    rw [edgeOfAdj_value path witness witness_supported, witness_entry]
    simpa [vectors, PlaneUnit.dot] using he
  · unfold poweredEdge rightEdge
    rw [edgeOfAdj_value path witness witness_supported, witness_entry]
    simpa [vectors, PlaneUnit.dot] using he

theorem conflict_pair_mass {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : G.edgeSet → ℝ)
    (law : FinitePoissonLaw (fun s : MatchingState G => s.val) z)
    (e f : G.edgeSet) (hef : e ≠ f) (hconflict : ¬ EdgeCompatible G e f) :
    z e + z f ≤ 1 := by
  have hpoint (s : MatchingState G) :
      (if e ∈ s.val then law.weight s else 0) +
      (if f ∈ s.val then law.weight s else 0) ≤ law.weight s := by
    by_cases he : e ∈ s.val
    · have hf : f ∉ s.val := fun hf => hconflict (s.property he hf hef)
      simp [he, hf]
    · by_cases hf : f ∈ s.val
      · simp [he, hf]
      · simpa [he, hf] using law.nonneg s
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpoint s)
  simpa only [Finset.sum_add_distrib, law.marginal, law.normalized] using hs

theorem no_full_retention (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) :
    ¬ PoissonAdmissible path (poweredEdge path witness r) := by
  rintro ⟨law⟩
  have hm := conflict_pair_mass path _ law leftEdge rightEdge edge_distinct edges_conflict
  rw [(witness_edges r).1, (witness_edges r).2] at hm
  have hg := PSDEdmonds.half_power_mass_gt_one r hr0 hr2
  linarith

theorem path_kappa_lt_one (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) : kappa path r < 1 := by
  apply lt_of_le_of_ne (kappa_le_one path r)
  intro he
  exact no_full_retention r hr0 hr2 ((kappa_eq_one_iff path r).mp he witness witness_supported)

/-- The comparison bridge is an actual two-vertex graph. -/
theorem bridge_kappa_one (r : ℝ) (hr0 : 0 ≤ r) :
    kappa (@BookGraphCoordinates.bookGraph PEmpty) r = 1 := by
  exact GraphBookRetention.kappa_of_at_most_one_edge _ (by
    rw [← Fintype.card_congr (BookEdges.edgeEquiv (ι := PEmpty))]
    simp [BookPoisson.BookEdge]) r hr0

end
end UnifiedPSD.GraphSubquadraticObstruction
