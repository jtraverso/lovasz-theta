import GraphReciprocal

open scoped BigOperators

namespace UnifiedPSD.GraphTriangle

open GraphAllocation GraphPairCapacity GraphReciprocal PoissonRankTwo

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def cliqueMatrix (T : Finset V) : Matrix V V ℝ :=
  Matrix.vecMulVec (fun v => if v ∈ T then 1 else 0)
    (fun v => if v ∈ T then 1 else 0) +
    Matrix.diagonal (fun v => if v ∈ T then 0 else 1)

theorem cliqueMatrix_supported (G : SimpleGraph V) (T : Finset V)
    (hT : (T : Set V).Pairwise G.Adj) : SupportedCorrelation G (cliqueMatrix T) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.PosSemidef.add
    · simpa using Matrix.posSemidef_vecMulVec_self_star
        (fun v : V => if v ∈ T then (1 : ℝ) else 0)
    · apply Matrix.PosSemidef.diagonal
      intro v
      change 0 ≤ if v ∈ T then (0 : ℝ) else 1
      split <;> norm_num
  · intro v
    by_cases hv : v ∈ T <;> simp [cliqueMatrix, Matrix.vecMulVec, hv]
  · intro u v huv hnon
    by_cases hu : u ∈ T
    · have hv : v ∉ T := fun hv => hnon (hT hu hv huv)
      simp [cliqueMatrix, Matrix.vecMulVec, hv, huv]
    · simp [cliqueMatrix, Matrix.vecMulVec, hu, huv]

omit [Fintype V] in
theorem cliqueMatrix_entry (T : Finset V) {u v : V} (hu : u ∈ T) (hv : v ∈ T) :
    cliqueMatrix T u v = 1 := by
  by_cases huv : u = v
  · subst v
    simp [cliqueMatrix, Matrix.vecMulVec, hu]
  · simp [cliqueMatrix, Matrix.vecMulVec, hu, hv, huv]

def edgeOfAdj (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), G.mem_edgeSet.mpr h⟩

omit [Fintype V] [DecidableEq V] in
theorem edgeOfAdj_value (G : SimpleGraph V) (R : Matrix V V ℝ)
    (hR : SupportedCorrelation G R) {u v : V} (h : G.Adj u v) :
    R (edgeLeft G (edgeOfAdj G h)) (edgeRight G (edgeOfAdj G h)) = R u v := by
  have he := edge_rep G (edgeOfAdj G h)
  change s(edgeLeft G (edgeOfAdj G h), edgeRight G (edgeOfAdj G h)) = s(u, v) at he
  rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]
  · rw [hl, hr, supported_symmetric G R hR]

theorem law_conflict_triple_mass (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ)
    (law : FinitePoissonLaw (fun s : MatchingState G => s.val) z)
    (e f g : G.edgeSet) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hEF : ¬ EdgeCompatible G e f) (hEG : ¬ EdgeCompatible G e g)
    (hFG : ¬ EdgeCompatible G f g) : z e + z f + z g ≤ 1 := by
  have hpoint (s : MatchingState G) :
      (if e ∈ s.val then law.weight s else 0) +
      (if f ∈ s.val then law.weight s else 0) +
      (if g ∈ s.val then law.weight s else 0) ≤ law.weight s := by
    by_cases he : e ∈ s.val
    · have hf : f ∉ s.val := fun hf => hEF (s.property he hf hef)
      have hg : g ∉ s.val := fun hg => hEG (s.property he hg heg)
      simp [he, hf, hg]
    · by_cases hf : f ∈ s.val
      · have hg : g ∉ s.val := fun hg => hFG (s.property hf hg hfg)
        simp [he, hf, hg]
      · by_cases hg : g ∈ s.val
        · simp [he, hf, hg]
        · simpa [he, hf, hg] using law.nonneg s
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpoint s)
  simpa only [Finset.sum_add_distrib, law.marginal, law.normalized] using hs

theorem triangle_matrix_exists (G : SimpleGraph V) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ R : Matrix V V ℝ, SupportedCorrelation G R ∧
      R a b = 1 ∧ R b c = 1 ∧ R c a = 1 := by
  let T : Finset V := {a, b, c}
  have hT : (T : Set V).Pairwise G.Adj := by
    intro u hu v hv huv
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      aesop (add safe SimpleGraph.Adj.symm)
  refine ⟨cliqueMatrix T, cliqueMatrix_supported G T hT, ?_, ?_, ?_⟩ <;>
    apply cliqueMatrix_entry <;> simp [T]

/-- A real triangle in the graph obstructs every uniform factor above 1/3,
for every real exponent. Its supported matrix is constructed explicitly. -/
theorem triangle_retention_obstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (r t : ℝ)
    (hadm : ∀ R : Matrix V V ℝ, SupportedCorrelation G R →
      PoissonAdmissible G (fun e => t * |R (edgeLeft G e) (edgeRight G e)| ^ r)) :
    t ≤ 1 / 3 := by
  obtain ⟨R, hR, hRab, hRbc, hRca⟩ := triangle_matrix_exists G hab hbc hca
  obtain ⟨law⟩ := hadm R hR
  let e := edgeOfAdj G hab
  let f := edgeOfAdj G hbc
  let g := edgeOfAdj G hca
  have hef : e ≠ f := by
    intro h
    have he := congrArg Subtype.val h
    change s(a,b) = s(b,c) at he
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact hab.ne h
    · exact hca.ne h.symm
  have heg : e ≠ g := by
    intro h
    have he := congrArg Subtype.val h
    change s(a,b) = s(c,a) at he
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨_, h⟩
    · exact hca.ne h.symm
    · exact hbc.ne h
  have hfg : f ≠ g := by
    intro h
    have he := congrArg Subtype.val h
    change s(b,c) = s(c,a) at he
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact hbc.ne h
    · exact hab.ne h.symm
  have hEF : ¬ EdgeCompatible G e f := by
    intro h
    exact (Finset.disjoint_left.mp h) (a := b)
      (by simp [e, edgeOfAdj, Sym2.toFinset_mk_eq])
      (by simp [f, edgeOfAdj, Sym2.toFinset_mk_eq])
  have hEG : ¬ EdgeCompatible G e g := by
    intro h
    exact (Finset.disjoint_left.mp h) (a := a)
      (by simp [e, edgeOfAdj, Sym2.toFinset_mk_eq])
      (by simp [g, edgeOfAdj, Sym2.toFinset_mk_eq])
  have hFG : ¬ EdgeCompatible G f g := by
    intro h
    exact (Finset.disjoint_left.mp h) (a := c)
      (by simp [f, edgeOfAdj, Sym2.toFinset_mk_eq])
      (by simp [g, edgeOfAdj, Sym2.toFinset_mk_eq])
  have hcap := law_conflict_triple_mass G _ law e f g hef heg hfg hEF hEG hFG
  have hvals : |R (edgeLeft G e) (edgeRight G e)| ^ r = 1 ∧
      |R (edgeLeft G f) (edgeRight G f)| ^ r = 1 ∧
      |R (edgeLeft G g) (edgeRight G g)| ^ r = 1 := by
    simp only [e, f, g, edgeOfAdj_value G R hR, hRab, hRbc, hRca, abs_one, Real.one_rpow,
      and_self]
  change t * _ + t * _ + t * _ ≤ 1 at hcap
  rw [hvals.1, hvals.2.1, hvals.2.2] at hcap
  linarith

end

end UnifiedPSD.GraphTriangle
