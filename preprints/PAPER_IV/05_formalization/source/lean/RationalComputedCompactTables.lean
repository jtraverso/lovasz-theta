import RationalGraphPairProgram
import RationalComputedBlockData
import RationalRankTwoRecipe

/-! # Numerical tables of the compact block law

The categorical and pair-sample masses are computed directly from the
rational matrix and a rational vector of block factors. Canonical blocks
are enumerated by `computedBlocks`; real matrices and local law witnesses
occur only in the correctness theorem.
-/

open scoped BigOperators

namespace UnifiedPSD.RationalComputedCompactTables

open GraphAllocation GraphBlockGraphs GraphCommonBlockTheorem GraphPairCapacity
  GraphPoissonAllocation RationalBlockAdapter RationalCompactSamples
  RationalRankTwoRecipe GeneralPairCapacity PoissonRankTwo
  RationalScheduledDecomposition RationalEffectiveCut RationalComputedBlockData
  ComputableBlockEnumeration

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def category (out : Output V) (v : V) : Option (BlockIndex G) → ℚ
  | none => 1 - ∑ B ∈ computedBlocks G Finset.univ, out.piece B v v
  | some B => out.piece B.val v v

def localWeight (ρ : Finset V → ℚ) (out : Output V) (B : BlockIndex G) :
    LocalSample G B → ℚ :=
  RationalGraphPairProgram.matrixWeight (blockGraph G B.val) (ρ B.val) (out.piece B.val)

def sharedWeight (ρ : Finset V → ℚ) (out : Output V) (B : BlockIndex G)
    (s : SharedSample G) : ℚ :=
  if h : s.1 = B then localWeight G ρ out B (h ▸ s.2) else 0

structure Tables where
  p : V → Option (BlockIndex G) → ℚ
  w : BlockIndex G → SharedSample G → ℚ

def tables (ρ : Finset V → ℚ) (out : Output V) : Tables G :=
  ⟨category G out, sharedWeight G ρ out⟩

def compute (ρ : Finset V → ℚ) (Q : Matrix V V ℚ) : Option (Tables G) :=
  (runGraph G Q).map (tables G ρ)

theorem category_eq {M : Matrix V V ℝ} (out : Output V)
    (data : RationalBlockData G M) (heq : ∀ B, data.piece B = out.piece B.val)
    (v : V) (c : Option (BlockIndex G)) :
    category G out v c = categoryMass data v c := by
  cases c with
  | none =>
    simp only [category, categoryMass, heq, computedBlocks_eq]
    rw [Finset.sum_coe_sort (FiniteBlockDecomposition.blocks G Finset.univ)
      (fun B => out.piece B v v)]
  | some B => simp only [category, categoryMass, heq]

omit [DecidableRel G.Adj] in
theorem localMarginals_eq {M : Matrix V V ℝ} (ρ : Finset V → ℚ) (out : Output V)
    (models : Models G) (hρ : ∀ B, ρ B.val = factorTwo (models B))
    (data : RationalBlockData G M) (heq : ∀ B, data.piece B = out.piece B.val)
    (hsym : ∀ B u v, out.piece B u v = out.piece B v u) (B : BlockIndex G) :
    RationalGraphPairProgram.marginals (blockGraph G B.val) (ρ B.val) (out.piece B.val) =
      localMarginals G models data B := by
  funext e
  simp only [RationalGraphPairProgram.marginals, localMarginals, heq, hρ,
    RationalGraphPairProgram.squaredEdge_eq _ _ (hsym B.val)]

theorem sharedWeight_eq (ρ : Finset V → ℚ) (out : Output V) (B : BlockIndex G)
    (z : (blockGraph G B.val).edgeSet → ℝ)
    (law : FinitePoissonLaw (pairState (EdgeCompatible (blockGraph G B.val))) z)
    (hw : ∀ t, law.weight t = (localWeight G ρ out B t : ℝ)) (s : SharedSample G) :
    (liftLocalLaw G B z law).weight s = (sharedWeight G ρ out B s : ℝ) := by
  classical
  dsimp only [liftLocalLaw, pushforwardLaw, EdgeLawTransport.mapLaw, pushforwardWeight]
  rcases s with ⟨C,s⟩
  by_cases h : C = B
  · subst C
    rw [Finset.sum_eq_single s]
    · simpa only [ite_true, sharedWeight, dite_true] using hw s
    · intro t _ hts
      have hne : (⟨B,t⟩ : SharedSample G) ≠ ⟨B,s⟩ := by
        intro he
        exact hts (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
      simp only [hne, ite_false]
    · simp
  · have hne : ∀ t : LocalSample G B, (⟨B,t⟩ : SharedSample G) ≠ ⟨C,s⟩ := by
      intro t he
      exact h (congrArg Sigma.fst he).symm
    simp only [hne, ite_false, Finset.sum_const_zero, sharedWeight, h, dite_false,
      Rat.cast_zero]

theorem localLaws_correct {M : Matrix V V ℝ} (ρ : Finset V → ℚ) (out : Output V)
    (models : Models G) (hρ : ∀ B, ρ B.val = factorTwo (models B))
    (data : RationalBlockData G M) (heq : ∀ B, data.piece B = out.piece B.val)
    (hsym : ∀ B u v, out.piece B u v = out.piece B v u) (B : BlockIndex G) :
    ∃ law : FinitePoissonLaw (sampleState G) (extendedMarginals G models data B),
      ∀ s, law.weight s = (sharedWeight G ρ out B s : ℝ) := by
  have hz := localMarginals_eq G ρ out models hρ data heq hsym B
  obtain ⟨law, hw⟩ := RationalGraphPairProgram.weight_realizes (blockGraph G B.val)
    (blocks_matchingNumber_le_two G models B.val B.property)
    (localMarginals G models data B) (localMarginals_nonneg G models data B)
    (localMarginals_admissible G models data B)
  refine ⟨liftLocalLaw G B _ law, ?_⟩
  intro s
  apply sharedWeight_eq
  intro t
  dsimp [localWeight, RationalGraphPairProgram.matrixWeight]
  rw [hz]
  exact hw t

/-- The computed tables agree with a block adapter and with actual local
probability laws, for every rational supported correlation input. -/
theorem compute_correct (ρ : Finset V → ℚ) (models : Models G)
    (hρ : ∀ B, ρ B.val = factorTwo (models B)) (Q : Matrix V V ℚ)
    (hQ : SupportedCorrelation G (realMatrix Q)) :
    ∃ out : Output V, ∃ tab : Tables G,
      runGraph G Q = some out ∧ compute G ρ Q = some tab ∧
      ∃ data : RationalBlockData G (realMatrix Q),
        (∀ B, data.piece B = out.piece B.val) ∧
        (∀ v c, tab.p v c = categoryMass data v c) ∧
        (∀ B, ∃ law : FinitePoissonLaw (sampleState G) (extendedMarginals G models data B),
          ∀ s, law.weight s = (tab.w B s : ℝ)) := by
  obtain ⟨out, hout, data, hdata⟩ := computed_block_data G Q hQ
  obtain ⟨out', hout', cert⟩ := runGraph_correct G Q hQ.1 hQ.2.2
  have he : out' = out := Option.some.inj (hout'.symm.trans hout)
  subst out'
  have hsym : ∀ B u v, out.piece B u v = out.piece B v u := by
    intro B u v
    have h := congrArg (fun T : Matrix V V ℝ => T v u) (cert.piece_psd B).isHermitian.eq
    simp only [Matrix.conjTranspose_apply, star_trivial] at h
    change (out.piece B u v : ℝ) = (out.piece B v u : ℝ) at h
    exact_mod_cast h
  refine ⟨out, tables G ρ out, hout, ?_, data, hdata, ?_, ?_⟩
  · simp only [compute, hout, Option.map_some]
  · exact category_eq G out data hdata
  · exact localLaws_correct G ρ out models hρ data hdata hsym

end UnifiedPSD.RationalComputedCompactTables
