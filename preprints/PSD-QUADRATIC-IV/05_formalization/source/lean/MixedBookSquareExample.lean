import MixedBookSquareStructure
import GraphCommonBlockModels
import GraphBlockLocality
import GraphBlockInduced
import C4StrictCurve

/-! # The universal mixed example and its exact retention rectangle

For every nonempty book, gluing a square at any book vertex preserves
universal rationality. Its two block factors at exponent two are exactly
one third and seven eighths, while the sharp uniform factor is one third.
-/

namespace UnifiedPSD.MixedBookSquare
open FiniteBlockDecomposition BookGraphCoordinates
open GraphAllocation GraphPairCapacity GraphPoweredRetention GraphRationality
open GraphRationalOptimizer GraphBlockGraphs GraphBlockInduced GraphBlockLocality

noncomputable section

def bookEquiv (m : ℕ) : BookVertex (Fin m) ≃ {v : Vertex m // v ∈ bookSet m} :=
  Equiv.ofBijective (fun v => ⟨Sum.inl v,inl_mem_bookSet m v⟩) ⟨by
    intro u v h
    exact Sum.inl_injective (congrArg Subtype.val h),by
    rintro ⟨v,hv⟩
    cases v with
    | inl u => exact ⟨u,rfl⟩
    | inr j => exact (inr_not_mem_bookSet m j hv).elim⟩

def bookIso (m : ℕ) (shared : BookVertex (Fin m)) :
    (@bookGraph (Fin m)) ≃g (graph m shared).induce (bookSet m : Set (Vertex m)) where
  toEquiv := bookEquiv m
  map_rel_iff' := by intro u v; rfl

def squareEquiv (m : ℕ) (shared : BookVertex (Fin m)) :
    Fin 4 ≃ {v : Vertex m // v ∈ squareSet m shared} :=
  Equiv.ofBijective (fun i => ⟨cycleVertex m shared i,by
    rw [← cycleVertex_image]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩) ⟨by
    intro i j h
    exact cycleVertex_injective m shared (congrArg Subtype.val h),by
    rintro ⟨v,hv⟩
    rw [← cycleVertex_image] at hv
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
    exact ⟨i,Subtype.ext hi⟩⟩

def squareIso (m : ℕ) (shared : BookVertex (Fin m)) :
    GraphC4.square ≃g (graph m shared).induce (squareSet m shared : Set (Vertex m)) where
  toEquiv := squareEquiv m shared
  map_rel_iff' := by
    intro i j
    exact (cycleEmbedding m shared).map_rel_iff

theorem square_triangleFree : GraphC4.square.CliqueFree 3 :=
  C4StrictCurve.square_triangleFree

theorem rationalOptimizers (m : ℕ) (shared : BookVertex (Fin m)) :
    RationalOptimizers (graph m shared) := by
  classical
  apply rationalOptimizers_of_induced_blocks
  intro B hB
  rw [blocks_eq] at hB
  rcases Finset.mem_insert.mp hB with rfl | hB
  · exact rationalOptimizers_iso (bookIso m shared).symm rationalOptimizers_book
  · have he := Finset.mem_singleton.mp hB
    subst B
    exact rationalOptimizers_iso (squareIso m shared).symm
      (GraphTriangleFreeOracle.rationalOptimizers GraphC4.square square_triangleFree)

theorem universallyRational (m : ℕ) (shared : BookVertex (Fin m)) :
    UniversallyRational (graph m shared) := (rationalOptimizers m shared).universallyRational

theorem book_factor (m : ℕ) (hm : 1 ≤ m) (shared : BookVertex (Fin m))
    (r : ℝ) (hr : 2 ≤ r) :
    kappa (blockGraph (graph m shared) (bookSet m)) r = 1/3 := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  rw [kappa_blockGraph_eq_induce,← GraphCommonBlockModels.kappa_iso (bookIso m shared)]
  exact GraphBookRetention.kappa_book r hr

theorem square_factor (m : ℕ) (shared : BookVertex (Fin m)) (r : ℝ) :
    kappa (blockGraph (graph m shared) (squareSet m shared)) r = kappa GraphC4.square r := by
  classical
  rw [kappa_blockGraph_eq_induce]
  exact (GraphCommonBlockModels.kappa_iso (squareIso m shared) r).symm

theorem block_factors_two (m : ℕ) (hm : 1 ≤ m) (shared : BookVertex (Fin m)) :
    kappa (blockGraph (graph m shared) (bookSet m)) 2 = 1/3 ∧
      kappa (blockGraph (graph m shared) (squareSet m shared)) 2 = 7/8 := by
  exact ⟨book_factor m hm shared 2 le_rfl,(square_factor m shared 2).trans GraphC4.kappa_square_two⟩

theorem bookSet_ne_squareSet (m : ℕ) (shared : BookVertex (Fin m)) :
    bookSet m ≠ squareSet m shared := by
  intro h
  have hv := inr_mem_squareSet m shared 0
  rw [← h] at hv
  exact inr_not_mem_bookSet m 0 hv

def blockParameter (m : ℕ) (left right : ℝ) (B : Finset (Vertex m)) : ℝ :=
  if B=bookSet m then left else right

@[simp] theorem blockParameter_book (m : ℕ) (left right : ℝ) :
    blockParameter m left right (bookSet m) = left := by simp [blockParameter]
@[simp] theorem blockParameter_square (m : ℕ) (shared : BookVertex (Fin m)) (left right : ℝ) :
    blockParameter m left right (squareSet m shared) = right := by
  simp [blockParameter,Ne.symm (bookSet_ne_squareSet m shared)]

theorem forall_blocks (m : ℕ) (shared : BookVertex (Fin m)) (P : Finset (Vertex m) → Prop) :
    (∀ B ∈ blocks (graph m shared) Finset.univ,P B) ↔
      P (bookSet m) ∧ P (squareSet m shared) := by
  rw [blocks_eq]
  simp

theorem product_region (m : ℕ) (hm : 1 ≤ m) (shared : BookVertex (Fin m))
    (rBook rSquare tBook tSquare : ℝ) (hrBook : 2 ≤ rBook) (hrSquare : 2 ≤ rSquare)
    (htBook0 : 0 ≤ tBook) (htSquare0 : 0 ≤ tSquare)
    (htBook1 : tBook ≤ 1) (htSquare1 : tSquare ≤ 1) :
    (∀ R : Matrix (Vertex m) (Vertex m) ℝ,SupportedCorrelation (graph m shared) R →
      PoissonAdmissible (graph m shared) (blockMarginal (graph m shared)
        (blockParameter m rBook rSquare) (blockParameter m tBook tSquare) R)) ↔
      tBook ≤ 1/3 ∧ tSquare ≤ kappa GraphC4.square rSquare := by
  have hr : ∀ B ∈ blocks (graph m shared) Finset.univ,
      2 ≤ blockParameter m rBook rSquare B := by
    rw [forall_blocks]
    simpa only [blockParameter_book,blockParameter_square] using And.intro hrBook hrSquare
  have ht0 : ∀ B ∈ blocks (graph m shared) Finset.univ,
      0 ≤ blockParameter m tBook tSquare B := by
    rw [forall_blocks]
    simpa only [blockParameter_book,blockParameter_square] using And.intro htBook0 htSquare0
  have ht1 : ∀ B ∈ blocks (graph m shared) Finset.univ,
      blockParameter m tBook tSquare B ≤ 1 := by
    rw [forall_blocks]
    simpa only [blockParameter_book,blockParameter_square] using And.intro htBook1 htSquare1
  rw [heterogeneous_retention_iff (graph m shared) _ _ hr ht0 ht1,forall_blocks]
  simp only [blockParameter_book,blockParameter_square,book_factor m hm shared rBook hrBook,
    square_factor]

/-- The literal rectangle printed for the squared-coordinate exponent. -/
theorem product_region_two (m : ℕ) (hm : 1 ≤ m) (shared : BookVertex (Fin m))
    (tBook tSquare : ℝ) (htBook0 : 0 ≤ tBook) (htSquare0 : 0 ≤ tSquare)
    (htBook1 : tBook ≤ 1) (htSquare1 : tSquare ≤ 1) :
    (∀ R : Matrix (Vertex m) (Vertex m) ℝ,SupportedCorrelation (graph m shared) R →
      PoissonAdmissible (graph m shared) (blockMarginal (graph m shared)
        (fun _ => 2) (blockParameter m tBook tSquare) R)) ↔
      tBook ≤ 1/3 ∧ tSquare ≤ 7/8 := by
  have hr : blockParameter m 2 2 = fun _ => (2 : ℝ) := by
    funext B
    simp [blockParameter]
  simpa only [hr,GraphC4.kappa_square_two] using
    product_region m hm shared 2 2 tBook tSquare le_rfl le_rfl htBook0 htSquare0 htBook1 htSquare1

def retentionRegionTwo (m : ℕ) (shared : BookVertex (Fin m)) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 ∧
    ∀ R : Matrix (Vertex m) (Vertex m) ℝ,SupportedCorrelation (graph m shared) R →
      PoissonAdmissible (graph m shared) (blockMarginal (graph m shared)
        (fun _ => 2) (blockParameter m p.1 p.2) R)}

theorem retentionRegionTwo_eq (m : ℕ) (hm : 1 ≤ m) (shared : BookVertex (Fin m)) :
    retentionRegionTwo m shared = Set.Icc 0 (1/3) ×ˢ Set.Icc 0 (7/8) := by
  ext p
  constructor
  · rintro ⟨hB0,hC0,hB1,hC1,hall⟩
    have h := (product_region_two m hm shared p.1 p.2 hB0 hC0 hB1 hC1).mp hall
    exact ⟨⟨hB0,h.1⟩,⟨hC0,h.2⟩⟩
  · rintro ⟨⟨hB0,hBmax⟩,⟨hC0,hCmax⟩⟩
    have hB1 : p.1 ≤ 1 := hBmax.trans (by norm_num)
    have hC1 : p.2 ≤ 1 := hCmax.trans (by norm_num)
    exact ⟨hB0,hC0,hB1,hC1,
      (product_region_two m hm shared p.1 p.2 hB0 hC0 hB1 hC1).mpr ⟨hBmax,hCmax⟩⟩

theorem uniform_factor (m : ℕ) (hm : 1 ≤ m) (shared : BookVertex (Fin m))
    (r : ℝ) (hr : 2 ≤ r) : kappa (graph m shared) r = 1/3 := by
  apply le_antisymm
  · have h := (le_kappa_iff_blocks (graph m shared) r (kappa (graph m shared) r)
      hr (kappa_nonneg _ _) (kappa_le_one _ _)).mp le_rfl
    have hh := ((forall_blocks m shared _).mp h).1
    rwa [book_factor m hm shared r hr] at hh
  · apply (le_kappa_iff_blocks (graph m shared) r (1/3) hr (by norm_num) (by norm_num)).mpr
    rw [forall_blocks]
    constructor
    · simpa only [book_factor m hm shared r hr] using (le_refl (1/3 : ℝ))
    · rw [square_factor]
      have h := kappa_mono GraphC4.square (show (0 : ℝ) ≤ 2 by norm_num) hr
      rw [GraphC4.kappa_square_two] at h
      linarith

end
end UnifiedPSD.MixedBookSquare
