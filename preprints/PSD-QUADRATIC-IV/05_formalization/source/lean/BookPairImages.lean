import TrianglePlanarHull
import BookRationalOracle
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Prod

/-! The actual affine order-three elliptope images used in the book lift. -/

open scoped BigOperators
namespace UnifiedPSD.BookPairImages
open BookGraphCoordinates BookGraphReduction BookRationalOracle BookPoisson
  FiniteCoordinatePairs TrianglePlanarHull PlaneUnit GraphAllocation GraphRationality

noncomputable section

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

abbrev Coordinate := BookVertex ι

def coordinateIndex : Coordinate (ι := ι) ≃ Fin (Fintype.card (BookVertex ι)) :=
  Fintype.equivFin (BookVertex ι)

abbrev Pair := {p : Coordinate (ι := ι) × Coordinate (ι := ι) //
  coordinateIndex p.1 < coordinateIndex p.2}

omit [LinearOrder ι] in
theorem pair_ne (P : Pair (ι := ι)) : P.val.1 ≠ P.val.2 :=
  fun h => P.property.ne (congrArg coordinateIndex h)

abbrev EdgeVector := BookEdge ι → ℝ

def rawImage : Set (EdgeVector (ι := ι)) := rawSquares '' correlationSet (@bookGraph ι)
def convexImage : Set (EdgeVector (ι := ι)) := convexHull ℝ rawImage

def pairImage (i j : Coordinate (ι := ι)) (p : Triple) : EdgeVector (ι := ι)
  | none => (1 + p 2) / 2
  | some (.inl k) => if Sum.inr k = i then (1 + p 0) / 2 else
      if Sum.inr k = j then (1 - p 0) / 2 else 0
  | some (.inr k) => if Sum.inr k = i then (1 + p 1) / 2 else
      if Sum.inr k = j then (1 - p 1) / 2 else 0

def component (P : Pair (ι := ι)) : Set (EdgeVector (ι := ι)) :=
  pairImage P.val.1 P.val.2 '' elliptope

omit [Fintype ι] in
theorem pairImage_affine (i j : Coordinate (ι := ι)) (p q : Triple)
    (a b : ℝ) (hab : a + b = 1) :
    pairImage i j (a • p + b • q) = a • pairImage i j p + b • pairImage i j q := by
  ext e
  cases e with
  | none =>
    change (1 + (a * p 2 + b * q 2)) / 2 = a * ((1 + p 2) / 2) + b * ((1 + q 2) / 2)
    linarith
  | some e =>
    cases e with
    | inl k =>
      simp only [pairImage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    | inr k =>
      simp only [pairImage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> nlinarith

omit [Fintype ι] in
theorem continuous_pairImage (i j : Coordinate (ι := ι)) : Continuous (pairImage i j) := by
  apply continuous_pi
  intro e
  cases e with
  | none => change Continuous (fun p : Triple => (1 + p 2) / 2); fun_prop
  | some e => cases e with
    | inl k =>
      change Continuous (fun p : Triple => if Sum.inr k = i then (1 + p 0) / 2 else
        if Sum.inr k = j then (1 - p 0) / 2 else 0)
      split_ifs <;> fun_prop
    | inr k =>
      change Continuous (fun p : Triple => if Sum.inr k = i then (1 + p 1) / 2 else
        if Sum.inr k = j then (1 - p 1) / 2 else 0)
      split_ifs <;> fun_prop

theorem correlationMatrix_affine (p q : Triple) (a b : ℝ) (hab : a + b = 1) :
    correlationMatrix (a • p + b • q) = a • correlationMatrix p + b • correlationMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [correlationMatrix, hab]

theorem elliptope_convex : Convex ℝ elliptope := by
  intro p hp q hq a b ha hb hab
  change (correlationMatrix (a • p + b • q)).PosSemidef
  rw [correlationMatrix_affine p q a b hab]
  exact (hp.smul ha).add (hq.smul hb)

theorem elliptope_compact : IsCompact elliptope := by
  have hcont : Continuous correlationMatrix := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp only [correlationMatrix] <;> fun_prop
  have hclosed : IsClosed elliptope := Matrix.posSemidef_is_closed.preimage hcont
  apply (isCompact_pi_infinite (fun _ : Fin 3 => isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset hclosed
  intro p hp k
  have hR : SupportedCorrelation (⊤ : SimpleGraph (Fin 3)) (correlationMatrix p) := by
    refine ⟨hp, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [correlationMatrix]
    · intro i j hij hn
      exact (hn hij).elim
  have h01 := GraphReciprocal.supported_entry_abs_le_one _ _ hR 0 1
  have h02 := GraphReciprocal.supported_entry_abs_le_one _ _ hR 0 2
  have h12 := GraphReciprocal.supported_entry_abs_le_one _ _ hR 1 2
  fin_cases k
  · exact abs_le.mp (by simpa [correlationMatrix] using h01)
  · exact abs_le.mp (by simpa [correlationMatrix] using h02)
  · exact abs_le.mp (by simpa [correlationMatrix] using h12)

theorem component_compact (P : Pair (ι := ι)) : IsCompact (component P) :=
  elliptope_compact.image (continuous_pairImage _ _)

theorem component_convex (P : Pair (ι := ι)) : Convex ℝ (component P) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  exact ⟨a • p + b • q, elliptope_convex hp hq ha hb hab,
    pairImage_affine _ _ p q a b hab⟩

theorem component_nonempty (P : Pair (ι := ι)) : (component P).Nonempty := by
  let p := triple (1, 0) (1, 0) (1, 0)
  have hp : p ∈ elliptope := planar_subset ⟨(1, 0), (1, 0), (1, 0),
    by norm_num [PlaneUnit.Unit], by norm_num [PlaneUnit.Unit], by norm_num [PlaneUnit.Unit], rfl⟩
  exact ⟨pairImage P.val.1 P.val.2 p, p, hp, rfl⟩

theorem planar_pairImage_raw (i j : Coordinate (ι := ι)) (hij : i ≠ j)
    (p : Triple) (hp : p ∈ planar) : pairImage i j p ∈ rawImage := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hp
  obtain ⟨u, v, hu, hv, hu1, hu2, hv1, hv2, huv⟩ := halfangle_reconstruction x y z hx hy hz
  let U := liftPair i j u
  let V := liftPair i j v
  have hU : DiagonalCouplingSupport.normSq U = 1 := (liftPair_norm i j hij u).trans hu
  have hV : DiagonalCouplingSupport.normSq V = 1 := (liftPair_norm i j hij v).trans hv
  refine ⟨coordinateMatrix U V, coordinateMatrix_supported U V hU hV, ?_⟩
  ext e
  cases e with
  | none =>
    change (coordinateMatrix U V firstHub secondHub) ^ 2 = (1 + dot y z) / 2
    rw [coordinateMatrix_hubs]
    have hcoupling := liftPair_coupling i j hij u v
    dsimp [DiagonalCouplingSupport.coupling] at hcoupling
    simp only [one_mul] at hcoupling
    change (∑ k, liftPair i j u k * liftPair i j v k) ^ 2 = _
    rw [hcoupling]
    exact huv
  | some e => cases e with
    | inl k =>
      simp only [rawSquares, coordinateMatrix_first_leaf, pairImage, triple,
        Matrix.cons_val_zero, U, liftPair]
      split_ifs <;> simp_all
    | inr k =>
      simp only [rawSquares, coordinateMatrix_second_leaf, pairImage, triple,
        Matrix.cons_val_one, V, liftPair]
      split_ifs <;> simp_all

theorem component_subset_convexImage (P : Pair (ι := ι)) : component P ⊆ convexImage := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨lam, hl0, hl1, q, hq, z, hz, he⟩ := exists_planar_mixture p hp
  rw [he, pairImage_affine _ _ q z lam (1 - lam) (by ring)]
  exact (convex_convexHull ℝ rawImage)
    (subset_convexHull ℝ rawImage (planar_pairImage_raw _ _ (pair_ne P) q hq))
    (subset_convexHull ℝ rawImage (planar_pairImage_raw _ _ (pair_ne P) z hz))
    hl0 (by linarith) (by ring)

/-- Forward double-angle map on an arbitrary pair of unit planar vectors. -/
theorem pairImage_double (i j : Coordinate (ι := ι)) (hij : i ≠ j)
    (u v : Vec) (hu : PlaneUnit.Unit u) (hv : PlaneUnit.Unit v) :
    pairImage i j (triple (1, 0) (double u) (double v)) =
      rawSquares (coordinateMatrix (liftPair i j u) (liftPair i j v)) := by
  have hu1 : (1 + dot (1, 0) (double u)) / 2 = u.1 ^ 2 := by
    dsimp [dot, double, PlaneUnit.Unit] at *; nlinarith
  have hu2 : (1 - dot (1, 0) (double u)) / 2 = u.2 ^ 2 := by
    dsimp [dot, double, PlaneUnit.Unit] at *; nlinarith
  have hv1 : (1 + dot (1, 0) (double v)) / 2 = v.1 ^ 2 := by
    dsimp [dot, double, PlaneUnit.Unit] at *; nlinarith
  have hv2 : (1 - dot (1, 0) (double v)) / 2 = v.2 ^ 2 := by
    dsimp [dot, double, PlaneUnit.Unit] at *; nlinarith
  ext e
  cases e with
  | none =>
    change (1 + dot (double u) (double v)) / 2 =
      (coordinateMatrix (liftPair i j u) (liftPair i j v) firstHub secondHub) ^ 2
    rw [double_dot u v hu hv, coordinateMatrix_hubs]
    have hc := liftPair_coupling i j hij u v
    dsimp [DiagonalCouplingSupport.coupling] at hc
    simp only [one_mul] at hc
    rw [hc]
    ring
  | some e => cases e with
    | inl k =>
      simp only [pairImage, triple, Matrix.cons_val_zero, rawSquares,
        coordinateMatrix_first_leaf, liftPair]
      split_ifs <;> simp_all
    | inr k =>
      simp only [pairImage, triple, Matrix.cons_val_one, rawSquares,
        coordinateMatrix_second_leaf, liftPair]
      split_ifs <;> simp_all

end
end UnifiedPSD.BookPairImages
