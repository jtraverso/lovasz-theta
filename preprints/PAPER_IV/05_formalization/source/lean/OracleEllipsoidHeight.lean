import OracleEllipsoid
import OAI.Combinatorics.KMedianRecovery.Recovery.VectorHeight

/-! # Binary storage bounds for the actual oracle ellipsoid

The shape is rounded by the existing `gridShape` update. The center is an
accumulated sum of increments determined by the rounded shape and the
returned normal, so its height increases additively. The estimates from
`Recovery.Grid` and `Recovery.VectorHeight` are adapted to an executable
separator without enumerating its valid-row family.

This module bounds rational storage. It does not assert a Turing-machine
runtime theorem for the separator or the global matching algorithm.
-/

namespace UnifiedPSD.OracleEllipsoid

open Matrix OAI.MetricKMedianRecovery
  OAI.MetricKMedianRecovery.Ellipsoid
  OAI.MetricKMedianRecovery.RationalLinearFeasibility
  OAI.MetricKMedianRecovery.RationalHeight
open scoped Matrix

lemma advance_upper {n : ℕ} (T t : ℕ) (ht : t≤T) (rows : Constraints n) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef)
    (hlo : (realMatrix S.shape-(1/3:ℝ)^t • (1:Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    ((2:ℝ) • realMatrix S.shape-realMatrix (advance (gridDenominator n T) rows S).shape).PosSemidef := by
  unfold advance
  split
  · simpa only [one_smul] using form_scalar_mono _ hS.posSemidef 1 2 (by norm_num)
  · split_ifs with ha
    · simpa only [one_smul] using form_scalar_mono _ hS.posSemidef 1 2 (by norm_num)
    · apply stepShape_upper _ (gridDenominator_pos n T (by omega)) _ _ (by simpa using hn) hS ha
        ((1/3:ℝ)^(T+1))
        (inflatedShape_precision _ _ (by simpa using hn) hS ha t T ht hlo)
      simpa only [Fintype.card_fin] using (gridDenominator_precision n T (by omega)).le

lemma iterate_shape_upper {n : ℕ} (T : ℕ) (rows : Constraints n) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) (h0 : (realMatrix S.shape-1).PosSemidef)
    (t : ℕ) (ht : t≤T) :
    ((2:ℝ)^t • realMatrix S.shape-realMatrix (iterate (gridDenominator n T) rows S t).shape).PosSemidef := by
  induction t with
  | zero => simp only [iterate,pow_zero,one_smul,sub_self]; exact PosSemidef.zero
  | succ t ih =>
    have hi := ih (by omega)
    have hp := iterate_pos _ (gridDenominator_pos n T (by omega)) rows S hn hS t
    have hl := iterate_shape_lower _ (gridDenominator_pos n T (by omega)) rows S hn hS h0 t
    have ha := advance_upper T t (by omega) rows _ hn hp hl
    have hs := form_le_smul _ _ hi 2 (by norm_num)
    rw [smul_smul,←pow_succ'] at hs
    exact form_le_trans _ _ _ ha hs

lemma iterate_shape_entry_bound (n T R : ℕ) (rows : Constraints n) (hn : 2≤n) (hR : 1≤R)
    (t : ℕ) (ht : t≤T) (i j : Fin n) :
    |(iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).shape i j|≤(2:ℚ)^t*(R:ℚ)^2 := by
  have hRq : (1:ℚ)≤R := by exact_mod_cast hR
  have hp := iterate_pos _ (gridDenominator_pos n T (by omega)) rows _ hn
    (initial_pos n R (by positivity)) t
  have hb := iterate_shape_upper T rows _ hn (initial_pos n R (by positivity))
    (initial_shape_lower n R hRq) t ht
  rw [initial_realShape,smul_smul] at hb
  have hd (k : Fin n) : realMatrix (iterate (gridDenominator n T) rows (Ellipsoid.initialState n R) t).shape k k
      ≤(2:ℝ)^t*(R:ℝ)^2 := by
    have hh := hb.diag_nonneg (i:=k)
    simpa only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      Rat.cast_natCast,sub_nonneg] using hh
  have hh := entry_bound_of_diagonal _ hp.posSemidef _ hd i j
  change |((iterate (gridDenominator n T) rows (Ellipsoid.initialState n R) t).shape i j:ℝ)|≤_ at hh
  exact_mod_cast hh


lemma iterate_onGrid {n : ℕ} (D : ℕ) (rows : Constraints n) (S : State n)
    (hS : ∀ i j,OnGrid D (S.shape i j)) (t : ℕ) :
    ∀ i j,OnGrid D ((iterate D rows S t).shape i j) := by
  induction t with
  | zero => exact hS
  | succ t ih =>
    intro i j
    simp only [iterate,advance]
    split
    · exact ih i j
    · split_ifs
      · exact ih i j
      · exact gridShape_onGrid D _ i j


theorem iterate_shape_height (n T R r : ℕ) (rows : Constraints n) (hn : 2≤n) (hR : 1≤R)
    (hRr : R≤2^r) (t : ℕ) (ht : t≤T) (i j : Fin n) :
    let q := (iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).shape i j
    q.den≤2^(4+3*n+2*(T+1)) ∧
    q.num.natAbs≤2^(T+2*r+(4+3*n+2*(T+1))) := by
  dsimp only
  have hD := gridDenominator_pos n T (by omega)
  have hg := iterate_onGrid (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ))
    (initial_onGrid n _ R hD) t i j
  have hd := onGrid_den _ hD _ hg
  refine ⟨hd.trans (gridDenominator_size n T),?_⟩
  have hv := iterate_shape_entry_bound n T R rows hn hR t ht i j
  have hv' : |(iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).shape i j|
      ≤((2^t*R^2:ℕ):ℚ) := by exact_mod_cast hv
  have hnum := numerator_bound _ _ _ hd hv'
  have hpow : 2^t*R^2≤2^(T+2*r) := by
    calc
      _ ≤2^T*(2^r)^2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ht)
        (Nat.pow_le_pow_left hRr 2)
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega
  exact hnum.trans ((Nat.mul_le_mul hpow (gridDenominator_size n T)).trans_eq (pow_add _ _ _).symm)


lemma iterate_shape_Height (n T R r : ℕ) (rows : Constraints n) (hn : 2≤n) (hR : 1≤R)
    (hRr : R≤2^r) (t : ℕ) (ht : t≤T) (i j : Fin n) :
    Height ((iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).shape i j)
      (storedShapeHeight n T r) := by
  have hh := iterate_shape_height n T R r rows hn hR hRr t ht i j
  exact ⟨hh.2,hh.1.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp [storedShapeHeight]; omega))⟩

theorem iterate_center_height (n T R r a : ℕ) (rows : Constraints n)
    (hn : 2≤n) (hR : 1≤R) (hRr : R≤2^r)
    (hrows : ∀ v∈rows, ∀ i,Height (v.coeff i) a) (t : ℕ) (ht : t≤T) (i : Fin n) :
    Height ((iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).center i)
      (t*(incrementHeight n (storedShapeHeight n T r) a+1)) := by
  induction t with
  | zero => exact RationalHeight.zero _
  | succ t ih =>
    have hc := ih (by omega)
    have hs := iterate_shape_Height n T R r rows hn hR hRr t (by omega)
    simp only [iterate,advance]
    split
    · exact hc.mono (Nat.mul_le_mul_right _ (by omega))
    · rename_i v hv
      split_ifs
      · exact hc.mono (Nat.mul_le_mul_right _ (by omega))
      · have hi := center_increment_height _ v.coeff hs
          (hrows v ((badRow_some _ _ _ hv).1)) (by omega) i
        have hh := hc.sub hi
        simp only [rationalStepCenter,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Fintype.card_fin]
        convert hh using 1
        ring


end UnifiedPSD.OracleEllipsoid

