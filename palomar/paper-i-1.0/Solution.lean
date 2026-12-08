/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThetaSDP.RelaxedSlater
public import ThetaSDP.CompatibleReserves
public import ThetaSDP.CompletionDuality
public import ThetaSDP.ReservedDuality
public import ThetaSDP.ForestReserves
public import ThetaSDP.ChordalCompletion
public import ThetaSDP.CliqueBudgets
public import ThetaSDP.SplitCompletion
public import ThetaSDP.BipartiteReserves
public import ThetaSDP.TwoHubExact

/-!
# Solution: Paper I main theorems from the ThetaSDP library

Every statement of `Challenge.lean` is restated verbatim and proved by a thin wrapper
around the author's ThetaSDP library (pinned at the Paper I frozen source,
`jtraverso/lovasz-theta@33586aeee4a7133917566e8211d2c3f6302a6051`). The only new
arguments are the translation of Mathlib-only matrix statements to ThetaSDP's symmetric
subspace, weak duality, compactness, and padding a trace or a diagonal by a nonnegative
multiple of the identity.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace RobustPSDCompletion

/-! ## Auxiliary facts (not part of the comparison) -/

namespace Aux

/-- The entrywise pairing of two positive semidefinite real matrices is nonnegative. -/
theorem psd_pairing_nonneg {V : Type*} [Fintype V] (A X : Matrix V V ℝ)
    (hA : A.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ ∑ j, ∑ k, A j k * X j k := by
  classical
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have he (j k : V) : X j k = ∑ l, M l j * M l k := by
    rw [hM]
    simp [Matrix.mul_apply]
  have hrow (l : V) : 0 ≤ ∑ j, ∑ k, M l j * A j k * M l k := by
    have h := hA.2 (M l)
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum] at h
    convert h using 2 with j _ k _
    ring
  have hsum : ∑ j, ∑ k, A j k * X j k = ∑ l, ∑ j, ∑ k, M l j * A j k * M l k := by
    simp_rw [he, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  exact Finset.sum_nonneg fun l _ => hrow l

/-- Weak duality for the matrix program of Theorem 1.1. -/
theorem weak_duality {V I : Type*} [Fintype V] [Fintype I]
    (C : Matrix V V ℝ) (D : I → Matrix V V ℝ) (b : I → ℝ)
    (X : Matrix V V ℝ) (hX : X.PosSemidef) (hXb : ∀ i, ∑ j, ∑ k, D i j k * X j k = b i)
    (y : I → ℝ) (hy : (∑ i, y i • D i - C).PosSemidef) :
    ∑ j, ∑ k, C j k * X j k ≤ ∑ i, y i * b i := by
  have h := psd_pairing_nonneg _ X hy hX
  have he : ThetaSDP.pairing (ThetaSDP.matrixAdjoint D y - C) X =
      ∑ i, y i * b i - ∑ j, ∑ k, C j k * X j k := by
    rw [ThetaSDP.pairing_sub_left, ThetaSDP.matrixAdjoint_pairing]
    simp only [ThetaSDP.pairing, hXb]
  change 0 ≤ ThetaSDP.pairing (ThetaSDP.matrixAdjoint D y - C) X at h
  linarith

/-- Padding a PSD matrix by a nonnegative multiple of the identity. -/
theorem pad {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ)
    (hX : X.PosSemidef) (e : ℝ) (he : 0 ≤ e) :
    (X + e • (1 : Matrix n n ℝ)).PosSemidef ∧
      (∀ i, (X + e • (1 : Matrix n n ℝ)) i i = X i i + e) ∧
      (∀ i j, i ≠ j → (X + e • (1 : Matrix n n ℝ)) i j = X i j) ∧
      (X + e • (1 : Matrix n n ℝ)).trace = X.trace + e * Fintype.card n := by
  refine ⟨hX.add (Matrix.PosSemidef.one.smul he), fun i => by simp, fun i j hij => by
    simp [Matrix.one_apply_ne hij], ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]

end Aux

/-! ## Theorem 1.1: attained semidefinite duality -/

section Duality

variable {V I : Type*} [Fintype V] [Nonempty V] [Fintype I]

theorem attained_sdp_duality
    (C : Matrix V V ℝ) (hC : C.IsHermitian)
    (D : I → Matrix V V ℝ) (hD : ∀ i, (D i).IsHermitian) (b : I → ℝ)
    (X₀ : Matrix V V ℝ) (hX₀ : X₀.PosDef)
    (hX₀b : ∀ i, ∑ j, ∑ k, D i j k * X₀ j k = b i)
    (hbdd : BddAbove {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧
      (∀ i, ∑ j, ∑ k, D i j k * X j k = b i) ∧ t = ∑ j, ∑ k, C j k * X j k}) :
    IsLeast {v : ℝ | ∃ y : I → ℝ, (∑ i, y i • D i - C).PosSemidef ∧ v = ∑ i, y i * b i}
      (sSup {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧
        (∀ i, ∑ j, ∑ k, D i j k * X j k = b i) ∧ t = ∑ j, ∑ k, C j k * X j k}) := by
  classical
  set S := {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧
      (∀ i, ∑ j, ∑ k, D i j k * X j k = b i) ∧ t = ∑ j, ∑ k, C j k * X j k} with hSdef
  have hset : (ThetaSDP.symmetricObjective C) '' {X : ThetaSDP.symmetricSpace V |
      X ∈ ThetaSDP.symmetricPSD V ∧ ThetaSDP.matrixEqualities D X = b} = S := by
    ext t
    constructor
    · rintro ⟨X, ⟨hX, hXb⟩, rfl⟩
      exact ⟨X, hX, fun i => congrFun hXb i, rfl⟩
    · rintro ⟨X, hX, hXb, rfl⟩
      exact ⟨⟨X, (ThetaSDP.mem_symmetricSpace_iff X).2 hX.isHermitian⟩,
        ⟨hX, funext hXb⟩, rfl⟩
  let X₀' : ThetaSDP.symmetricSpace V :=
    ⟨X₀, (ThetaSDP.mem_symmetricSpace_iff X₀).2 hX₀.isHermitian⟩
  obtain ⟨y, hy, hval⟩ := ThetaSDP.attained_matrix_slater_bddAbove C hC D hD b X₀' hX₀
    (funext hX₀b) (by rw [hset]; exact hbdd)
  rw [hset] at hval
  refine ⟨⟨y, hy, hval.symm⟩, ?_⟩
  rintro v ⟨y', hy', rfl⟩
  apply csSup_le ⟨_, X₀, hX₀.posSemidef, hX₀b, rfl⟩
  rintro t ⟨X, hX, hXb, rfl⟩
  exact Aux.weak_duality C D b X hX hXb y' hy'

theorem attained_sdp_duality_of_isCompact
    (C : Matrix V V ℝ) (hC : C.IsHermitian)
    (D : I → Matrix V V ℝ) (hD : ∀ i, (D i).IsHermitian) (b : I → ℝ)
    (X₀ : Matrix V V ℝ) (hX₀ : X₀.PosDef)
    (hX₀b : ∀ i, ∑ j, ∑ k, D i j k * X₀ j k = b i)
    (hcpt : IsCompact {X : Matrix V V ℝ | X.PosSemidef ∧
      ∀ i, ∑ j, ∑ k, D i j k * X j k = b i}) :
    ∃ p : ℝ,
      IsGreatest {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧
        (∀ i, ∑ j, ∑ k, D i j k * X j k = b i) ∧ t = ∑ j, ∑ k, C j k * X j k} p ∧
      IsLeast {v : ℝ | ∃ y : I → ℝ, (∑ i, y i • D i - C).PosSemidef ∧
        v = ∑ i, y i * b i} p := by
  set S := {t : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧
      (∀ i, ∑ j, ∑ k, D i j k * X j k = b i) ∧ t = ∑ j, ∑ k, C j k * X j k} with hSdef
  have hS : S = (fun X : Matrix V V ℝ => ∑ j, ∑ k, C j k * X j k) ''
      {X : Matrix V V ℝ | X.PosSemidef ∧ ∀ i, ∑ j, ∑ k, D i j k * X j k = b i} := by
    ext t
    constructor
    · rintro ⟨X, hX, hXb, rfl⟩
      exact ⟨X, ⟨hX, hXb⟩, rfl⟩
    · rintro ⟨X, ⟨hX, hXb⟩, rfl⟩
      exact ⟨X, hX, hXb, rfl⟩
  have hcont : Continuous (fun X : Matrix V V ℝ => ∑ j, ∑ k, C j k * X j k) :=
    continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
      continuous_const.mul ((continuous_apply k).comp (continuous_apply j))
  have hScpt : IsCompact S := hS ▸ hcpt.image hcont
  have hne : S.Nonempty := ⟨_, X₀, hX₀.posSemidef, hX₀b, rfl⟩
  refine ⟨sSup S, ⟨hScpt.sSup_mem hne, fun t ht => le_csSup hScpt.bddAbove ht⟩, ?_⟩
  exact attained_sdp_duality C hC D hD b X₀ hX₀ hX₀b hScpt.bddAbove

end Duality

/-! ## Compatible reserves and the two exact budget criteria -/

section Budgets

variable {V : Type*} [Fintype V]

theorem triangleFree_compatible_reserve (G : SimpleGraph V) (W : Matrix V V ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hsupp : ∀ i j, ¬G.Adj i j → W i j = 0)
    (htri : ∀ i j k, G.Adj i j → G.Adj i k → ¬G.Adj j k) :
    ∃ d : V → ℝ, ∑ j, d j = 2 * ∑ i, Real.sqrt (∑ j, W i j ^ 2) ∧
      ∀ T : Matrix V V ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j| ≤ W i j + W j i) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ j, X j j = d j) ∧
          ∀ i j, G.Adj i j → X i j = T i j := by
  classical
  exact ThetaSDP.triangleFree_star_box_completion G W hW hsupp htri

theorem adaptive_budget_iff_sparse_l1 [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (B : ℝ) (hB : 0 < B) :
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j| ≤ 1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = B ∧
        ∀ i j, G.Adj i j → X i j = T i j) ↔
    (∀ Y : Matrix V V ℝ, (∀ i j, ¬G.Adj i j → Y i j = 0) →
      ((1 : Matrix V V ℝ) + Y).PosSemidef →
        ∑ i, ∑ j, |Y i j| ≤ B) :=
  ThetaSDP.free_completion_budget_iff_sparse_l1 G B hB

open Classical in
theorem reserved_diagonal_iff_sparse_psd [Nonempty V]
    (G : SimpleGraph V) (d : V → ℝ) (hd : 0 < ∑ i, d i) :
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j| ≤ 1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = d i) ∧
        ∀ i j, G.Adj i j → X i j = T i j) ↔
    (∀ S : Matrix V V ℝ, S.PosSemidef →
      (∀ i j, i ≠ j → ¬G.Adj i j → S i j = 0) →
      ∑ i, ∑ j, (if G.Adj i j then |S i j| else 0) ≤ ∑ i, d i * S i i) := by
  classical
  exact ThetaSDP.reserved_diagonal_iff_sparse_psd G d hd

end Budgets

/-! ## Graph families with exact budgets -/

section Families

variable {V : Type*} [Fintype V]

theorem forest_reserved_iff_adaptive [Nonempty V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (B : ℝ) :
    (∃ d : V → ℝ, ∑ i, d i = B ∧
      ∀ T : Matrix V V ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j| ≤ 1) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = d i) ∧
          ∀ i j, G.Adj i j → X i j = T i j) ↔
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j| ≤ 1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = B ∧
        ∀ i j, G.Adj i j → X i j = T i j) := by
  classical
  exact ThetaSDP.forest_reserved_iff_adaptive G hG B

theorem chordal_reserved_iff_adaptive [Nonempty V] (G : SimpleGraph V)
    (ord : V → ℕ) (hinj : Function.Injective ord)
    (hpeo : ∀ v i j, ord v < ord i → ord v < ord j →
      G.Adj v i → G.Adj v j → i ≠ j → G.Adj i j)
    (B : ℝ) (hB : 0 < B) :
    (∃ d : V → ℝ, ∑ i, d i = B ∧
      ∀ T : Matrix V V ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j| ≤ 1) →
        ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ i, X i i = d i) ∧
          ∀ i j, G.Adj i j → X i j = T i j) ↔
    (∀ T : Matrix V V ℝ, T.IsHermitian →
      (∀ i j, G.Adj i j → |T i j| ≤ 1) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace = B ∧
        ∀ i j, G.Adj i j → X i j = T i j) := by
  classical
  exact ThetaSDP.elimination_reserved_iff_adaptive G
    (ThetaSDP.simplicialElimination_of_order G ord hinj hpeo) B hB

theorem completeSplit_reserved_budget {P J : Type*} [Fintype P] [Fintype J] [Nonempty P]
    (G : SimpleGraph (P ⊕ J))
    (hPP : ∀ p q : P, G.Adj (Sum.inl p) (Sum.inl q) ↔ p ≠ q)
    (hPJ : ∀ (p : P) (j : J), G.Adj (Sum.inl p) (Sum.inr j))
    (hJJ : ∀ j j' : J, ¬G.Adj (Sum.inr j) (Sum.inr j'))
    (B : ℝ) :
    (∃ d : P ⊕ J → ℝ, ∑ i, d i = B ∧
      ∀ T : Matrix (P ⊕ J) (P ⊕ J) ℝ, T.IsHermitian →
        (∀ i j, G.Adj i j → |T i j| ≤ 1) →
        ∃ X : Matrix (P ⊕ J) (P ⊕ J) ℝ, X.PosSemidef ∧ (∀ i, X i i = d i) ∧
          ∀ i j, G.Adj i j → X i j = T i j) ↔
    (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) - 1) +
      2 * (Fintype.card P : ℝ) * Real.sqrt (Fintype.card J : ℝ) ≤ B := by
  classical
  have hGeq : G = ThetaSDP.completeSplitGraph P J := by
    ext i j
    rcases i with p | j₁ <;> rcases j with q | j₂
    · simp [ThetaSDP.completeSplitGraph, hPP]
    · simp [ThetaSDP.completeSplitGraph, hPJ]
    · simp [ThetaSDP.completeSplitGraph, G.adj_comm (Sum.inr j₁), hPJ]
    · simp [ThetaSDP.completeSplitGraph, hJJ]
  subst hGeq
  set bound := (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) - 1) +
      2 * (Fintype.card P : ℝ) * Real.sqrt (Fintype.card J : ℝ) with hbound
  constructor
  · rintro ⟨d, hd, h⟩
    let T : Matrix (P ⊕ J) (P ⊕ J) ℝ := fun i j => if i = j then 0 else -1
    have hT : T.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      simp [T, eq_comm]
    have hTb : ∀ i j, (ThetaSDP.completeSplitGraph P J).Adj i j → |T i j| ≤ 1 := by
      intro i j _
      by_cases hij : i = j <;> simp [T, hij]
    obtain ⟨X, hX, hXd, hXe⟩ := h T hT hTb
    have hlow := ThetaSDP.completeSplit_negative_trace_lower X hX
      (fun i j hij => by
        rw [hXe _ _ (by simpa [ThetaSDP.completeSplitGraph] using hij)]
        simp [T, hij])
      (fun i j => by
        rw [hXe _ _ (by simp [ThetaSDP.completeSplitGraph])]
        simp [T])
    have htr : X.trace = B := by
      rw [← hd]
      simp [Matrix.trace, hXd]
    rw [htr] at hlow
    exact hlow
  · intro hB
    obtain ⟨d₀, hd₀, h₀⟩ := ThetaSDP.completeSplit_reserved_upper (P := P) (J := J)
    have hcard : (0 : ℝ) < Fintype.card (P ⊕ J) := by
      exact_mod_cast Fintype.card_pos
    set e := (B - bound) / Fintype.card (P ⊕ J) with he
    have he0 : 0 ≤ e := div_nonneg (by linarith) hcard.le
    refine ⟨fun i => d₀ i + e, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hd₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he]
      field_simp
      ring
    · intro T hT hTb
      obtain ⟨X, hX, hXd, hXe⟩ := h₀ T hT hTb
      obtain ⟨hp, hdiag, hoff, -⟩ := Aux.pad X hX e he0
      refine ⟨_, hp, fun i => by rw [hdiag, hXd], fun i j hij => ?_⟩
      rw [hoff i j (ThetaSDP.completeSplitGraph P J |>.ne_of_adj hij), hXe i j hij]

theorem twoHub_adaptive_budget {J : Type*} [Fintype J] (B : ℝ) :
    (∀ r : Bool × J → ℝ, (∀ i, |r i| ≤ 1) →
      ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ, X.PosSemidef ∧ X.trace = B ∧
        ∀ b j, X (Sum.inl b) (Sum.inr j) = r (b, j)) ↔
    2 * Real.sqrt (2 * ((Fintype.card J / 2 : ℕ) : ℝ)) +
      2 * Real.sqrt (2 * ((Fintype.card J - Fintype.card J / 2 : ℕ) : ℝ)) ≤ B := by
  classical
  have hcost : 2 * Real.sqrt (2 * ((Fintype.card J / 2 : ℕ) : ℝ)) +
      2 * Real.sqrt (2 * ((Fintype.card J - Fintype.card J / 2 : ℕ) : ℝ)) =
      ThetaSDP.twoHubWorstCost (Fintype.card J) := rfl
  rw [hcost, ← ThetaSDP.twoHub_adaptive_exact (J := J) B]
  constructor
  · intro h r hr
    obtain ⟨X, hX, htr, hXe⟩ := h r hr
    exact ⟨X, hX, htr.le, hXe⟩
  · intro h r hr
    obtain ⟨X, hX, htr, hXe⟩ := h r hr
    have hcard : (0 : ℝ) < Fintype.card (Bool ⊕ J) := by
      exact_mod_cast Fintype.card_pos
    set e := (B - X.trace) / Fintype.card (Bool ⊕ J) with he
    have he0 : 0 ≤ e := div_nonneg (by linarith) hcard.le
    obtain ⟨hp, -, hoff, htr'⟩ := Aux.pad X hX e he0
    refine ⟨_, hp, ?_, fun b j => by rw [hoff _ _ Sum.inl_ne_inr, hXe]⟩
    rw [htr', he]
    field_simp
    ring

theorem twoHub_reserved_budget {J : Type*} [Fintype J] (B : ℝ)
    (hm : 2 ≤ Fintype.card J) :
    (∃ d : Bool ⊕ J → ℝ, ∑ i, d i = B ∧
      ∀ r : Bool × J → ℝ, (∀ i, |r i| ≤ 1) →
        ∃ X : Matrix (Bool ⊕ J) (Bool ⊕ J) ℝ, X.PosSemidef ∧
          (∀ i, X i i = d i) ∧ ∀ b j, X (Sum.inl b) (Sum.inr j) = r (b, j)) ↔
    4 * Real.sqrt (Fintype.card J : ℝ) ≤ B := by
  classical
  exact ThetaSDP.twoHub_reserved_exact B hm

theorem twoHub_gap_iff_odd (m : ℕ) :
    2 * Real.sqrt (2 * ((m / 2 : ℕ) : ℝ)) + 2 * Real.sqrt (2 * ((m - m / 2 : ℕ) : ℝ)) <
      4 * Real.sqrt (m : ℝ) ↔ m % 2 = 1 :=
  ThetaSDP.twoHubCost_lt_reserve_iff_odd m

end Families

end RobustPSDCompletion
