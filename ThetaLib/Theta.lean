/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Lovász's bound on the Shannon capacity

The *strong power* `G^⊠k` (`LovaszTheta.strongPow G k`) has vertex set `Fin k → V`, two distinct
tuples being adjacent when every coordinate is equal or adjacent in `G`. An *orthonormal
representation* of `G` (`LovaszTheta.IsOrthonormalRep`) assigns unit vectors `u i ∈ ℝ^d` to the
vertices so that distinct non-adjacent vertices get orthogonal vectors.

* `LovaszTheta.indepNum_le`: **Lovász (1979).** If `u` is an orthonormal representation, `c` is a
  unit vector and `1 ≤ t (c · u i)²` for every vertex, then `α(G) ≤ t`.
* `LovaszTheta.indepNum_strongPow_le`: under the same hypotheses, `α(G^⊠k) ≤ t^k` for every `k`
  (tensor powers of the representation).
* `LovaszTheta.indepNum_strongPow_cycle_five`: for the 5-cycle, `α(C₅^⊠k)² ≤ 5^k` for every `k`,
  from Lovász's umbrella representation with `t = √5`.
* `LovaszTheta.indepNum_strongPow_cycle_five_two`: `α(C₅^⊠2) = 5` (Shannon's construction).
* `LovaszTheta.shannonCapacity_cycle_five`: **the Shannon capacity of the pentagon is `√5`**:
  `Θ(C₅) = sup_k α(C₅^⊠k)^{1/k} = √5`.
-/

@[expose] public section

open SimpleGraph

namespace LovaszTheta

variable {V : Type*}

/-- The strong power `G^⊠k`: distinct tuples are adjacent when every coordinate is equal or
adjacent in `G`. -/
def strongPow (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- An orthonormal representation of `G` in `ℝ^d`: unit vectors, orthogonal for distinct
non-adjacent vertices. -/
def IsOrthonormalRep (G : SimpleGraph V) {d : ℕ} (u : V → Fin d → ℝ) : Prop :=
  (∀ i, dotProduct (u i) (u i) = 1) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → dotProduct (u i) (u j) = 0

/-- Bessel's inequality for a finite orthonormal family. -/
theorem bessel_aux {ι κ : Type*} [Fintype ι] (S : Finset κ) (u : κ → ι → ℝ)
    (hu1 : ∀ i ∈ S, dotProduct (u i) (u i) = 1)
    (hu0 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → dotProduct (u i) (u j) = 0) (c : ι → ℝ) :
    ∑ i ∈ S, dotProduct c (u i) ^ 2 ≤ dotProduct c c := by
  classical
  set w := c - ∑ i ∈ S, dotProduct c (u i) • u i with hw
  have h1 : ∀ j ∈ S, dotProduct (∑ i ∈ S, dotProduct c (u i) • u i) (u j) = dotProduct c (u j) := by
    intro j hj
    rw [sum_dotProduct, Finset.sum_eq_single j]
    · rw [smul_dotProduct, hu1 j hj, smul_eq_mul, mul_one]
    · intro i hi hij; rw [smul_dotProduct, hu0 i hi j hj hij, smul_zero]
    · intro h; exact absurd hj h
  have h0 : 0 ≤ dotProduct w w := by
    simp only [dotProduct, ← sq]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : dotProduct w w = dotProduct c c - ∑ i ∈ S, dotProduct c (u i) ^ 2 := by
    have hA : dotProduct (∑ i ∈ S, dotProduct c (u i) • u i) (∑ i ∈ S, dotProduct c (u i) • u i)
        = ∑ i ∈ S, dotProduct c (u i) ^ 2 := by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dotProduct_smul, h1 j hj, smul_eq_mul, sq]
    have hB : dotProduct c (∑ i ∈ S, dotProduct c (u i) • u i) =
        ∑ i ∈ S, dotProduct c (u i) ^ 2 := by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dotProduct_smul, smul_eq_mul, sq]
    rw [hw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hA, hB,
      dotProduct_comm (∑ i ∈ S, dotProduct c (u i) • u i) c, hB]
    ring
  linarith

/-- Lovász's bound for vectors indexed by an arbitrary finite type. -/
theorem indepNum_le_gen [Finite V] (G : SimpleGraph V) {ι : Type*} [Fintype ι]
    (u : V → ι → ℝ)
    (hu1 : ∀ i, dotProduct (u i) (u i) = 1)
    (hu0 : ∀ i j, i ≠ j → ¬ G.Adj i j → dotProduct (u i) (u j) = 0)
    {c : ι → ℝ} (hc : dotProduct c c = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 1 ≤ t * dotProduct c (u i) ^ 2) :
    (G.indepNum : ℝ) ≤ t := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hind := hS.isIndepSet
  rw [← hS.card_eq]
  have hb := bessel_aux S u (fun i _ => hu1 i)
    (fun i hi j hj hij => hu0 i j hij (hind hi hj hij)) c
  rw [hc] at hb
  have : ∀ i ∈ S, (1 : ℝ) ≤ t * dotProduct c (u i) ^ 2 := fun i _ => ht i
  have hsum : (S.card : ℝ) ≤ t * ∑ i ∈ S, dotProduct c (u i) ^ 2 := by
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum this
  nlinarith [Finset.sum_nonneg (fun i (_ : i ∈ S) => sq_nonneg (dotProduct c (u i)))]

/-- Dot products of tensor-product vectors factor coordinatewise. -/
theorem dotProduct_tensor {k : ℕ} {ι : Type*} [Fintype ι] (a b : Fin k → ι → ℝ) :
    dotProduct (fun j : Fin k → ι => ∏ i, a i (j i)) (fun j => ∏ i, b i (j i))
      = ∏ i, dotProduct (a i) (b i) := by
  classical
  simp only [dotProduct]
  rw [Fintype.prod_sum (fun i x => a i x * b i x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]

/-- **Lovász (1979).** An orthonormal representation with handle `c` bounds the independence
number. -/
theorem indepNum_le [Finite V] (G : SimpleGraph V) {d : ℕ} {u : V → Fin d → ℝ}
    (hu : IsOrthonormalRep G u) {c : Fin d → ℝ} (hc : dotProduct c c = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 1 ≤ t * dotProduct c (u i) ^ 2) :
    (G.indepNum : ℝ) ≤ t :=
  indepNum_le_gen G u hu.1 hu.2 hc ht0 ht

/-- **Lovász (1979), multiplicativity.** The same bound holds for strong powers, with `t^k`. -/
theorem indepNum_strongPow_le [Finite V] (G : SimpleGraph V) {d : ℕ} {u : V → Fin d → ℝ}
    (hu : IsOrthonormalRep G u) {c : Fin d → ℝ} (hc : dotProduct c c = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 1 ≤ t * dotProduct c (u i) ^ 2) (k : ℕ) :
    ((strongPow G k).indepNum : ℝ) ≤ t ^ k := by
  classical
  refine indepNum_le_gen (strongPow G k) (ι := Fin k → Fin d) (fun x j => ∏ i, u (x i) (j i)) ?_ ?_
    (c := fun j : Fin k → Fin d => ∏ i, c (j i)) ?_ (pow_nonneg ht0 k) ?_
  · intro x
    rw [dotProduct_tensor (fun i => u (x i)) (fun i => u (x i))]
    simp [hu.1]
  · intro x y hxy hadj
    rw [dotProduct_tensor (fun i => u (x i)) (fun i => u (y i))]
    have : ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
      by_contra h
      push Not at h
      exact hadj ⟨hxy, fun i => by
        by_cases hi : x i = y i
        · exact Or.inl hi
        · exact Or.inr (h i hi)⟩
    obtain ⟨i, hi1, hi2⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hu.2 _ _ hi1 hi2)
  · rw [dotProduct_tensor (fun _ => c) (fun _ => c)]
    simp [hc]
  · intro x
    rw [dotProduct_tensor (fun _ => c) (fun i => u (x i)), ← Finset.prod_pow,
      ← Fin.prod_const, ← Finset.prod_mul_distrib]
    calc (1 : ℝ) = ∏ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := by gcongr with i; exact ht (x i)

/-- The angles `2πi/5` of the pentagon. -/
noncomputable def pentAngle (i : Fin 5) : ℝ := 2 * Real.pi * ((i : ℕ) : ℝ) / 5

/-- Distinct non-adjacent pentagon vertices differ in angle by `±4π/5` or `±6π/5`. -/
theorem pentAngle_sub (i j : Fin 5) (hij : i ≠ j) (hadj : ¬ (cycleGraph 5).Adj i j) :
    pentAngle i - pentAngle j = 4 * Real.pi / 5 ∨
    pentAngle i - pentAngle j = -(4 * Real.pi / 5) ∨
    pentAngle i - pentAngle j = 6 * Real.pi / 5 ∨
    pentAngle i - pentAngle j = -(6 * Real.pi / 5) := by
  replace hadj : ¬ (i - j = 1 ∨ j - i = 1) := fun h => hadj ((cycleGraph_adj (n := 3)).mpr h)
  fin_cases i <;> fin_cases j <;>
    first
    | (exfalso; revert hij hadj; decide)
    | (left; norm_num [pentAngle]; ring1)
    | (right; left; norm_num [pentAngle] ; ring1)
    | (right; right; left; norm_num [pentAngle] ; ring1)
    | (right; right; right; norm_num [pentAngle] ; ring1)

/-- The cosine of the angle between distinct non-adjacent pentagon vertices. -/
theorem cos_pentAngle_sub (i j : Fin 5) (hij : i ≠ j) (hadj : ¬ (cycleGraph 5).Adj i j) :
    Real.cos (pentAngle i - pentAngle j) = -(1 + √5) / 4 := by
  have h4 : Real.cos (4 * Real.pi / 5) = -(1 + √5) / 4 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five]; ring
  have h6 : Real.cos (6 * Real.pi / 5) = -(1 + √5) / 4 := by
    rw [show 6 * Real.pi / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_five]; ring
  rcases pentAngle_sub i j hij hadj with h | h | h | h <;> rw [h] <;> simp [h4, h6]

/-- Height of Lovász's umbrella. -/
noncomputable def umbH : ℝ := Real.sqrt (1 / Real.sqrt 5)

/-- Radius of Lovász's umbrella. -/
noncomputable def umbS : ℝ := Real.sqrt (1 - 1 / Real.sqrt 5)

/-- Lovász's umbrella representation of the pentagon. -/
noncomputable def umbrella (i : Fin 5) : Fin 3 → ℝ :=
  ![umbS * Real.cos (pentAngle i), umbS * Real.sin (pentAngle i), umbH]

theorem umbH_sq : umbH ^ 2 = 1 / Real.sqrt 5 := by
  unfold umbH
  rw [Real.sq_sqrt (by positivity)]

theorem umbS_sq : umbS ^ 2 = 1 - 1 / Real.sqrt 5 := by
  have h5 : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  unfold umbS
  rw [Real.sq_sqrt]
  rw [sub_nonneg, div_le_one (by linarith)]; exact h5

theorem umbrella_dot (i j : Fin 5) :
    dotProduct (umbrella i) (umbrella j) =
      umbS ^ 2 * Real.cos (pentAngle i - pentAngle j) + umbH ^ 2 := by
  simp only [umbrella, dotProduct, Fin.sum_univ_three, Real.cos_sub]
  simp
  ring

theorem umbrella_isOrthonormalRep : IsOrthonormalRep (cycleGraph 5) umbrella := by
  refine ⟨fun i => ?_, fun i j hij hadj => ?_⟩
  · rw [umbrella_dot, sub_self, Real.cos_zero, umbS_sq, umbH_sq]; ring
  · rw [umbrella_dot, cos_pentAngle_sub i j hij hadj, umbS_sq, umbH_sq]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 5 := by positivity
    field_simp
    nlinarith [h5]

theorem indepNum_strongPow_cycle_five_real (k : ℕ) :
    ((strongPow (cycleGraph 5) k).indepNum : ℝ) ≤ Real.sqrt 5 ^ k := by
  refine indepNum_strongPow_le (cycleGraph 5) umbrella_isOrthonormalRep (c := ![0, 0, 1])
    (by simp [dotProduct, Fin.sum_univ_three]) (Real.sqrt_nonneg 5) (fun i => ?_) k
  have : dotProduct ![0, 0, 1] (umbrella i) = umbH := by
    simp [dotProduct, Fin.sum_univ_three, umbrella]
  rw [this, umbH_sq]
  have hpos : 0 < Real.sqrt 5 := by positivity
  rw [mul_one_div_cancel hpos.ne']

/-- For the 5-cycle, `α(C₅^⊠k)² ≤ 5^k`. -/
theorem indepNum_strongPow_cycle_five (k : ℕ) :
    (strongPow (cycleGraph 5) k).indepNum ^ 2 ≤ 5 ^ k := by
  have h := indepNum_strongPow_cycle_five_real k
  have h2 : ((strongPow (cycleGraph 5) k).indepNum : ℝ) ^ 2 ≤ (Real.sqrt 5 ^ k) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)] at h2
  exact_mod_cast h2

/-- **Shannon (1956).** `α(C₅^⊠2) = 5`. -/
theorem indepNum_strongPow_cycle_five_two : (strongPow (cycleGraph 5) 2).indepNum = 5 := by
  have hup := indepNum_strongPow_cycle_five 2
  have hlow : 5 ≤ (strongPow (cycleGraph 5) 2).indepNum := by
    have key : ∀ i j : Fin 5, i ≠ j →
        ¬ ((i = j ∨ i - j = 1 ∨ j - i = 1) ∧ (2 * i = 2 * j ∨ 2 * i - 2 * j = 1 ∨
          2 * j - 2 * i = 1)) := by decide
    have hinj : Function.Injective (fun i : Fin 5 => (![i, 2 * i] : Fin 2 → Fin 5)) := by
      intro i j h
      simpa using congrFun h 0
    have hind : (strongPow (cycleGraph 5) 2).IsIndepSet
        ((Finset.univ.image (fun i : Fin 5 => (![i, 2 * i] : Fin 2 → Fin 5)) : Finset _) :
          Set (Fin 2 → Fin 5)) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      have hij : i ≠ j := fun h => hxy (by rw [h])
      have h0 := hadj.2 0
      have h1 := hadj.2 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rw [cycleGraph_adj (n := 3)] at h0 h1
      exact key i j hij ⟨h0, h1⟩
    have := hind.card_le_indepNum
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  nlinarith

/-- The Shannon capacity `Θ(G) = sup_{k ≥ 1} α(G^⊠k)^{1/k}`. -/
noncomputable def shannonCapacity [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, ((strongPow G (k + 1)).indepNum : ℝ) ^ (1 / ((k : ℝ) + 1))

/-- **Lovász (1979).** The Shannon capacity of the pentagon is `√5`. -/
theorem shannonCapacity_cycle_five : shannonCapacity (cycleGraph 5) = Real.sqrt 5 := by
  have hterm : ∀ k : ℕ,
      ((strongPow (cycleGraph 5) (k + 1)).indepNum : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ Real.sqrt 5 := by
    intro k
    have h := indepNum_strongPow_cycle_five_real (k + 1)
    calc ((strongPow (cycleGraph 5) (k + 1)).indepNum : ℝ) ^ (1 / ((k : ℝ) + 1))
        ≤ (Real.sqrt 5 ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
      _ = Real.sqrt 5 := by
          rw [show (1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ)⁻¹ by push_cast; rw [one_div]]
          exact Real.pow_rpow_inv_natCast (Real.sqrt_nonneg 5) (Nat.succ_ne_zero k)
  have hbdd : BddAbove (Set.range fun k : ℕ =>
      ((strongPow (cycleGraph 5) (k + 1)).indepNum : ℝ) ^ (1 / ((k : ℝ) + 1))) :=
    ⟨Real.sqrt 5, by rintro _ ⟨k, rfl⟩; exact hterm k⟩
  apply le_antisymm (ciSup_le hterm)
  have h1 := le_ciSup hbdd 1
  rw [indepNum_strongPow_cycle_five_two] at h1
  convert h1 using 1
  rw [Real.sqrt_eq_rpow]
  norm_num

end LovaszTheta
