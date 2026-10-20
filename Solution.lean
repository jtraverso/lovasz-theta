/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import ThetaLib.Theta

/-!
# Proofs of the statements in `Challenge.lean`

The theorems are proved in `ThetaLib/Theta.lean` (namespace `LovaszTheta`). The bound for an
orthonormal representation is first proved for vectors indexed by an arbitrary finite type, from
Bessel's inequality (proved directly by expanding `0 ≤ ‖c − Σ (c·uᵢ) uᵢ‖²`) applied to a maximum
independent set. Strong powers use tensor products of the vectors indexed by `Fin k → Fin d`, whose
dot products are products of the coordinate dot products. For the pentagon, Lovász's umbrella
`uᵢ = (s cos θᵢ, s sin θᵢ, h)` with `h² = 1/√5` uses `cos(4π/5) = −(1 + √5)/4`; Shannon's
independent set `{(i, 2i)}` of `C₅ ⊠ C₅` is checked by `decide`. The definitions below are the same
as `LovaszTheta.strongPow`, `IsOrthonormalRep` and `shannonCapacity` in the library.
-/

@[expose] public section

open SimpleGraph

namespace ShannonCapacity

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

/-- **Lovász (1979).** An orthonormal representation with handle `c` bounds the independence
number. -/
theorem indepNum_le [Finite V] (G : SimpleGraph V) {d : ℕ} {u : V → Fin d → ℝ}
    (hu : IsOrthonormalRep G u) {c : Fin d → ℝ} (hc : dotProduct c c = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 1 ≤ t * dotProduct c (u i) ^ 2) :
    (G.indepNum : ℝ) ≤ t :=
  LovaszTheta.indepNum_le G hu hc ht0 ht

/-- **Lovász (1979), multiplicativity.** The same bound holds for strong powers, with `t^k`. -/
theorem indepNum_strongPow_le [Finite V] (G : SimpleGraph V) {d : ℕ} {u : V → Fin d → ℝ}
    (hu : IsOrthonormalRep G u) {c : Fin d → ℝ} (hc : dotProduct c c = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 1 ≤ t * dotProduct c (u i) ^ 2) (k : ℕ) :
    ((strongPow G k).indepNum : ℝ) ≤ t ^ k :=
  LovaszTheta.indepNum_strongPow_le G hu hc ht0 ht k

/-- For the 5-cycle, `α(C₅^⊠k)² ≤ 5^k`. -/
theorem indepNum_strongPow_cycle_five (k : ℕ) :
    (strongPow (cycleGraph 5) k).indepNum ^ 2 ≤ 5 ^ k :=
  LovaszTheta.indepNum_strongPow_cycle_five k

/-- **Shannon (1956).** `α(C₅^⊠2) = 5`. -/
theorem indepNum_strongPow_cycle_five_two : (strongPow (cycleGraph 5) 2).indepNum = 5 :=
  LovaszTheta.indepNum_strongPow_cycle_five_two

/-- The Shannon capacity `Θ(G) = sup_{k ≥ 1} α(G^⊠k)^{1/k}`. -/
noncomputable def shannonCapacity [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, ((strongPow G (k + 1)).indepNum : ℝ) ^ (1 / ((k : ℝ) + 1))

/-- **Lovász (1979).** The Shannon capacity of the pentagon is `√5`. -/
theorem shannonCapacity_cycle_five : shannonCapacity (cycleGraph 5) = Real.sqrt 5 :=
  LovaszTheta.shannonCapacity_cycle_five

end ShannonCapacity
