/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Lovász's bound on the Shannon capacity

The *strong power* `G^⊠k` (`ShannonCapacity.strongPow G k`) has vertex set `Fin k → V`, two distinct
tuples being adjacent when every coordinate is equal or adjacent in `G`. An *orthonormal
representation* of `G` (`ShannonCapacity.IsOrthonormalRep`) assigns unit vectors `u i ∈ ℝ^d` to the
vertices so that distinct non-adjacent vertices get orthogonal vectors.

* `ShannonCapacity.indepNum_le`: **Lovász (1979).** If `u` is an orthonormal representation, `c` is a
  unit vector and `1 ≤ t (c · u i)²` for every vertex, then `α(G) ≤ t`.
* `ShannonCapacity.indepNum_strongPow_le`: under the same hypotheses, `α(G^⊠k) ≤ t^k` for every `k`
  (tensor powers of the representation).
* `ShannonCapacity.indepNum_strongPow_cycle_five`: for the 5-cycle, `α(C₅^⊠k)² ≤ 5^k` for every `k`,
  from Lovász's umbrella representation with `t = √5`.
* `ShannonCapacity.indepNum_strongPow_cycle_five_two`: `α(C₅^⊠2) = 5` (Shannon's construction).
* `ShannonCapacity.shannonCapacity_cycle_five`: **the Shannon capacity of the pentagon is `√5`**:
  `Θ(C₅) = sup_k α(C₅^⊠k)^{1/k} = √5`.

The Mathlib definitions used in these statements are reproduced verbatim, with file and line at the
pinned Mathlib revision, in `MATHLIB_DEFINITIONS.md` at the root of this repository.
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
    (G.indepNum : ℝ) ≤ t := by
  sorry

/-- **Lovász (1979), multiplicativity.** The same bound holds for strong powers, with `t^k`. -/
theorem indepNum_strongPow_le [Finite V] (G : SimpleGraph V) {d : ℕ} {u : V → Fin d → ℝ}
    (hu : IsOrthonormalRep G u) {c : Fin d → ℝ} (hc : dotProduct c c = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 1 ≤ t * dotProduct c (u i) ^ 2) (k : ℕ) :
    ((strongPow G k).indepNum : ℝ) ≤ t ^ k := by
  sorry

/-- For the 5-cycle, `α(C₅^⊠k)² ≤ 5^k`. -/
theorem indepNum_strongPow_cycle_five (k : ℕ) :
    (strongPow (cycleGraph 5) k).indepNum ^ 2 ≤ 5 ^ k := by
  sorry

/-- **Shannon (1956).** `α(C₅^⊠2) = 5`. -/
theorem indepNum_strongPow_cycle_five_two : (strongPow (cycleGraph 5) 2).indepNum = 5 := by
  sorry

/-- The Shannon capacity `Θ(G) = sup_{k ≥ 1} α(G^⊠k)^{1/k}`. -/
noncomputable def shannonCapacity [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, ((strongPow G (k + 1)).indepNum : ℝ) ^ (1 / ((k : ℝ) + 1))

/-- **Lovász (1979).** The Shannon capacity of the pentagon is `√5`. -/
theorem shannonCapacity_cycle_five : shannonCapacity (cycleGraph 5) = Real.sqrt 5 := by
  sorry

end ShannonCapacity
