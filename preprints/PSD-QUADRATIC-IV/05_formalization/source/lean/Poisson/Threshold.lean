module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace PoissonRoute

/-- The factorial coefficient bound in order r, with both denominators cleared. -/
def FactorialBound (B : ℕ → ℝ) (s : ℕ) : Prop :=
  ∀ r ≤ s,
    (∏ i ∈ Finset.range r, (((s : ℝ) - i) * B 0)) ≤
    ∏ i ∈ Finset.range r, ((s : ℝ) * B i)

/-- Monotonicity of successive increments of a function on the natural numbers. -/
def ConvexSteps (f : ℕ → ℝ) : Prop :=
  ∀ x y : ℕ, x ≤ y → f (x + 1) - f x ≤ f (y + 1) - f y

theorem choose_convexSteps (k : ℕ) :
    ConvexSteps (fun x : ℕ => (x.choose k : ℝ)) := by
  cases k with
  | zero =>
    intro x y h
    simp
  | succ k =>
    intro x y h
    have hd (t : ℕ) :
        (((t + 1).choose (k + 1) : ℕ) : ℝ) - (t.choose (k + 1) : ℝ) =
          (t.choose k : ℝ) := by
      rw [Nat.choose_succ_succ']
      push_cast
      ring
    change (((x + 1).choose (k + 1) : ℕ) : ℝ) - (x.choose (k + 1) : ℝ) ≤
      (((y + 1).choose (k + 1) : ℕ) : ℝ) - (y.choose (k + 1) : ℝ)
    rw [hd, hd]
    exact_mod_cast Nat.choose_le_choose k h

theorem power_convexSteps (k : ℕ) :
    ConvexSteps (fun x : ℕ => (x : ℝ) ^ k) := by
  induction k with
  | zero =>
    intro x y h
    simp
  | succ k ih =>
    intro x y h
    have hxy : (x : ℝ) ≤ y := by exact_mod_cast h
    have hpow : (x : ℝ) ^ k ≤ (y : ℝ) ^ k := by gcongr
    have hdiff : ((x : ℝ) + 1) ^ k - (x : ℝ) ^ k ≤
        ((y : ℝ) + 1) ^ k - (y : ℝ) ^ k := by
      simpa using ih x y h
    have hpos : 0 ≤ ((x : ℝ) + 1) ^ k - (x : ℝ) ^ k := by
      apply sub_nonneg.mpr
      gcongr
      linarith
    have hmul := mul_le_mul
      (show (x : ℝ) + 1 ≤ (y : ℝ) + 1 by linarith) hdiff hpos
      (show (0 : ℝ) ≤ y + 1 by positivity)
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith only [hmul, hpow]

/-- Summing first differences gives the same monotonicity at every stride. -/
theorem ConvexSteps.stride {f : ℕ → ℝ} (hf : ConvexSteps f)
    (q x y : ℕ) (hxy : x ≤ y) :
    f (x + q) - f x ≤ f (y + q) - f y := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hlast := hf (x + q) (y + q) (by omega)
    simp only [Nat.add_succ]
    linarith

/-- A reversed convex profile loses at most its first loss at each admissible step. -/
theorem reverse_step_loss {f : ℕ → ℝ} (hf : ConvexSteps f)
    {top q i : ℕ} (hend : q * (i + 1) ≤ top) :
    f (top - q * i) - f (top - q * (i + 1)) ≤
      f top - f (top - q) := by
  have hmul : q * (i + 1) = q * i + q := Nat.mul_succ q i
  have hle : top - q * (i + 1) ≤ top - q := by omega
  have hleft : top - q * (i + 1) + q = top - q * i := by omega
  have hright : top - q + q = top := by omega
  have ht := hf.stride q (top - q * (i + 1)) (top - q) hle
  rwa [hleft, hright] at ht

theorem profile_secant {B : ℕ → ℝ} {s : ℕ}
    (hstep : ∀ j, j + 1 < s → B j - B (j + 1) ≤ B 0 - B 1)
    {i : ℕ} (hi : i < s) :
    B 0 - B i ≤ (i : ℝ) * (B 0 - B 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hbefore := ih (by omega)
    have hlast := hstep i hi
    simp only [Nat.cast_succ]
    linarith

theorem profile_factorial_iff {B : ℕ → ℝ} {s : ℕ}
    (hs : 0 < s) (hb : 0 < B 0) (hB : ∀ i, 0 ≤ B i)
    (hstep : ∀ j, j + 1 < s → B j - B (j + 1) ≤ B 0 - B 1) :
    FactorialBound B s ↔ ((s : ℝ) - 1) * B 0 ≤ (s : ℝ) * B 1 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  constructor
  · intro hp
    by_cases hsmall : s = 1
    · subst s
      simpa using hB 1
    · have ht := hp 2 (by omega)
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
        Nat.cast_zero, Nat.cast_one, sub_zero] at ht
      by_contra! h
      have hbad := mul_pos (mul_pos hs' hb) (sub_pos.mpr h)
      nlinarith only [ht, hbad]
  · intro hc r hr
    apply Finset.prod_le_prod₀
    · intro i hi
      have hir := Finset.mem_range.mp hi
      have his : (i : ℝ) ≤ s := by exact_mod_cast (show i ≤ s by omega)
      exact mul_nonneg (sub_nonneg.mpr his) hb.le
    · intro i hi
      have hir := Finset.mem_range.mp hi
      have his : i < s := by omega
      have h1 := mul_le_mul_of_nonneg_left (profile_secant hstep his) hs'.le
      have hc' : (s : ℝ) * (B 0 - B 1) ≤ B 0 := by linarith
      have h2 := mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ i by positivity)
      nlinarith only [h1, h2]

/-- The number of available blocks containing a distinguished vertex at exposure i. -/
noncomputable def blockProfile (q m i : ℕ) : ℝ :=
  ((q * m - 1 - q * i).choose (q - 1) : ℕ)

/-- The number of available partners in the transversal model at exposure i. -/
noncomputable def transversalProfile (q n i : ℕ) : ℝ := ((n - i : ℕ) : ℝ) ^ (q - 1)

theorem block_factorial_iff {q m s : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hs : 0 < s) (hsm : s ≤ m) :
    FactorialBound (blockProfile q m) s ↔
      ((s : ℝ) - 1) * blockProfile q m 0 ≤ (s : ℝ) * blockProfile q m 1 := by
  apply profile_factorial_iff hs
  · have hh : q ≤ q * m := by
      calc
        q = q * 1 := by simp
        _ ≤ q * m := Nat.mul_le_mul_left q (by omega)
    have hk : q - 1 ≤ q * m - 1 := by omega
    simpa [blockProfile] using (show (0 : ℝ) < ((q * m - 1).choose (q - 1) : ℝ) by
      exact_mod_cast Nat.choose_pos hk)
  · intro i
    unfold blockProfile
    positivity
  · intro i hi
    have hfit' := Nat.mul_lt_mul_of_pos_left
      (show i + 1 < m by omega) (show 0 < q by omega)
    have hfit : q * (i + 1) ≤ q * m - 1 := by omega
    simpa [blockProfile] using
      (reverse_step_loss (choose_convexSteps (q - 1)) hfit)

theorem transversal_factorial_iff {q n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hsn : s ≤ n) :
    FactorialBound (transversalProfile q n) s ↔
      ((s : ℝ) - 1) * (n : ℝ) ^ (q - 1) ≤ (s : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (q - 1) := by
  have hiff := @profile_factorial_iff (transversalProfile q n) s hs
    (by
      simp only [transversalProfile, Nat.sub_zero]
      exact pow_pos (by exact_mod_cast hn) _)
    (by
      intro i
      unfold transversalProfile
      positivity)
    (by
      intro i hi
      have hfit : 1 * (i + 1) ≤ n := by omega
      simpa [transversalProfile] using
        (reverse_step_loss (power_convexSteps (q - 1)) hfit))
  simpa [transversalProfile] using hiff

/-- The first block-size-three example at which incompletely covering marks suffice to fail. -/
theorem twelve_triples_rank_two : FactorialBound (blockProfile 3 4) 2 := by
  apply (block_factorial_iff (q := 3) (m := 4) (s := 2) (by decide) (by decide) (by decide) (by decide)).2
  norm_num [blockProfile, Nat.choose]

theorem twelve_triples_rank_three : ¬ FactorialBound (blockProfile 3 4) 3 := by
  intro h
  have hcut := (block_factorial_iff (q := 3) (m := 4) (s := 3) (by decide) (by decide) (by decide) (by decide)).1 h
  norm_num [blockProfile, Nat.choose] at hcut

end PoissonRoute
