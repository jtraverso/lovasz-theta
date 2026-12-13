module

public import Mathlib

@[expose] public section

namespace PoissonRoute

open scoped BigOperators

/-- Restrict a uniformly relabelled ambient set to an ordered set of marked vertices. -/
def permRestriction {I V : Type*} (mark : I ↪ V) (σ : Equiv.Perm V) : I ↪ V :=
  mark.trans σ.toEmbedding

/-- Postcomposition by a permutation identifies the two fibers explicitly. -/
private def restrictionFiberEquiv {I V : Type*} (mark a b : I ↪ V)
    (σ : Equiv.Perm V) (hσ : ∀ x, σ (a x) = b x) :
    {π : Equiv.Perm V // permRestriction mark π = a} ≃
    {π : Equiv.Perm V // permRestriction mark π = b} where
  toFun π := ⟨π.val.trans σ, by
    ext x
    have hx : π.val (mark x) = a x := DFunLike.congr_fun π.property x
    exact (congrArg σ hx).trans (hσ x)⟩
  invFun π := ⟨π.val.trans σ.symm, by
    ext x
    have hx : π.val (mark x) = b x := DFunLike.congr_fun π.property x
    change σ.symm (π.val (mark x)) = a x
    rw [hx, ← hσ x, σ.symm_apply_apply]⟩
  left_inv π := by
    apply Subtype.ext
    ext x
    exact σ.symm_apply_apply (π.val x)
  right_inv π := by
    apply Subtype.ext
    ext x
    exact σ.apply_symm_apply (π.val x)

private def preimageFibers {X Y : Type*} (f : X → Y) (A : Set Y) :
    (Σ y : A, {x : X // f x = y.val}) ≃ (f ⁻¹' A) where
  toFun := fun ⟨y, x⟩ => ⟨x.val, by
    change f x.val ∈ A
    simpa only [x.property] using y.property⟩
  invFun := fun x => ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    change f x = y at hx
    subst y
    rfl
  right_inv := by intro x; rfl

private theorem card_preimage_uniform {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y) (A : Set Y) (base : Y)
    (hf : ∀ y, Nat.card {x // f x = y} = Nat.card {x // f x = base}) :
    Nat.card (f ⁻¹' A) = Nat.card A * Nat.card {x // f x = base} := by
  classical
  let := Fintype.ofFinite A
  calc
    _ = Nat.card (Σ y : A, {x : X // f x = y.val}) :=
      (Nat.card_congr (preimageFibers f A)).symm
    _ = ∑ _y : A, Nat.card {x // f x = base} := by
      rw [Nat.card_sigma]
      exact Finset.sum_congr rfl fun y _ => hf y.val
    _ = _ := by simp

/-- Restricting a uniform permutation to marked points gives the uniform injection law.
    This cross-product statement is independent of division or nonzero-cardinality instances. -/
theorem uniform_restriction_count {I V : Type*} [Finite V]
    (mark : I ↪ V) (A : Set (I ↪ V)) :
    Nat.card ((permRestriction mark) ⁻¹' A) * Nat.card (I ↪ V) =
      Nat.card A * Nat.card (Equiv.Perm V) := by
  classical
  let : Finite I := Finite.of_injective mark mark.injective
  have hf (y : I ↪ V) :
      Nat.card {π // permRestriction mark π = y} =
        Nat.card {π // permRestriction mark π = mark} := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair y mark y.injective mark.injective
    exact Nat.card_congr (restrictionFiberEquiv mark y mark σ hσ)
  have hA := card_preimage_uniform (permRestriction mark) A mark hf
  have hT := card_preimage_uniform (permRestriction mark) Set.univ mark hf
  simp only [Set.preimage_univ, Nat.card_univ] at hT
  rw [hA, hT]
  ring

/-- A placement of r prescribed blocks into different ambient rows, including their
    independent internal reorderings.  Coordinates are labelled for counting purposes. -/
def blockPlacement {R M Q : Type*}
    (data : (R ↪ M) × (R → Equiv.Perm Q)) : (R × Q) ↪ (M × Q) where
  toFun x := (data.1 x.1, data.2 x.1 x.2)
  inj' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have hij : i = j := data.1.injective (congrArg Prod.fst h)
    subst j
    have huv : u = v := (data.2 i).injective (congrArg Prod.snd h)
    subst v
    rfl

theorem blockPlacement_injective (R M Q : Type*) [Nonempty Q] :
    Function.Injective (@blockPlacement R M Q) := by
  classical
  rintro ⟨slots, internal⟩ ⟨slots', internal'⟩ h
  have hpoint (i : R) (u : Q) :
      (slots i, internal i u) = (slots' i, internal' i u) :=
    DFunLike.congr_fun h (i, u)
  have hs : slots = slots' := by
    ext i
    exact congrArg Prod.fst (hpoint i (Classical.choice ‹Nonempty Q›))
  have hp : internal = internal' := by
    funext i
    ext u
    exact congrArg Prod.snd (hpoint i u)
  cases hs
  cases hp
  rfl

/-- The uniform law draws a permutation of the m*q labelled positions. The event
    says that every prescribed q-block fills a distinct row, up to internal order. -/
def includesMarkedBlocks {r m q : ℕ} (mark : (Fin r × Fin q) ↪ (Fin m × Fin q)) :
    Set (Equiv.Perm (Fin m × Fin q)) :=
  (permRestriction mark) ⁻¹' Set.range (@blockPlacement (Fin r) (Fin m) (Fin q))

/-- Exact joint inclusion count for any r disjoint q-blocks under uniform random
    permutation. Dividing the two counts gives (m)_r (q!)^r / (mq)_(rq). -/
theorem equipartition_inclusion_count {r m q : ℕ} (hq : 0 < q)
    (mark : (Fin r × Fin q) ↪ (Fin m × Fin q)) :
    Nat.card (includesMarkedBlocks mark) * (m * q).descFactorial (r * q) =
      (m.descFactorial r * q.factorial ^ r) * Nat.card (Equiv.Perm (Fin m × Fin q)) := by
  classical
  let : NeZero q := ⟨by omega⟩
  have h := uniform_restriction_count mark (Set.range (@blockPlacement (Fin r) (Fin m) (Fin q)))
  have hg : Nat.card (Set.range (@blockPlacement (Fin r) (Fin m) (Fin q))) =
      m.descFactorial r * q.factorial ^ r := by
    rw [Nat.card_range_of_injective (blockPlacement_injective (Fin r) (Fin m) (Fin q)),
      Nat.card_prod, Nat.card_fun]
    simp [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_perm]
  rw [hg] at h

  have hall : Nat.card ((Fin r × Fin q) ↪ (Fin m × Fin q)) =
      (m * q).descFactorial (r * q) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_prod]
  rw [hall] at h
  exact h

private theorem desc_join (N a b : ℕ) :
    N.descFactorial (a+b) = N.descFactorial a * (N-a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, Nat.descFactorial_succ (N-a), ih]
    have ht : N - (a+b) = N-a-b := by omega
    rw [ht]
    ring

private theorem desc_one_block (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (k*q).descFactorial q = k * q.factorial * (k*q-1).choose (q-1) := by
  have hq' : q - 1 + 1 = q := by omega
  have hkq := Nat.mul_pos hk hq
  have hN : k*q-1+1=k*q := by omega
  have hch := Nat.add_one_mul_choose_eq (k*q-1) (q-1)
  rw [hq', hN] at hch
  have he : k * (k*q-1).choose (q-1) = (k*q).choose q := by
    apply Nat.eq_of_mul_eq_mul_right hq
    calc
      _ = (k*q) * (k*q-1).choose (q-1) := by ring
      _ = _ := hch
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← he]
  ring

/-- The ratio of embedding counts equals the sequential exposure product. -/
theorem blocks_descFactorial_product (q m r : ℕ) (hq : 0 < q) (hr : r ≤ m) :
    (m*q).descFactorial (r*q) = m.descFactorial r * q.factorial ^ r *
      ∏ i ∈ Finset.range r, ((m-i)*q-1).choose (q-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrem : 0 < m-r := by omega
    have hsub : m*q-r*q = (m-r)*q := (Nat.sub_mul m r q).symm
    rw [Nat.succ_mul, desc_join, hsub, ih (by omega),
      desc_one_block (m-r) q hrem hq, Nat.descFactorial_succ, pow_succ, Finset.prod_range_succ]
    ring

/-- Uniform equipartition law, without any prescribed inclusion-count hypothesis:
    the event probability is the reciprocal of the product of the B_i. -/
theorem equipartition_inclusion_product {r m q : ℕ} (hq : 0 < q) (hr : r ≤ m)
    (mark : (Fin r × Fin q) ↪ (Fin m × Fin q)) :
    Nat.card (includesMarkedBlocks mark) *
      (∏ i ∈ Finset.range r, ((m-i)*q-1).choose (q-1)) =
      Nat.card (Equiv.Perm (Fin m × Fin q)) := by
  have h := equipartition_inclusion_count hq mark
  rw [blocks_descFactorial_product q m r hq hr] at h
  have hpos : 0 < m.descFactorial r * q.factorial ^ r :=
    Nat.mul_pos (Nat.descFactorial_pos.mpr hr) (pow_pos (Nat.factorial_pos q) r)
  apply Nat.eq_of_mul_eq_mul_right hpos
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

end PoissonRoute
