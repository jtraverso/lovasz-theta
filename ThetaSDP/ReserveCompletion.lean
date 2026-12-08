module

public import ThetaSDP.OptimizedBoxes
public import ThetaSDP.GeometricBounds

/-! Exact trace budgets after reserving a diagonal margin, and sharp
completion radii for a prescribed star. The latter allows free entries
between leaves, rather than requiring them to vanish. -/

@[expose] public section
noncomputable section

open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Allocate a prescribed diagonal reserve before choosing a perturbation.
The trace budget is exactly additive, with no loss between the two parts. -/
theorem diagonal_box_reserve_budget_iff [Nonempty V]
    (W : Matrix V V ℝ) (hW : W.IsHermitian) (hn : ∀ i j, 0 ≤ W i j)
    (r : V → ℝ) (B : ℝ) :
    (∃ d : V → ℝ, (∑ i,d i)=B ∧
      ∀ Z : Matrix V V ℝ, Z.IsHermitian → (∀ i j, |Z i j| ≤ W i j) →
        (Matrix.diagonal d+Z-Matrix.diagonal r).PosSemidef) ↔
    objective W+(∑ i,r i) ≤ B := by
  classical
  have hshift (d : V → ℝ) (Z : Matrix V V ℝ) :
      Matrix.diagonal d+Z-Matrix.diagonal r =
        Matrix.diagonal (fun i => d i-r i)+Z := by
    ext i j
    by_cases he : i=j
    · subst j
      simp [Matrix.diagonal_apply]
      <;> ring
    · simp [Matrix.diagonal_apply,he]
  constructor
  · rintro ⟨d,hd,h⟩
    have he : (∑ i : V,d i-r i)=B-∑ i,r i := by
      rw [Finset.sum_sub_distrib,hd]
    have hb := (weighted_diagonal_box_budget_iff W hW hn (B-∑ i,r i)).mp
      ⟨fun i => d i-r i,he,fun Z hZ hZb => by
        rw [← hshift d Z]
        exact h Z hZ hZb⟩
    linarith
  · intro h
    have h' : objective W ≤ B-∑ i,r i := by linarith
    obtain ⟨d,hd,hbox⟩ := (weighted_diagonal_box_budget_iff W hW hn _).mpr h'
    let e : V → ℝ := fun i => d i+r i
    refine ⟨e,?_,?_⟩
    · change (∑ i : V,d i+r i)=B
      rw [Finset.sum_add_distrib,hd]
      ring
    · intro Z hZ hZb
      rw [hshift]
      have he : (fun i => e i-r i)=d := by
        funext i
        simp [e]
      rw [he]
      exact hbox Z hZ hZb

/-- Necessary squared trace budget for a prescribed off-diagonal row.
All other entries of the PSD matrix are free. -/
theorem star_row_trace_sq_bound (X : Matrix V V ℝ) (hp : X.PosSemidef)
    (i : V) :
    (∑ j ∈ Finset.univ.erase i,(X i j)^2) ≤ X.trace^2/4 := by
  classical
  have hsum : (∑ j ∈ Finset.univ.erase i,(X i j)^2) ≤
      X i i * (∑ j ∈ Finset.univ.erase i,X j j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => psd_entry_sq_le_diag_product hp i j)
  have hd : (∑ j ∈ Finset.univ.erase i,X j j) + X i i = X.trace := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rfl
  have he : (∑ j ∈ Finset.univ.erase i,X j j) = X.trace-X i i := by
    linarith only [hd]
  rw [he] at hsum
  nlinarith only [hsum,sq_nonneg (X.trace-2*X i i)]

/-- For a positive trace budget, reserve B/2 at the central vertex, use
rank one to realize the requested row, and fill the remaining trace
at the center. This proves the exact star completion criterion. -/
theorem star_row_completion_iff (i : V) (r : V → ℝ) (B : ℝ) (hB : 0 < B) :
    (∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace=B ∧
      ∀ j, j≠i → X i j=r j) ↔
    (∑ j ∈ Finset.univ.erase i,(r j)^2) ≤ B^2/4 := by
  classical
  constructor
  · rintro ⟨X,hp,ht,hrow⟩
    have h := star_row_trace_sq_bound X hp i
    rw [ht] at h
    calc
      (∑ j ∈ Finset.univ.erase i,(r j)^2) =
          ∑ j ∈ Finset.univ.erase i,(X i j)^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hrow j (Finset.mem_erase.mp hj).1]
      _ ≤ _ := h
  · intro h
    let a := B/2
    have ha : 0 < a := by dsimp [a]; positivity
    let v : V → ℝ := fun j => if j=i then 1 else r j/a
    let R : Matrix V V ℝ := a • Matrix.vecMulVec v v
    have hR : R.PosSemidef := by
      apply Matrix.PosSemidef.smul _ ha.le
      simpa using Matrix.posSemidef_vecMulVec_self_star v
    have hv : v i=1 := by simp [v]
    have hsum : (∑ j : V,(v j)^2) =
        1+(∑ j ∈ Finset.univ.erase i,(r j)^2)/a^2 := by
      have hsplit := Finset.sum_erase_add (Finset.univ : Finset V)
        (fun j => (v j)^2) (Finset.mem_univ i)
      rw [hv,one_pow] at hsplit
      have hh : (∑ j ∈ Finset.univ.erase i,(v j)^2) =
          (∑ j ∈ Finset.univ.erase i,(r j)^2)/a^2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        simp [v,(Finset.mem_erase.mp hj).1,div_pow]
      rw [hh] at hsplit
      linarith only [hsplit]
    have htr : R.trace ≤ B := by
      change (a • Matrix.vecMulVec v v).trace ≤ B
      rw [Matrix.trace_smul,smul_eq_mul,trace_vecMulVec,hsum]
      have hsq : (∑ j ∈ Finset.univ.erase i,(r j)^2) ≤ a^2 := by
        dsimp [a]
        nlinarith only [h]
      have hdiv := (div_le_iff₀ (by positivity : 0<a^2)).mpr
        (show (∑ j ∈ Finset.univ.erase i,(r j)^2) ≤ 1*a^2 by simpa using hsq)
      have hm := mul_le_mul_of_nonneg_left (add_le_add_left hdiv 1) ha.le
      dsimp [a] at hm ⊢
      linarith only [hm]
    let d : V → ℝ := fun j => if j=i then B-R.trace else 0
    let X : Matrix V V ℝ := R+Matrix.diagonal d
    have hd : 0 ≤ d := by
      intro j
      by_cases he : j=i <;> simp [d,he,sub_nonneg.mpr htr]
    refine ⟨X,hR.add (Matrix.PosSemidef.diagonal hd),?_,?_⟩
    · change (R+Matrix.diagonal d).trace=B
      rw [Matrix.trace_add]
      simp [Matrix.trace,d]
    · intro j hj
      change (R+Matrix.diagonal d) i j=r j
      simp [R,v,Matrix.vecMulVec,Matrix.diagonal_apply,Ne.symm hj,hj]
      field_simp

/-- Every row in a weighted star box is completable iff the squared
envelope fits one quarter of the squared trace budget. -/
theorem star_box_completion_iff (i : V) (w : V → ℝ) (B : ℝ) (hB : 0<B)
    (hw : ∀ j, 0≤w j) :
    (∀ r : V → ℝ, (∀ j, j≠i → |r j|≤w j) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace=B ∧
        ∀ j, j≠i → X i j=r j) ↔
    (∑ j ∈ Finset.univ.erase i,(w j)^2) ≤ B^2/4 := by
  constructor
  · intro h
    exact (star_row_completion_iff i w B hB).mp
      (h w (fun j _ => by rw [abs_of_nonneg (hw j)]))
  · intro h r hr
    apply (star_row_completion_iff i r B hB).mpr
    refine le_trans ?_ h
    apply Finset.sum_le_sum
    intro j hj
    have hb := hr j (Finset.mem_erase.mp hj).1
    have hm := mul_le_mul hb hb (abs_nonneg _) (hw j)
    simpa [← pow_two, sq_abs] using hm

/-- A uniform star envelope over all noncentral vertices has the exact
squared radius condition, including the boundary. -/
theorem uniform_star_completion_iff (i : V) (δ : ℝ) (hδ : 0≤δ) :
    (∀ r : V → ℝ, (∀ j, j≠i → |r j|≤δ) →
      ∃ X : Matrix V V ℝ, X.PosSemidef ∧ X.trace=1 ∧
        ∀ j, j≠i → X i j=r j) ↔
    ((Fintype.card V-1 : ℕ) : ℝ)*δ^2 ≤ 1/4 := by
  rw [star_box_completion_iff i (fun _ => δ) 1 one_pos (fun _ => hδ)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

end ThetaSDP
