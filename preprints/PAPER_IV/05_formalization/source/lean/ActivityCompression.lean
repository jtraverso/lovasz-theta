import GraphPairCapacity
import Mathlib.Data.Finset.Card

/-! # Affine compression of matching generating functions

Activities weighted by their positive marginals can be moved between
conflicting edges. This preserves their total and removes a positive
coordinate without reducing the generating function. Iteration reaches a
matching support for the same fixed probability law.
-/

open scoped BigOperators

namespace UnifiedPSD.ActivityCompression

noncomputable section

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]

def positiveSupport (b : E → ℝ) : Finset E := Finset.univ.filter (fun e => 0 < b e)

def merge (b : E → ℝ) (e f : E) : E → ℝ :=
  fun i => if i = e then b e + b f else if i = f then 0 else b i

omit [Fintype E] in
theorem merge_nonneg (b : E → ℝ) (hb : ∀ i, 0 ≤ b i) (e f : E) :
    ∀ i, 0 ≤ merge b e f i := by
  intro i
  unfold merge
  split_ifs
  · exact add_nonneg (hb e) (hb f)
  · exact le_rfl
  · exact hb i

theorem merge_sum (b : E → ℝ) {e f : E} (hef : e ≠ f) :
    (∑ i, merge b e f i) = ∑ i, b i := by
  have he (i : E) : merge b e f i =
      b i + (if i = e then b f else 0) - (if i = f then b f else 0) := by
    by_cases hie : i = e <;> by_cases hif : i = f <;> simp_all [merge]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

theorem merge_support (b : E → ℝ) {e f : E} (hef : e ≠ f)
    (he : 0 < b e) (hf : 0 < b f) :
    positiveSupport (merge b e f) = (positiveSupport b).erase f := by
  ext i
  simp only [positiveSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hie : i = e
  · subst i
    simp [merge, hef, he, add_pos he hf]
  · by_cases hif : i = f
    · subst i
      simp [merge, hie]
    · simp [merge, hie, hif]

def generating (w : Ω → ℝ) (states : Ω → Finset E) (p b : E → ℝ) : ℝ :=
  ∑ ω, w ω * ∏ i ∈ states ω, (1 + b i / p i)

omit [Fintype E] in
theorem product_merge_identity (s : Finset E) (p b : E → ℝ) {e f : E}
    (hef : e ≠ f) (hconf : ¬ (e ∈ s ∧ f ∈ s)) :
    b e * (∏ i ∈ s, (1 + merge b e f i / p i)) +
      b f * (∏ i ∈ s, (1 + merge b f e i / p i)) =
      (b e + b f) * ∏ i ∈ s, (1 + b i / p i) := by
  by_cases he : e ∈ s
  · have hf : f ∉ s := fun hf => hconf ⟨he, hf⟩
    have hrest₁ : (∏ i ∈ s.erase e, (1 + merge b e f i / p i)) =
        ∏ i ∈ s.erase e, (1 + b i / p i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hie := (Finset.mem_erase.mp hi).1
      have hif : i ≠ f := by intro h; subst i; exact hf (Finset.mem_of_mem_erase hi)
      simp [merge, hie, hif]
    have hrest₂ : (∏ i ∈ s.erase e, (1 + merge b f e i / p i)) =
        ∏ i ∈ s.erase e, (1 + b i / p i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hie := (Finset.mem_erase.mp hi).1
      have hif : i ≠ f := by intro h; subst i; exact hf (Finset.mem_of_mem_erase hi)
      simp [merge, hie, hif]
    rw [← Finset.mul_prod_erase s _ he, ← Finset.mul_prod_erase s _ he,
      ← Finset.mul_prod_erase s _ he, hrest₁, hrest₂]
    simp only [merge, ite_true, ite_eq_right hef]
    ring
  · by_cases hf : f ∈ s
    · have hh := product_merge_identity s p b (e := f) (f := e) (Ne.symm hef)
        (fun h => hconf ⟨h.2, h.1⟩)
      simpa only [add_comm, add_left_comm, add_assoc] using hh
    · have hrest (a c : E) (ha : a ∉ s) (hc : c ∉ s) :
          (∏ i ∈ s, (1 + merge b a c i / p i)) = ∏ i ∈ s, (1 + b i / p i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hia : i ≠ a := by intro h; subst i; exact ha hi
        have hic : i ≠ c := by intro h; subst i; exact hc hi
        simp [merge, hia, hic]
      rw [hrest e f he hf, hrest f e hf he]
      ring
termination_by if e ∈ s then 0 else 1
decreasing_by simp_all

omit [Fintype E] in
theorem generating_merge_identity (w : Ω → ℝ) (states : Ω → Finset E)
    (p b : E → ℝ) {e f : E} (hef : e ≠ f)
    (hconf : ∀ ω, ¬ (e ∈ states ω ∧ f ∈ states ω)) :
    b e * generating w states p (merge b e f) +
      b f * generating w states p (merge b f e) =
      (b e + b f) * generating w states p b := by
  unfold generating
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  have hh := product_merge_identity (states ω) p b hef (hconf ω)
  calc
    _ = w ω * (b e * (∏ i ∈ states ω, (1 + merge b e f i / p i)) +
        b f * (∏ i ∈ states ω, (1 + merge b f e i / p i))) := by ring
    _ = _ := by rw [hh]; ring

omit [Fintype E] in
theorem exists_good_merge (w : Ω → ℝ) (states : Ω → Finset E) (p b : E → ℝ)
    {e f : E} (hef : e ≠ f) (he : 0 < b e) (hf : 0 < b f)
    (hconf : ∀ ω, ¬ (e ∈ states ω ∧ f ∈ states ω)) :
    generating w states p b ≤ generating w states p (merge b e f) ∨
      generating w states p b ≤ generating w states p (merge b f e) := by
  have hh := generating_merge_identity w states p b hef hconf
  by_contra h
  push Not at h
  have h₁ := mul_lt_mul_of_pos_left h.1 he
  have h₂ := mul_lt_mul_of_pos_left h.2 hf
  nlinarith

/-- Repeated affine compression terminates at a compatible activity support,
preserving total mass and increasing the same fixed generating function. -/
theorem exists_matching_compression (C : E → E → Prop) (w : Ω → ℝ)
    (states : Ω → Finset E) (hstates : ∀ ω, (states ω : Set E).Pairwise C)
    (p b : E → ℝ) (hb : ∀ e, 0 ≤ b e) :
    ∃ c : E → ℝ, (∀ e, 0 ≤ c e) ∧ (∑ e, c e) = ∑ e, b e ∧
      generating w states p b ≤ generating w states p c ∧
      (positiveSupport c : Set E).Pairwise C ∧ positiveSupport c ⊆ positiveSupport b := by
  have aux : ∀ n : ℕ, ∀ b : E → ℝ, (∀ e, 0 ≤ b e) → (positiveSupport b).card ≤ n →
      ∃ c : E → ℝ, (∀ e, 0 ≤ c e) ∧ (∑ e, c e) = ∑ e, b e ∧
        generating w states p b ≤ generating w states p c ∧
        (positiveSupport c : Set E).Pairwise C ∧ positiveSupport c ⊆ positiveSupport b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b hb hn
      by_cases hs : (positiveSupport b : Set E).Pairwise C
      · exact ⟨b, hb, rfl, le_rfl, hs, Finset.Subset.refl _⟩
      · simp only [Set.Pairwise] at hs
        push Not at hs
        obtain ⟨e, he, f, hf, hef, hcf⟩ := hs
        have hepos : 0 < b e := (Finset.mem_filter.mp he).2
        have hfpos : 0 < b f := (Finset.mem_filter.mp hf).2
        have hconf : ∀ ω, ¬ (e ∈ states ω ∧ f ∈ states ω) := by
          intro ω hh
          exact hcf (hstates ω hh.1 hh.2 hef)
        have hstep (a d : E) (had : a ≠ d) (ha : 0 < b a) (hd : 0 < b d)
            (hgood : generating w states p b ≤ generating w states p (merge b a d)) :
            ∃ c : E → ℝ, (∀ e, 0 ≤ c e) ∧ (∑ e, c e) = ∑ e, b e ∧
              generating w states p b ≤ generating w states p c ∧
              (positiveSupport c : Set E).Pairwise C ∧ positiveSupport c ⊆ positiveSupport b := by
          have hsupp := merge_support b had ha hd
          have hlt : (positiveSupport (merge b a d)).card < n := by
            rw [hsupp]
            exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem (by simp [positiveSupport, hd])) hn
          obtain ⟨c, hc, hmass, hgen, hcompat, hsub⟩ :=
            ih (positiveSupport (merge b a d)).card hlt (merge b a d) (merge_nonneg b hb a d) le_rfl
          refine ⟨c, hc, hmass.trans (merge_sum b had), hgood.trans hgen, hcompat, ?_⟩
          exact hsub.trans (by rw [hsupp]; exact Finset.erase_subset _ _)
        rcases exists_good_merge w states p b hef hepos hfpos hconf with hgood | hgood
        · exact hstep e f hef hepos hfpos hgood
        · exact hstep f e (Ne.symm hef) hfpos hepos hgood
  exact aux (positiveSupport b).card b hb le_rfl

/-- It suffices to test one fixed matching law on activities with matching
support. Compression preserves the prescribed marginal-weighted sum. -/
theorem poisson_of_matching_tests (C : E → E → Prop) (w : Ω → ℝ)
    (states : Ω → Finset E) (hstates : ∀ ω, (states ω : Set E).Pairwise C)
    (p : E → ℝ) (hp : ∀ e, 0 < p e)
    (htest : ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      (positiveSupport a : Set E).Pairwise C →
      (∑ ω, w ω * ∏ e ∈ states ω, (1 + a e)) ≤ Real.exp (∑ e, p e * a e)) :
    ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      (∑ ω, w ω * ∏ e ∈ states ω, (1 + a e)) ≤ Real.exp (∑ e, p e * a e) := by
  intro a ha
  let b : E → ℝ := fun e => p e * a e
  obtain ⟨c, hc, hmass, hgen, hcompat, _⟩ := exists_matching_compression C w states hstates p b
    (fun e => mul_nonneg (hp e).le (ha e))
  let d : E → ℝ := fun e => c e / p e
  have hd : ∀ e, 0 ≤ d e := fun e => div_nonneg (hc e) (hp e).le
  have hsupp : positiveSupport d = positiveSupport c := by
    ext e
    simp only [positiveSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact div_pos_iff_of_pos_right (hp e)
  have hdmatch : (positiveSupport d : Set E).Pairwise C := by rw [hsupp]; exact hcompat
  have htestd := htest d hd hdmatch
  have hpa (e : E) : b e / p e = a e := by
    exact mul_div_cancel_left₀ (a e) (hp e).ne'
  have hpd (e : E) : p e * d e = c e := by
    dsimp [d]
    field_simp [(hp e).ne']
  have hbudget : (∑ e, p e * d e) = ∑ e, p e * a e := by
    simp_rw [hpd]
    exact hmass
  have hstart : generating w states p b = ∑ ω, w ω * ∏ e ∈ states ω, (1 + a e) := by
    simp only [generating, hpa]
  change generating w states p c ≤ Real.exp (∑ e, p e * d e) at htestd
  rw [hbudget] at htestd
  rw [← hstart]
  exact hgen.trans htestd

end

end UnifiedPSD.ActivityCompression
