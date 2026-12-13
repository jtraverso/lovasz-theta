import WeightedMatchingRecovery
import OptionalMatchingAlgorithm
import RationalMatchingCoordinates

/-! # Matching reconstruction in a fixed finite edge order

The edge list is supplied once. Each scan deletes the current edge or,
when it is forced, all incident edges. This is the same two-value-query
reconstruction argument as `WeightedMatchingRecovery`, with an order that
can be materialized directly by the binary coordinate enumerator.
-/

open scoped BigOperators
namespace UnifiedPSD.ListMatchingRecovery

open WeightedMatchingRecovery

variable {E : Type*} [LinearOrder E]
variable (C : E → E → Prop) [DecidableRel C]

def recover (value : Finset E → ℚ) : List E → Finset E → Finset E
  | [], _ => ∅
  | e :: es, A =>
    if e ∈ A then
      if value (A.erase e) = value A then recover value es (A.erase e)
      else insert e (recover value es (compatibleRemainder C A e))
    else recover value es A

def step (value : Finset E → ℚ) (s : Finset E × Finset E) (e : E) :
    Finset E × Finset E :=
  if e ∈ s.1 then
    if value (s.1.erase e) = value s.1 then (s.1.erase e,s.2)
    else (compatibleRemainder C s.1 e,insert e s.2)
  else s

def run (value : Finset E → ℚ) (es : List E) (A M : Finset E) : Finset E × Finset E :=
  es.foldl (step C value) (A,M)

theorem run_second (value : Finset E → ℚ) (es : List E) (A M : Finset E) :
    (run C value es A M).2 = M ∪ recover C value es A := by
  induction es generalizing A M with
  | nil => simp [run,recover]
  | cons e es ih =>
    by_cases he : e ∈ A
    · by_cases hv : value (A.erase e) = value A
      · simpa only [run,List.foldl_cons,step,he,ite_true,hv,recover] using ih (A.erase e) M
      · simp only [run,List.foldl_cons,step,he,ite_true,hv,ite_false]
        change (run C value es (compatibleRemainder C A e) (insert e M)).2 = _
        rw [ih]
        simp only [recover,he,ite_true,hv,ite_false]
        ext f
        simp only [Finset.mem_union,Finset.mem_insert]
        tauto
    · simpa only [run,List.foldl_cons,step,he,ite_false,recover] using ih A M

theorem tail_cover {es : List E} {A : Finset E} {e : E}
    (hcover : A ⊆ (e :: es).toFinset) (hne : e ∉ A) : A ⊆ es.toFinset := by
  intro f hf
  have hm := hcover hf
  simp only [List.toFinset_cons,Finset.mem_insert] at hm
  rcases hm with rfl | hm
  · exact (hne hf).elim
  · exact hm

theorem erase_cover {es : List E} {A : Finset E} {e : E}
    (hcover : A ⊆ (e :: es).toFinset) : A.erase e ⊆ es.toFinset :=
  tail_cover ((Finset.erase_subset _ _).trans hcover) (by simp)

theorem run_first_empty (value : Finset E → ℚ) (es : List E) (A M : Finset E)
    (hcover : A ⊆ es.toFinset) : (run C value es A M).1 = ∅ := by
  induction es generalizing A M with
  | nil =>
    have hA : A = ∅ := Finset.subset_empty.mp (by simpa using hcover)
    simp [run,hA]
  | cons e es ih =>
    by_cases he : e ∈ A
    · by_cases hv : value (A.erase e) = value A
      · simpa only [run,List.foldl_cons,step,he,ite_true,hv]
          using ih (A.erase e) M (erase_cover hcover)
      · simpa only [run,List.foldl_cons,step,he,ite_true,hv,ite_false]
          using ih (compatibleRemainder C A e) (insert e M)
            ((Finset.filter_subset _ _).trans (erase_cover hcover))
    · simpa only [run,List.foldl_cons,step,he,ite_false]
        using ih A M (tail_cover hcover he)

theorem recover_correct (hsym : ∀ e f, C e f → C f e)
    (w : E → ℚ) (value : Finset E → ℚ) (hv : ValueOracle C w value)
    (es : List E) (A : Finset E) (hcover : A ⊆ es.toFinset) :
    Feasible C A (recover C value es A) ∧ score w (recover C value es A) = value A := by
  induction es generalizing A with
  | nil =>
    have hA : A = ∅ := Finset.subset_empty.mp (by simpa using hcover)
    subst A
    simp only [recover,Feasible,score,Finset.sum_empty,value_empty C w value hv,
      Finset.empty_subset,Finset.coe_empty,Set.pairwise_empty, true_and]
  | cons e es ih =>
    by_cases he : e ∈ A
    · by_cases hsame : value (A.erase e) = value A
      · have hc := ih (A.erase e) (erase_cover hcover)
        simp only [recover,he,ite_true,hsame]
        exact ⟨feasible_mono C (Finset.erase_subset _ _) hc.1,hc.2.trans hsame⟩
      · have hc := ih (compatibleRemainder C A e)
          ((Finset.filter_subset _ _).trans (erase_cover hcover))
        have hnot : e ∉ recover C value es (compatibleRemainder C A e) := by
          intro hem
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hc.1.1 hem)).1).1 rfl
        simp only [recover,he,ite_true,hsame,ite_false]
        refine ⟨feasible_insert C hsym he hc.1,?_⟩
        change (∑ f ∈ insert e (recover C value es (compatibleRemainder C A e)),w f) = _
        rw [Finset.sum_insert hnot]
        change w e+score w (recover C value es (compatibleRemainder C A e)) = _
        rw [hc.2,forced_value C hsym w value hv he hsame]
    · simpa only [recover,he,ite_false] using ih A (tail_cover hcover he)

theorem run_correct (hsym : ∀ e f, C e f → C f e)
    (w : E → ℚ) (value : Finset E → ℚ) (hv : ValueOracle C w value)
    (es : List E) (A : Finset E) (hcover : A ⊆ es.toFinset) :
    (run C value es A ∅).1 = ∅ ∧
    Feasible C A (run C value es A ∅).2 ∧ score w (run C value es A ∅).2 = value A := by
  refine ⟨run_first_empty C value es A ∅ hcover,?_⟩
  rw [run_second]
  simpa only [Finset.empty_union] using recover_correct C hsym w value hv es A hcover

end UnifiedPSD.ListMatchingRecovery
