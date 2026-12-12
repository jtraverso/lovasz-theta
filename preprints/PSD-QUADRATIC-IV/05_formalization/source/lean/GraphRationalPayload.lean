import GraphAllocation
import GraphRationality

/-!
# Rational squared coordinates as the executable payload

`assembleSquares` and `firstOwner` execute over rational numbers and finite
vertex labels.  Real PSD matrices occur only in the realization theorem.
-/

open scoped BigOperators

namespace UnifiedPSD.GraphRationalPayload

open GraphAllocation GraphRationality GraphPoissonAllocation

variable {B V : Type*} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]

def assembleSquares (z : B → Matrix V V ℚ) (owner : V → Option B) : Matrix V V ℚ :=
  fun u v => if u = v then 1 else
    match owner u, owner v with
    | some b, some c => if b = c then z b u v else 0
    | _, _ => 0

theorem assembleSquares_realized (G : SimpleGraph V)
    (z : B → Matrix V V ℚ) (owner : V → Option B)
    (hz : ∀ b,∃ R : Matrix V V ℝ,SupportedCorrelation G R ∧
      ∀ u v,R u v ^ 2 = (z b u v : ℝ)) :
    ∃ R : Matrix V V ℝ,SupportedCorrelation G R ∧
      ∀ u v,R u v ^ 2 = (assembleSquares z owner u v : ℝ) := by
  classical
  choose R hR hsq using hz
  refine ⟨allocatedMatrix R owner,allocatedMatrix_supported G R hR owner,?_⟩
  intro u v
  by_cases huv : u = v
  · subst v
    simp [allocatedMatrix,assembleSquares]
  · cases hu : owner u <;> cases hv : owner v <;>
      simp [allocatedMatrix,assembleSquares,huv,hu,hv,hsq]
    split_ifs <;> simp_all

section Selection

variable [LinearOrder B]

/-- Choose the least selected block containing a vertex. This is a finite
search on the block labels, with no classical choice in the executable. -/
def firstOwner (s : B → Finset V) (v : V) : Option B :=
  let candidates := Finset.univ.filter (fun b => v ∈ s b)
  if h : candidates.Nonempty then some (candidates.min' h) else none

omit [Fintype V] in
theorem firstOwner_eq_some (s : B → Finset V)
    (hdisjoint : ∀ b c,b ≠ c → Disjoint (s b) (s c)) (v : V) (b : B) :
    firstOwner s v = some b ↔ v ∈ s b := by
  unfold firstOwner
  dsimp only
  split_ifs with h
  · have hm := (Finset.univ.filter (fun c => v ∈ s c)).min'_mem h
    have hv := (Finset.mem_filter.mp hm).2
    constructor
    · intro he
      have heq := Option.some.inj he
      simpa only [heq] using hv
    · intro hb
      congr 1
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjoint _ b hne) hv hb
  · constructor
    · simp
    · intro hb
      exact (h ⟨b,by simp [hb]⟩).elim

omit [Fintype V] [DecidableEq B] in
theorem firstOwner_eq_none (s : B → Finset V) (v : V) :
    firstOwner s v = none ↔ ∀ b,v ∉ s b := by
  unfold firstOwner
  dsimp only
  split_ifs with h
  · obtain ⟨b,hb⟩ := h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hb
    simp only [false_iff]
    exact fun hh => hh b hb
  · simp only [true_iff]
    intro b hb
    exact h ⟨b,by simp [hb]⟩

omit [Fintype V] in
/-- The computed owner joins the local rational edge vectors by addition;
disjoint selected vertex sets eliminate every cross term. -/
theorem assembleSquares_eq_sum (z : B → Matrix V V ℚ) (s : B → Finset V)
    (hdisjoint : ∀ b c,b ≠ c → Disjoint (s b) (s c))
    (hzero : ∀ b u v,u ≠ v → (u ∉ s b ∨ v ∉ s b) → z b u v = 0)
    (u v : V) (huv : u ≠ v) :
    assembleSquares z (firstOwner s) u v = ∑ b,z b u v := by
  cases hu : firstOwner s u with
  | none =>
    have hn := (firstOwner_eq_none s u).mp hu
    simp only [assembleSquares,huv,ite_false,hu]
    symm
    exact Finset.sum_eq_zero (fun b _ => hzero b u v huv (Or.inl (hn b)))
  | some b =>
    have hub := (firstOwner_eq_some s hdisjoint u b).mp hu
    have hz (c : B) (hcb : c ≠ b) : z c u v = 0 := by
      apply hzero c u v huv
      exact Or.inl (fun huc => Finset.disjoint_left.mp (hdisjoint c b hcb) huc hub)
    have hsum : (∑ c,z c u v) = z b u v :=
      Finset.sum_eq_single b (fun c _ hcb => hz c hcb)
        (fun hn => (hn (Finset.mem_univ b)).elim)
    rw [hsum]
    cases hv : firstOwner s v with
    | none =>
      have hvb := (firstOwner_eq_none s v).mp hv b
      simp [assembleSquares,huv,hu,hv,hzero b u v huv (Or.inr hvb)]
    | some c =>
      by_cases hbc : b = c
      · simp [assembleSquares,huv,hu,hv,hbc]
      · have hvc := (firstOwner_eq_some s hdisjoint v c).mp hv
        have hvb : v ∉ s b := fun hvb =>
          Finset.disjoint_left.mp (hdisjoint b c hbc) hvb hvc
        simp [assembleSquares,huv,hu,hv,hbc,hzero b u v huv (Or.inr hvb)]

def edgeScore {E : Type*} [Fintype E] (left right : E → V) (w : E → ℚ)
    (z : Matrix V V ℚ) : ℚ := ∑ e,w e * z (left e) (right e)

omit [Fintype V] in
/-- Signed objectives add exactly; positivity of the edge weights is not
an assumption of the payload composition. -/
theorem assembled_score {E : Type*} [Fintype E]
    (left right : E → V) (hdistinct : ∀ e,left e ≠ right e) (w : E → ℚ)
    (z : B → Matrix V V ℚ) (s : B → Finset V)
    (hdisjoint : ∀ b c,b ≠ c → Disjoint (s b) (s c))
    (hzero : ∀ b u v,u ≠ v → (u ∉ s b ∨ v ∉ s b) → z b u v = 0) :
    edgeScore left right w (assembleSquares z (firstOwner s)) =
      ∑ b,edgeScore left right w (z b) := by
  unfold edgeScore
  simp_rw [assembleSquares_eq_sum z s hdisjoint hzero _ _ (hdistinct _),Finset.mul_sum]
  exact Finset.sum_comm

end Selection

end UnifiedPSD.GraphRationalPayload
