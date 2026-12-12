import MaterializedScalingFlow
import BinaryOddMincut

/-! # Residual comparisons through the materialized odd-cut separator

The terminal-cut and odd-cut routines below return the original cuts together
with the number of residual predicates actually evaluated by their stored
path searches. Contractions cannot increase total capacity, so every recursive
node has a uniform capacity-bit budget. This counts concrete comparisons;
it does not yet assert FP for the complete serialized separator.
-/

namespace UnifiedPSD.MaterializedOddMincut

open Finset OAI.BinaryMatching UnitFlow CutAlgebra OddCutParity OddCutUncross
open OAI.BinaryMatching.TerminalMincut (Separates)
open MaterializedScalingFlow (StoredMatrix matrix freeze)
open scoped BigOperators

variable {n : ℕ}

def mass (c : Fin n → Fin n → ℕ) : ℕ := ∑ i, ∑ j, c i j

theorem entry_le_mass (c : Fin n → Fin n → ℕ) (i j : Fin n) : c i j ≤ mass c := by
  change c i j ≤ ∑ u, ∑ v, c u v
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun u => ∑ v, c u v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))

theorem mass_push_le (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n) :
    mass (push c f) ≤ mass c := push_total_le c f

theorem capacityBits_le_mass (c : Fin n → Fin n → ℕ) :
    BinaryCapacityScaling.capacityBits c ≤ (mass c).size := by
  apply Finset.sup_le
  intro p _
  exact Nat.size_le_size (entry_le_mass c p.1 p.2)

def terminalPairs (U : Finset (Fin n)) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter
    (fun az => decide (az.1 ∈ U ∧ az.2 ∈ U ∧ az.1 ≠ az.2))

theorem terminalPairs_length (U : Finset (Fin n)) : (terminalPairs U).length ≤ n * n := by
  calc
    _ ≤ ((List.finRange n).product (List.finRange n)).length := List.length_filter_le _ _
    _ = n * n := by
      change ((List.finRange n) ×ˢ (List.finRange n)).length = n * n
      rw [List.length_product, List.length_finRange]

private theorem sum_map_le {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := hf x (by simp)
      have ht := ih (fun y hy => hf y (by simp [hy]))
      calc
        f x + (xs.map f).sum ≤ B + xs.length * B := Nat.add_le_add hx ht
        _ = (xs.length + 1) * B := by ring

def terminalCut (c : StoredMatrix ℕ n) (U : Finset (Fin n)) : Finset (Fin n) × ℕ :=
  let cuts := (terminalPairs U).map (fun az => MaterializedScalingFlow.minCut c az.1 az.2)
  (((cuts.map Prod.fst).argmin (cutCapacity (matrix c))).getD ∅,
    (cuts.map Prod.snd).sum)

@[simp] theorem terminalCut_fst (c : StoredMatrix ℕ n) (U : Finset (Fin n)) :
    (terminalCut c U).1 = BinaryTerminalMincut.terminalCut (matrix c) U := by
  simp [terminalCut, terminalPairs, BinaryTerminalMincut.terminalCut,
    BinaryTerminalMincut.pairCuts, BinaryTerminalMincut.mincut, List.map_map, Function.comp_def]

def nodeBudget (n M : ℕ) : ℕ := n * n * (M.size * n ^ 5 + n ^ 3)

theorem terminalCut_calls (c : StoredMatrix ℕ n) (U : Finset (Fin n))
    (M : ℕ) (hM : mass (matrix c) ≤ M) : (terminalCut c U).2 ≤ nodeBudget n M := by
  have hb : BinaryCapacityScaling.capacityBits (matrix c) ≤ M.size :=
    (capacityBits_le_mass _).trans (Nat.size_le_size hM)
  simp only [terminalCut, List.map_map, Function.comp_def]
  calc
    _ ≤ (terminalPairs U).length * (M.size * n ^ 5 + n ^ 3) := by
      apply sum_map_le
      intro az _
      exact (MaterializedScalingFlow.minCut_calls c az.1 az.2).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) _)
    _ ≤ nodeBudget n M := Nat.mul_le_mul_right _ (terminalPairs_length U)

def recurse : ℕ → StoredMatrix ℕ n → Finset (Fin n) → Finset (Fin n) × ℕ
  | 0, _, _ => (∅, 0)
  | k + 1, c, U =>
      let A := terminalCut c U
      if OddSide U A.1 then A else
        match BinaryOddMincut.outside A.1, BinaryOddMincut.outside A.1ᶜ with
        | some r, some q =>
          let X := recurse k (freeze (push (matrix c) (contractMap A.1 r))) (A.1 ∩ U)
          let Y := recurse k (freeze (push (matrix c) (contractMap A.1ᶜ q))) (A.1ᶜ ∩ U)
          (BinaryOddMincut.cheaper (matrix c)
            (lift (contractMap A.1 r) X.1) (lift (contractMap A.1ᶜ q) Y.1), A.2 + X.2 + Y.2)
        | _, _ => (∅, A.2)

@[simp] theorem recurse_fst (fuel : ℕ) (c : StoredMatrix ℕ n) (U : Finset (Fin n)) :
    (recurse fuel c U).1 = BinaryOddMincut.recurse fuel (matrix c) U := by
  induction fuel generalizing c U with
  | zero => rfl
  | succ k ih =>
      simp only [recurse, BinaryOddMincut.recurse, terminalCut_fst]
      split
      · simp only [terminalCut_fst]
      · cases hr : BinaryOddMincut.outside (BinaryTerminalMincut.terminalCut (matrix c) U) <;>
          cases hq : BinaryOddMincut.outside (BinaryTerminalMincut.terminalCut (matrix c) U)ᶜ <;>
          simp only [ih, MaterializedScalingFlow.matrix_freeze]

/-- Uniform accounting through the real terminal-set partition tree. -/
theorem recurse_calls (fuel : ℕ) (c : StoredMatrix ℕ n) (U : Finset (Fin n))
    (he : Even U.card) (hU : 2 ≤ U.card) (hbound : U.card ≤ fuel)
    (M : ℕ) (hM : mass (matrix c) ≤ M) :
    (recurse fuel c U).2 ≤ (U.card - 1) * nodeBudget n M := by
  induction fuel generalizing c U with
  | zero => omega
  | succ k ih =>
      let A := (terminalCut c U).1
      have hsep : Separates U A := by
        rw [show A = BinaryTerminalMincut.terminalCut (matrix c) U from terminalCut_fst c U]
        exact (BinaryTerminalMincut.terminalCut_correct (matrix c) U hU).1
      have hnode := terminalCut_calls c U M hM
      by_cases hodd : OddSide U A
      · have hrun : recurse (k + 1) c U = terminalCut c U := by
          rw [recurse]
          change (if OddSide U A then terminalCut c U else _) = _
          exact ite_eq_left hodd
        rw [hrun]
        exact hnode.trans (le_mul_of_one_le_left (Nat.zero_le _) (by omega))
      · have heA : Even (A ∩ U).card := by
          simp only [OddSide, Nat.odd_iff] at hodd
          rw [Nat.even_iff]
          omega
        have heB := even_other U A he heA
        obtain ⟨hposA, hposB⟩ := separate_cards U A hsep
        have hpart := terminal_partition U A
        have htwoA : 2 ≤ (A ∩ U).card := by rw [Nat.even_iff] at heA; omega
        have htwoB : 2 ≤ (Aᶜ ∩ U).card := by rw [Nat.even_iff] at heB; omega
        have hboundA : (A ∩ U).card ≤ k := by omega
        have hboundB : (Aᶜ ∩ U).card ≤ k := by omega
        have hnonA : A.Nonempty := by
          obtain ⟨v, hv⟩ := card_pos.mp hposA
          exact ⟨v, (mem_inter.mp hv).1⟩
        have hnonB : Aᶜ.Nonempty := by
          obtain ⟨v, hv⟩ := card_pos.mp hposB
          exact ⟨v, (mem_inter.mp hv).1⟩
        obtain ⟨r, hr, _⟩ := BinaryOddMincut.outside_some A hnonB
        obtain ⟨q, hq, _⟩ := BinaryOddMincut.outside_some Aᶜ (by simpa using hnonA)
        have hx := ih (freeze (push (matrix c) (contractMap A r))) (A ∩ U)
          heA htwoA hboundA (by simpa using (mass_push_le (matrix c) (contractMap A r)).trans hM)
        have hy := ih (freeze (push (matrix c) (contractMap Aᶜ q))) (Aᶜ ∩ U)
          heB htwoB hboundB (by simpa using (mass_push_le (matrix c) (contractMap Aᶜ q)).trans hM)
        rw [recurse]
        change (if OddSide U A then terminalCut c U else _).2 ≤ _
        rw [ite_eq_right hodd, hr, hq]
        change (terminalCut c U).2 +
          (recurse k (freeze (push (matrix c) (contractMap A r))) (A ∩ U)).2 +
          (recurse k (freeze (push (matrix c) (contractMap Aᶜ q))) (Aᶜ ∩ U)).2 ≤ _
        calc
          _ ≤ nodeBudget n M + ((A ∩ U).card - 1) * nodeBudget n M +
              ((Aᶜ ∩ U).card - 1) * nodeBudget n M := Nat.add_le_add (Nat.add_le_add hnode hx) hy
          _ = (1 + ((A ∩ U).card - 1) + ((Aᶜ ∩ U).card - 1)) * nodeBudget n M := by ring
          _ ≤ (U.card - 1) * nodeBudget n M := Nat.mul_le_mul_right _ (by omega)

def oddCut (c : StoredMatrix ℕ n) (U : Finset (Fin n)) : Finset (Fin n) × ℕ :=
  recurse U.card c U

@[simp] theorem oddCut_fst (c : StoredMatrix ℕ n) (U : Finset (Fin n)) :
    (oddCut c U).1 = BinaryOddMincut.oddCut (matrix c) U := recurse_fst _ c U

theorem oddCut_calls (c : StoredMatrix ℕ n) (U : Finset (Fin n))
    (he : Even U.card) (hU : 2 ≤ U.card) :
    (oddCut c U).2 ≤ (U.card - 1) * n * n * ((mass (matrix c)).size * n ^ 5 + n ^ 3) := by
  simpa only [oddCut, nodeBudget, Nat.mul_assoc] using recurse_calls U.card c U he hU le_rfl
    (mass (matrix c)) le_rfl

end UnifiedPSD.MaterializedOddMincut
