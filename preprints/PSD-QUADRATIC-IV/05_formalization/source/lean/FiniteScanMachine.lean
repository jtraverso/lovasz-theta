import RationalExpressionMachine

/-! # A verified uniform polynomial-time scan over a binary list

The scanner evaluates one fixed FP program per list item and updates a
bounded selected record. Its state-size proof holds on malformed inputs too.
The conclusion is genuine multitape-Turing polynomial time through Cobham's
verified bounded-iteration machine.
-/

namespace UnifiedPSD.FiniteScanMachine

open BeyondBethe Complexity

def step (evaluate select : List Bool → List Bool) (word : List Bool) : List Bool :=
  let rest := machinePairFirst word
  let best := machinePairSecond word
  machineIfEmpty rest word
    (pair (machinePairSecond rest)
      (select (pair best (evaluate (machinePairFirst rest)))))

theorem step_mem_FP {evaluate select : List Bool → List Bool}
    (he : evaluate ∈ FP) (hs : select ∈ FP) : step evaluate select ∈ FP := by
  have htail := machineCompose_mem_FP machinePairFirst_mem_FP machinePairSecond_mem_FP
  have hitem := machineCompose_mem_FP machinePairFirst_mem_FP machinePairFirst_mem_FP
  have heval := machineCompose_mem_FP hitem he
  have hinput := machinePair_mem_FP machinePairSecond_mem_FP heval
  have hselect := machineCompose_mem_FP hinput hs
  have hnext := machinePair_mem_FP htail hselect
  have h := machineIfEmpty_mem_FP machinePairFirst_mem_FP id_mem_FP hnext
  exact h

theorem step_pair (evaluate select : List Bool → List Bool) (rest best : List Bool) :
    step evaluate select (pair rest best) =
      if rest = [] then pair rest best else
        pair (machinePairSecond rest)
          (select (pair best (evaluate (machinePairFirst rest)))) := by
  cases rest <;> simp [step]

def scan (evaluate select : List Bool → List Bool) (word : List Bool) : List Bool :=
  machinePairSecond ((step evaluate select)^[word.length] (pair word []))

/-- The selector need only choose a record no longer than its two arguments.
This is proved for a comparison selector, rather than assumed as a solver. -/
theorem scan_mem_FP {evaluate select : List Bool → List Bool}
    (he : evaluate ∈ FP) (hs : select ∈ FP)
    (hselect : ∀ a b, (select (pair a b)).length ≤ max a.length b.length) :
    scan evaluate select ∈ FP := by
  obtain ⟨p, hp⟩ := Cobham.output_length_poly_of_mem_FP he
  let P : Polynomial ℕ := 2 * Polynomial.X + p + 2
  obtain ⟨width, hw, hwidth⟩ := Cobham.exists_exact_ruler P
  have hreachable : ∀ word k, ∃ rest best,
      (step evaluate select)^[k] (pair word []) = pair rest best ∧
      rest.length ≤ word.length ∧ best.length ≤ p.eval word.length := by
    intro word k
    induction k with
    | zero => exact ⟨word, [], rfl, le_rfl, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨rest, best, hstate, hrest, hbest⟩ := ih
      rw [Function.iterate_succ_apply', hstate, step_pair]
      by_cases hnil : rest = []
      · rw [ite_eq_left hnil]
        exact ⟨rest, best, rfl, hrest, hbest⟩
      · rw [ite_eq_right hnil]
        refine ⟨machinePairSecond rest,
          select (pair best (evaluate (machinePairFirst rest))), rfl,
          (machinePairSecond_length_le rest).trans hrest, ?_⟩
        apply (hselect _ _).trans
        apply max_le hbest
        exact (hp _).trans (polynomial_eval_mono_nat p
          ((machinePairFirst_length_le rest).trans hrest))
  have hbound : ∀ word, ∀ k ≤ word.length,
      ((step evaluate select)^[k] (pair word [])).length ≤ (width word).length := by
    intro word k _
    obtain ⟨rest, best, hstate, hrest, hbest⟩ := hreachable word k
    rw [hstate, hwidth, pair_length]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega
  have hinit := machinePair_mem_FP id_mem_FP (machineConst_mem_FP [])
  have hloop := Cobham.iterate_mem_FP (step_mem_FP he hs) hinit id_mem_FP hw hbound
  have h := machineCompose_mem_FP hloop machinePairSecond_mem_FP
  exact h

def fold (evaluate select : List Bool → List Bool) :
    List (List Bool) → List Bool → List Bool
  | [], best => best
  | item :: rest, best => fold evaluate select rest (select (pair best (evaluate item)))

theorem step_empty_iterate (evaluate select : List Bool → List Bool)
    (best : List Bool) (k : ℕ) :
    (step evaluate select)^[k] (pair [] best) = pair [] best := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_pair]; simp

theorem step_iterate_list (evaluate select : List Bool → List Bool)
    (items : List (List Bool)) (best : List Bool) (k : ℕ) (hk : items.length ≤ k) :
    (step evaluate select)^[k] (pair (binaryListCode id items) best) =
      pair [] (fold evaluate select items best) := by
  induction items generalizing k best with
  | nil => exact step_empty_iterate evaluate select best k
  | cons item items ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have hne : pair item (binaryListCode id items) ≠ [] := by
          intro h
          have hlen := congrArg List.length h
          simp only [pair_length, List.length_nil] at hlen
          omega
        rw [Function.iterate_succ_apply, binaryListCode]
        simp only [id_eq]
        rw [step_pair, ite_eq_right hne]
        simp only [machinePairFirst_pair, machinePairSecond_pair, fold]
        exact ih _ _ (by simpa using Nat.le_of_succ_le_succ hk)

theorem list_length_le_code (items : List (List Bool)) :
    items.length ≤ (binaryListCode id items).length := by
  induction items with
  | nil => rfl
  | cons item items ih => simp only [List.length_cons, binaryListCode, pair_length]; omega

/-- The actual binary scan evaluates and selects every list item in order. -/
theorem scan_spec (evaluate select : List Bool → List Bool) (items : List (List Bool)) :
    scan evaluate select (binaryListCode id items) = fold evaluate select items [] := by
  rw [scan, step_iterate_list evaluate select items [] _ (list_length_le_code items)]
  simp

end UnifiedPSD.FiniteScanMachine
