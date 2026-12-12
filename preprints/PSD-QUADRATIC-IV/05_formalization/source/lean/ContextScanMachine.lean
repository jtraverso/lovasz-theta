import FiniteScanMachine

/-! # Uniform FP scans with a fixed context and suffix access

The evaluator sees the fixed context and the current list suffix. This
supports a triangular pair scan: a row fixes its first coordinate and scans
the following coordinates, while an outer scan visits all possible rows.
-/

namespace UnifiedPSD.ContextScanMachine

open BeyondBethe Complexity

def step (evaluate select : List Bool → List Bool) (word : List Bool) : List Bool :=
  let ctx := machinePairFirst word
  let packed := machinePairSecond word
  let rest := machinePairFirst packed
  let best := machinePairSecond packed
  machineIfEmpty rest word
    (pair ctx (pair (machinePairSecond rest)
      (select (pair best (evaluate (pair ctx rest))))))

theorem step_mem_FP {evaluate select : List Bool → List Bool}
    (he : evaluate ∈ FP) (hs : select ∈ FP) : step evaluate select ∈ FP := by
  have hrest := machineCompose_mem_FP machinePairSecond_mem_FP machinePairFirst_mem_FP
  have hbest := machineCompose_mem_FP machinePairSecond_mem_FP machinePairSecond_mem_FP
  have htail := machineCompose_mem_FP hrest machinePairSecond_mem_FP
  have hevalInput := machinePair_mem_FP machinePairFirst_mem_FP hrest
  have heval := machineCompose_mem_FP hevalInput he
  have hselectInput := machinePair_mem_FP hbest heval
  have hselect := machineCompose_mem_FP hselectInput hs
  have hinner := machinePair_mem_FP htail hselect
  have hnext := machinePair_mem_FP machinePairFirst_mem_FP hinner
  have h := machineIfEmpty_mem_FP hrest id_mem_FP hnext
  exact h

theorem step_pair (evaluate select : List Bool → List Bool)
    (ctx rest best : List Bool) :
    step evaluate select (pair ctx (pair rest best)) =
      if rest = [] then pair ctx (pair rest best) else
        pair ctx (pair (machinePairSecond rest) (select (pair best (evaluate (pair ctx rest))))) := by
  cases rest <;> simp [step]

def initial (word : List Bool) : List Bool :=
  pair (machinePairFirst word) (pair (machinePairSecond word) [])

def scan (evaluate select : List Bool → List Bool) (word : List Bool) : List Bool :=
  machinePairSecond (machinePairSecond
    ((step evaluate select)^[word.length] (initial word)))

theorem initial_mem_FP : initial ∈ FP := by
  have hinner := machinePair_mem_FP machinePairSecond_mem_FP (machineConst_mem_FP [])
  have h := machinePair_mem_FP machinePairFirst_mem_FP hinner
  exact h

theorem scan_mem_FP {evaluate select : List Bool → List Bool}
    (he : evaluate ∈ FP) (hs : select ∈ FP)
    (hselect : ∀ a b, (select (pair a b)).length ≤ max a.length b.length) :
    scan evaluate select ∈ FP := by
  obtain ⟨p, hp⟩ := Cobham.output_length_poly_of_mem_FP he
  let P : Polynomial ℕ := 4 * Polynomial.X + p.comp (3 * Polynomial.X + 2) + 4
  obtain ⟨width, hw, hwidth⟩ := Cobham.exists_exact_ruler P
  have hreachable : ∀ word k, ∃ rest best,
      (step evaluate select)^[k] (initial word) =
        pair (machinePairFirst word) (pair rest best) ∧
      rest.length ≤ word.length ∧ best.length ≤ p.eval (3 * word.length + 2) := by
    intro word k
    induction k with
    | zero => exact ⟨machinePairSecond word, [], rfl,
        machinePairSecond_length_le word, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨rest, best, hstate, hrest, hbest⟩ := ih
      rw [Function.iterate_succ_apply', hstate, step_pair]
      by_cases hnil : rest = []
      · rw [ite_eq_left hnil]
        exact ⟨rest, best, rfl, hrest, hbest⟩
      · rw [ite_eq_right hnil]
        refine ⟨machinePairSecond rest,
          select (pair best (evaluate (pair (machinePairFirst word) rest))), rfl,
          (machinePairSecond_length_le rest).trans hrest, ?_⟩
        apply (hselect _ _).trans
        apply max_le hbest
        apply (hp _).trans
        apply polynomial_eval_mono_nat p
        rw [pair_length]
        have hctx := machinePairFirst_length_le word
        omega
  have hbound : ∀ word, ∀ k ≤ word.length,
      ((step evaluate select)^[k] (initial word)).length ≤ (width word).length := by
    intro word k _
    obtain ⟨rest, best, hstate, hrest, hbest⟩ := hreachable word k
    rw [hstate, hwidth]
    simp only [pair_length, P, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_comp]
    have hctx := machinePairFirst_length_le word
    omega
  have hloop := Cobham.iterate_mem_FP (step_mem_FP he hs) initial_mem_FP id_mem_FP hw hbound
  have hproject := machineCompose_mem_FP machinePairSecond_mem_FP machinePairSecond_mem_FP
  have h := machineCompose_mem_FP hloop hproject
  exact h

def fold (evaluate select : List Bool → List Bool) (ctx : List Bool) :
    List (List Bool) → List Bool → List Bool
  | [], best => best
  | item :: rest, best => fold evaluate select ctx rest
      (select (pair best (evaluate (pair ctx (binaryListCode id (item :: rest))))))

theorem step_empty_iterate (evaluate select : List Bool → List Bool)
    (ctx best : List Bool) (k : ℕ) :
    (step evaluate select)^[k] (pair ctx (pair [] best)) = pair ctx (pair [] best) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_pair]; simp

theorem step_iterate_list (evaluate select : List Bool → List Bool)
    (ctx : List Bool) (items : List (List Bool)) (best : List Bool)
    (k : ℕ) (hk : items.length ≤ k) :
    (step evaluate select)^[k] (pair ctx (pair (binaryListCode id items) best)) =
      pair ctx (pair [] (fold evaluate select ctx items best)) := by
  induction items generalizing k best with
  | nil => exact step_empty_iterate evaluate select ctx best k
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
        simp only [machinePairSecond_pair, fold]
        exact ih _ _ (by simpa using Nat.le_of_succ_le_succ hk)

theorem scan_spec (evaluate select : List Bool → List Bool)
    (ctx : List Bool) (items : List (List Bool)) :
    scan evaluate select (pair ctx (binaryListCode id items)) =
      fold evaluate select ctx items [] := by
  have hk : items.length ≤ (pair ctx (binaryListCode id items)).length := by
    have h := FiniteScanMachine.list_length_le_code items
    rw [pair_length]
    omega
  rw [scan]
  simp only [initial, machinePairFirst_pair, machinePairSecond_pair]
  rw [step_iterate_list evaluate select ctx items [] _ hk]
  simp

end UnifiedPSD.ContextScanMachine
