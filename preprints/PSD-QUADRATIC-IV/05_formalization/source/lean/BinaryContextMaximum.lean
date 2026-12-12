import OAI.Combinatorics.KMedianRecovery.Encoding.OptionEncode

/-! # Polynomial binary scans retaining one bounded candidate

The scanner evaluates a polynomial-time record for each item with a fixed
context. A selector that returns a record of at most the larger input length
keeps the whole iteration polynomially bounded. The selector's size condition
is an explicit arithmetic contract, not an optimization oracle.
-/

namespace UnifiedPSD.BinaryContextMaximum

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList

abbrev Word := List Bool

def operation (evaluate select : Word → Word) (x : Word) : Word :=
  select (pairBits (discardPrefix (discardPrefix x),
    evaluate (pairBits (extractPrefix x,extractPrefix (discardPrefix x)))))

noncomputable def operation_computes {evaluate select : Word → Word}
    (he : PolyComputes evaluate) (hs : PolyComputes select) :
    PolyComputes (operation evaluate select) := by
  have hc := extractPrefix_computes
  have hi := discardPrefix_computes.comp extractPrefix_computes
  have ha := discardPrefix_computes.comp discardPrefix_computes
  exact (ha.pair ((hc.pair hi).comp he)).comp hs

@[simp] theorem operation_pack (evaluate select : Word → Word) (ctx a w : Word) :
    Fold.operation (operation evaluate select) ctx a w =
      select (pairBits (a,evaluate (pairBits (ctx,w)))) := by
  simp only [Fold.operation,operation,extractPrefix_pairBits,discardPrefix_pairBits]

theorem fold_length {evaluate select : Word → Word}
    (hs : ∀ a b, (select (pairBits (a,b))).length ≤ max a.length b.length)
    (ctx a : Word) (ws : List Word) (B : ℕ)
    (ha : a.length ≤ B)
    (hw : ∀ w ∈ ws, (evaluate (pairBits (ctx,w))).length ≤ B) :
    (ws.foldl (Fold.operation (operation evaluate select) ctx) a).length ≤ B := by
  induction ws generalizing a with
  | nil => exact ha
  | cons w ws ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [operation_pack]
      exact (hs _ _).trans (max_le ha (hw w (by simp)))
    · intro v hv
      exact hw v (List.mem_cons_of_mem w hv)

noncomputable def width {evaluate : Word → Word} (he : PolyComputes evaluate) :
    Polynomial ℕ :=
  Polynomial.X + he.lengthPolynomial.comp (3*(Polynomial.X+1))

noncomputable def run {evaluate : Word → Word} (he : PolyComputes evaluate)
    (select : Word → Word) : Word → Word :=
  Fold.run (operation evaluate select) (width he)

noncomputable def run_computes {evaluate select : Word → Word}
    (he : PolyComputes evaluate) (hs : PolyComputes select) :
    PolyComputes (run he select) :=
  Fold.run_computes (operation_computes he hs) (width he)

theorem run_spec {evaluate select : Word → Word}
    (he : PolyComputes evaluate)
    (hs : ∀ a b, (select (pairBits (a,b))).length ≤ max a.length b.length)
    (ctx a : Word) (ws : List Word) :
    run he select (Fold.pack (encode ws) ctx a) =
      ws.foldl (Fold.operation (operation evaluate select) ctx) a := by
  let B := a.length + he.lengthPolynomial.eval (2*ctx.length+(encode ws).length+1)
  apply Fold.run_encode _ _ _ _ _ B
  · intro k
    apply fold_length hs ctx a (ws.take k) B (by dsimp [B]; omega)
    intro w hw
    have hmem : w ∈ ws := List.mem_of_mem_take hw
    have hl := length_member_le_encode hmem
    have heval := he.length_bound (pairBits (ctx,w))
    rw [pairBits_length] at heval
    have hm := polynomial_monotone he.lengthPolynomial
      (show 2*ctx.length+1+w.length ≤ 2*ctx.length+(encode ws).length+1 by omega)
    dsimp only at hm
    exact (heval.trans hm).trans (by dsimp [B]; omega)
  · have hp : 2*ctx.length+(encode ws).length+1 ≤
        3*((Fold.pack (encode ws) ctx a).length+1) := by
      rw [Fold.length_pack]
      omega
    have hm := polynomial_monotone he.lengthPolynomial hp
    simp only [width,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_comp,
      Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one]
    dsimp only [B] at *
    rw [Fold.length_pack]
    rw [Fold.length_pack] at hm
    omega

end UnifiedPSD.BinaryContextMaximum
