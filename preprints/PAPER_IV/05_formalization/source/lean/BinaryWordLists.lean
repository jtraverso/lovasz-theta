import OAI.Combinatorics.KMedianRecovery.Encoding.OptionEncode

/-! # Binary concatenation and contextual flat-map of encoded word lists -/

namespace UnifiedPSD.BinaryWordLists

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList

abbrev Word := List Bool

theorem encode_append (xs ys : List Word) : encode (xs ++ ys) = encode xs ++ encode ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,encode,cons,ih,pairBits,List.append_assoc]

def appendOp (x : Word) : Word :=
  discardPrefix (discardPrefix x) ++ extractPrefix (discardPrefix x)

noncomputable def appendOp_computes : PolyComputes appendOp :=
  (discardPrefix_computes.comp discardPrefix_computes).append
    (discardPrefix_computes.comp extractPrefix_computes)

theorem fold_append (ctx a : Word) (ws : List Word) :
    ws.foldl (Fold.operation appendOp ctx) a = a ++ ws.flatten := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons,Fold.operation,appendOp,discardPrefix_pairBits,
      extractPrefix_pairBits,ih,List.flatten_cons,List.append_assoc]

noncomputable def flatten (x : Word) : Word :=
  Fold.run appendOp (3*Polynomial.X+3) (Fold.pack x [] [])

noncomputable def flatten_computes : PolyComputes flatten :=
  (Fold.pack_computes id_computes (const_computes []) (const_computes [])).comp
    (Fold.run_computes appendOp_computes (3*Polynomial.X+3))

theorem flatten_encode (ws : List Word) : flatten (encode ws) = ws.flatten := by
  rw [flatten,Fold.run_encode appendOp (3*Polynomial.X+3) [] [] ws (encode ws).length]
  · simpa using fold_append [] [] ws
  · intro k
    rw [fold_append,List.nil_append,List.length_flatten]
    have hl := length_encode (ws.take k)
    have ht := length_encode_take ws k
    omega
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Fold.length_pack,List.length_nil]
    omega

theorem flatten_lists (xs : List (List Word)) :
    flatten (encode (xs.map encode)) = encode xs.flatten := by
  rw [flatten_encode]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.flatten_cons,ih,encode_append]

noncomputable def flatMapWith (f : Word → Word) : Word → Word :=
  flatten ∘ mapWith f

noncomputable def flatMapWith_computes {f : Word → Word} (hf : PolyComputes f) :
    PolyComputes (flatMapWith f) := (mapWith_computes hf).comp flatten_computes

theorem flatMapWith_encode (f : Word → Word) (ctx : Word) (ws : List Word)
    (g : Word → List Word) (h : ∀ w ∈ ws,f (pairBits (ctx,w)) = encode (g w)) :
    flatMapWith f (pairBits (ctx,encode ws)) = encode (ws.flatMap g) := by
  rw [flatMapWith,Function.comp_apply,mapWith_encode]
  have he : ws.map (fun w => f (pairBits (ctx,w))) = (ws.map g).map encode := by
    rw [List.map_map]
    exact List.map_congr_left h
  rw [he,flatten_lists]
  rfl

theorem flatMapWith_map {α β : Type*} (f : Word → Word) (ctx : Word)
    (xs : List α) (inputCode : α → Word) (outputCode : β → Word) (g : α → List β)
    (h : ∀ a ∈ xs,f (pairBits (ctx,inputCode a)) = encode ((g a).map outputCode)) :
    flatMapWith f (pairBits (ctx,encode (xs.map inputCode))) =
      encode ((xs.flatMap g).map outputCode) := by
  rw [flatMapWith,Function.comp_apply,mapWith_encode,List.map_map]
  have he : xs.map (fun a => f (pairBits (ctx,inputCode a))) =
      (xs.map (fun a => (g a).map outputCode)).map encode := by
    rw [List.map_map]
    exact List.map_congr_left h
  dsimp only [Function.comp_def]
  rw [he,flatten_lists]
  congr 1
  rw [List.map_flatMap]
  rfl

end UnifiedPSD.BinaryWordLists
