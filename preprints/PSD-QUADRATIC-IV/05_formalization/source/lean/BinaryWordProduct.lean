import BinaryWordLists

/-! # The Cartesian product of two encoded word lists -/

namespace UnifiedPSD.BinaryWordProduct

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList

abbrev Word := List Bool
attribute [local irreducible] WordList.mapWith BinaryWordLists.flatMapWith

def item (x : Word) : Word := pairBits (discardPrefix (extractPrefix x),discardPrefix x)
noncomputable def item_computes : PolyComputes item :=
  (extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes

noncomputable def row (x : Word) : Word := mapWith item (pairBits (x,extractPrefix x))
noncomputable def row_computes : PolyComputes row :=
  (id_computes.pair extractPrefix_computes).comp (mapWith_computes item_computes)

theorem row_input (x : Word) (ys : List Word) :
    row (pairBits (encode ys,x)) = encode (ys.map (fun y => pairBits (x,y))) := by
  simp only [row,extractPrefix_pairBits,mapWith_encode,item,discardPrefix_pairBits]

noncomputable def run (x : Word) : Word :=
  BinaryWordLists.flatMapWith row (pairBits (discardPrefix x,extractPrefix x))
noncomputable def run_computes : PolyComputes run :=
  (discardPrefix_computes.pair extractPrefix_computes).comp
    (BinaryWordLists.flatMapWith_computes row_computes)

theorem run_input (xs ys : List Word) :
    run (pairBits (encode xs,encode ys)) =
      encode (xs.flatMap (fun x => ys.map (fun y => pairBits (x,y)))) := by
  rw [run,discardPrefix_pairBits,extractPrefix_pairBits]
  exact BinaryWordLists.flatMapWith_encode row (encode ys) xs
    (fun x => ys.map (fun y => pairBits (x,y))) (fun x _ => row_input x ys)

theorem run_map {α β : Type*} (xs : List α) (ys : List β)
    (left : α → Word) (right : β → Word) :
    run (pairBits (encode (xs.map left),encode (ys.map right))) =
      encode ((xs.flatMap (fun a => ys.map (fun b => (a,b)))).map
        (fun p => pairBits (left p.1,right p.2))) := by
  rw [run_input]
  congr 1
  simp only [List.flatMap_map,List.map_map,List.map_flatMap,Function.comp_def]

end UnifiedPSD.BinaryWordProduct
