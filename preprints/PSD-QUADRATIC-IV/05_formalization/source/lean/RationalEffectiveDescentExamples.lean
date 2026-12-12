import RationalPivotTabulated

namespace UnifiedPSD.RationalEffectiveDescentExamples

open RationalPivotTabulated

private def rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : List (List ℚ) :=
  List.ofFn (fun i => List.ofFn (A i))

private def assertTrue (label : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ label) else throw (IO.userError label)

def checks : IO Unit := do
  assertTrue "empty system"
    (((solve (fun _ _ : Fin 0 => (0 : ℚ)) (fun _ => 0)).map List.ofFn) == some [])
  assertTrue "zero columns consistent"
    (((solve (fun (_ : Fin 1) (_ : Fin 0) => (0 : ℚ)) (fun _ => 0)).map List.ofFn) == some [])
  assertTrue "zero columns inconsistent"
    (((solve (fun (_ : Fin 1) (_ : Fin 0) => (0 : ℚ)) (fun _ => 1)).map List.ofFn) == none)
  assertTrue "singular consistent"
    (((solve (fun i _ : Fin 2 => if i = 0 then (1 : ℚ) else 2)
      (fun i : Fin 2 => if i = 0 then 3 else 6)).map List.ofFn) == some [3, 0])
  assertTrue "singular inconsistent"
    (((solve (fun i _ : Fin 2 => if i = 0 then (1 : ℚ) else 2)
      (fun i : Fin 2 => if i = 0 then 3 else 7)).map List.ofFn) == none)
  assertTrue "rectangular underdetermined"
    (((solve (fun (_ : Fin 1) (j : Fin 3) => (j.val + 1 : ℚ))
      (fun _ => 6)).map List.ofFn) == some [6, 0, 0])
  assertTrue "rectangular overdetermined"
    (((solve (fun (i : Fin 3) (_ : Fin 1) => (i.val + 1 : ℚ))
      (fun i => 2 * (i.val + 1 : ℚ))).map List.ofFn) == some [2])
  let Q : Matrix (Fin 3) (Fin 3) ℚ :=
    !![1, 1, 0; 1, 2, 1; 0, 1, 1]
  assertTrue "singular PSD cut"
    (((split Q 1 {0}).map (fun p => (rows p.1, rows p.2))) ==
      some ([[1, 1, 0], [1, 1, 0], [0, 0, 0]],
        [[0, 0, 0], [0, 1, 1], [0, 1, 1]]))

#eval checks

end UnifiedPSD.RationalEffectiveDescentExamples
