import RationalScheduledDecomposition

namespace UnifiedPSD.RationalScheduledExamples

def path3 : SimpleGraph (Fin 3) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro u h; omega⟩

instance : DecidableRel path3.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def rows (A : Matrix (Fin 3) (Fin 3) ℚ) : List (List ℚ) :=
  List.ofFn (fun i => List.ofFn (A i))

def checks : IO Unit := do
  let Q : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 0; 1, 2, 1; 0, 1, 1]
  let result := (RationalScheduledDecomposition.runGraph path3 Q).map fun out =>
    (rows out.diagonal, rows (out.piece {0, 1}), rows (out.piece {1, 2}))
  let expected := some
    ([[0, 0, 0], [0, 0, 0], [0, 0, 0]],
      [[1, 1, 0], [1, 1, 0], [0, 0, 0]],
      [[0, 0, 0], [0, 1, 1], [0, 1, 1]])
  if result == expected then IO.println "PASS computed graph decomposition"
  else throw (IO.userError ("Unexpected computed decomposition: " ++ reprStr result))

#eval checks

end UnifiedPSD.RationalScheduledExamples
