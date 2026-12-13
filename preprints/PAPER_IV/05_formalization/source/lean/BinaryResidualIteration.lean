import BinaryResidualTable
import OAI.Combinatorics.KMedianRecovery.Recovery.Pack8

/-! # Complete binary-machine residual path search

The input consists of the encoded rational capacity and flow matrices and a
source vertex. Initialization, table assembly and all `n` search rounds are
realized by verified `PolyComputes` machines. The width bound follows from the
simple-path invariant of the actual search, so bounded-iteration truncation is
proved inactive on every valid search input.
-/

namespace UnifiedPSD.BinaryResidualIteration

open OAI.BinaryMatching OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryResidualTable

attribute [local irreducible] WordList.mapWith WordList.Indices.run WordList.Fold.run
  BoundedIteration.run BinaryResidualTable.run

variable {n : ℕ}

/-- Count list entries into a unary iteration ruler. -/
def countOp (x : Word) : Word := true :: discardPrefix (discardPrefix x)
noncomputable def countOp_computes : PolyComputes countOp :=
  (discardPrefix_computes.comp discardPrefix_computes).comp (prefix_computes true)

theorem count_fold (ws : List Word) (a ctx : Word) :
    ws.foldl (Fold.operation countOp ctx) a = List.replicate ws.length true ++ a := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
      simp only [List.foldl_cons, Fold.operation, countOp, discardPrefix_pairBits, ih,
        List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]

noncomputable def listRuler (x : Word) : Word :=
  Fold.run countOp (8 * Polynomial.X + 8) (Fold.pack x [] [])
noncomputable def listRuler_computes : PolyComputes listRuler :=
  (Fold.pack_computes id_computes (const_computes []) (const_computes [])).comp
    (Fold.run_computes countOp_computes (8 * Polynomial.X + 8))

theorem listRuler_encode (ws : List Word) :
    listRuler (WordList.encode ws) = List.replicate ws.length true := by
  unfold listRuler
  rw [Fold.run_encode countOp (8 * Polynomial.X + 8) [] [] ws ws.length]
  · simpa using count_fold ws [] []
  · intro k
    rw [count_fold]
    simp only [List.length_append, List.length_replicate, List.length_nil, Nat.add_zero,
      List.length_take]
    exact Nat.min_le_right _ _
  · have h := length_le_encode ws
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Fold.length_pack, List.length_nil]
    omega

def input (c b : Fin n → Fin n → ℚ) (a : Fin n) : Word :=
  pairBits (RationalMatrix.encode c, pairBits (RationalMatrix.encode b, vertexCode a))

def initialPath (x : Word) : Word :=
  if value (discardPrefix x) ≤ value (extractPrefix x) then
    if value (extractPrefix x) ≤ value (discardPrefix x) then
      true :: WordList.cons (extractPrefix x) [] else [] else []
noncomputable def initialPath_computes : PolyComputes initialPath := by
  have hs := (WordList.cons_computes extractPrefix_computes (const_computes [])).comp
    (prefix_computes true)
  have h := (NatOps.le discardPrefix_computes extractPrefix_computes).cond
    ((NatOps.le extractPrefix_computes discardPrefix_computes).cond hs (const_computes []))
    (const_computes [])
  unfold initialPath
  simpa only [Function.comp_def, decide_eq_true_eq] using h

theorem initialPath_pair (a v : Fin n) :
    initialPath (pairBits (vertexCode a, vertexCode v)) = pathCode (ResidualSearch.initial a v) := by
  simp only [initialPath, vertexCode, extractPrefix_pairBits, discardPrefix_pairBits, value_bits,
    ResidualSearch.initial]
  by_cases hv : v = a
  · subst v
    simp [pathCode, Find.optionEncode, WordList.encode, vertexCode]
  · have hv' : v.val ≠ a.val := fun h => hv (Fin.ext h)
    simp only [hv, ite_false, pathCode, Option.map_none, Find.optionEncode]
    split_ifs <;> first | rfl | omega

noncomputable def initialTable (x : Word) : Word :=
  mapWith initialPath (pairBits (paths x, Indices.run (capacity x)))
noncomputable def initialTable_computes : PolyComputes initialTable :=
  (paths_computes.pair (capacity_computes.comp Indices.run_computes)).comp
    (mapWith_computes initialPath_computes)

theorem initialTable_input (c b : Fin n → Fin n → ℚ) (a : Fin n) :
    initialTable (input c b a) = tableCode (ResidualSearch.initial a) := by
  simp only [initialTable, input, paths, capacity, Function.comp_apply,
    extractPrefix_pairBits, discardPrefix_pairBits, RationalMatrix.encode, indices_ofFn, mapWith_ofFn]
  change WordList.encode (List.ofFn (fun v : Fin n => initialPath (pairBits (vertexCode a, vertexCode v)))) = _
  simp only [initialPath_pair, tableCode]

noncomputable def initial (x : Word) : Word :=
  pairBits (capacity x, pairBits (flow x, initialTable x))
noncomputable def initial_computes : PolyComputes initial :=
  capacity_computes.pair (flow_computes.pair initialTable_computes)

theorem initial_input (c b : Fin n → Fin n → ℚ) (a : Fin n) :
    initial (input c b a) = pack c b (ResidualSearch.initial a) := by
  unfold initial
  rw [initialTable_input]
  simp only [input, capacity, flow, Function.comp_apply,
    extractPrefix_pairBits, discardPrefix_pairBits, pack]

noncomputable def ruler (x : Word) : Word := listRuler (capacity x)
noncomputable def ruler_computes : PolyComputes ruler := capacity_computes.comp listRuler_computes

theorem ruler_input (c b : Fin n → Fin n → ℚ) (a : Fin n) :
    ruler (input c b a) = List.replicate n true := by
  simp only [ruler, input, capacity, extractPrefix_pairBits, RationalMatrix.encode,
    listRuler_encode, List.length_ofFn]

theorem iterate_input (c b : Fin n → Fin n → ℚ) (a : Fin n) (k : ℕ) :
    BinaryResidualTable.run^[k] (initial (input c b a)) =
      pack c b (ResidualSearch.search (fun u v => b u v < c u v) a k) := by
  induction k with
  | zero => exact initial_input c b a
  | succ k ih => rw [Function.iterate_succ_apply', ih, run_pack]; rfl

theorem vertexCode_length (v : Fin n) : (vertexCode v).length ≤ n := by
  rw [vertexCode, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (v.isLt.trans (Nat.lt_two_pow_self (n := n)))

theorem pathCode_length (l : List (Fin n)) (hl : l.length ≤ n) :
    (pathCode (some l)).length ≤ n * (2 * n + 2) + 1 := by
  have h := WordList.encode_le_bound (l.map vertexCode) n (by
    intro w hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact vertexCode_length v)
  simp only [List.length_map] at h
  simp only [pathCode, Option.map_some, Find.optionEncode, List.length_cons]
  exact Nat.add_le_add_right (h.trans (Nat.mul_le_mul_right _ hl)) 1

theorem tableCode_search_length (c b : Fin n → Fin n → ℚ) (a : Fin n) (k : ℕ) :
    (tableCode (ResidualSearch.search (fun u v => b u v < c u v) a k)).length ≤
      n * (2 * (n * (2 * n + 2) + 1) + 2) := by
  unfold tableCode
  have h := WordList.encode_le_bound
    (List.ofFn (fun v => pathCode (ResidualSearch.search (fun u v => b u v < c u v) a k v)))
    (n * (2 * n + 2) + 1) (by
      intro w hw
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hw
      cases hp : ResidualSearch.search (fun u v => b u v < c u v) a k v with
      | none => exact Nat.zero_le _
      | some l =>
          apply pathCode_length
          simpa using (ResidualSearch.good_search (fun u v => b u v < c u v) a k).simple v l hp |>.length_le_card)
  simpa only [List.length_ofFn] using h

noncomputable def storagePoly : Polynomial ℕ := 100 * (Polynomial.X + 1) ^ 3

theorem state_length_bound (c b : Fin n → Fin n → ℚ) (a : Fin n) (k : ℕ) :
    (BinaryResidualTable.run^[k] (initial (input c b a))).length ≤
      storagePoly.eval (input c b a).length := by
  let L := (input c b a).length
  have hinput : 2 * (RationalMatrix.encode c).length + 2 * (RationalMatrix.encode b).length +
      (vertexCode a).length + 2 = L := by simp [L, input, pairBits_length]; omega
  have hn : n ≤ L := by
    have h := RationalMatrix.dimension_bound c
    omega
  have ht := tableCode_search_length c b a k
  have hmono : n * (2 * (n * (2 * n + 2) + 1) + 2) ≤
      L * (2 * (L * (2 * L + 2) + 1) + 2) := by gcongr
  rw [iterate_input]
  simp only [pack, pairBits_length, storagePoly, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 100 * (L + 1) ^ 3
  nlinarith [ht.trans hmono]

noncomputable def widthCounter : PolynomialCounter storagePoly := PolynomialCounter.choose storagePoly
noncomputable def prepared (x : Word) : Word :=
  pairBits (ruler x, pairBits (widthCounter.word x, initial x))
noncomputable def prepared_computes : PolyComputes prepared :=
  ruler_computes.pair (widthCounter.computes.pair initial_computes)
noncomputable def run : Word → Word := BoundedIteration.run BinaryResidualTable.run ∘ prepared
noncomputable def run_computes : PolyComputes run :=
  prepared_computes.comp (BoundedIteration.run_computes BinaryResidualTable.run_computes)

theorem run_input (c b : Fin n → Fin n → ℚ) (a : Fin n) :
    run (input c b a) = pack c b (ResidualSearch.search (fun u v => b u v < c u v) a n) := by
  simp only [run, Function.comp_apply, prepared]
  rw [BoundedIteration.run_eq]
  · rw [ruler_input, List.length_replicate, iterate_input]
  · intro j _
    rw [widthCounter.word_length]
    exact state_length_bound c b a j

end UnifiedPSD.BinaryResidualIteration
