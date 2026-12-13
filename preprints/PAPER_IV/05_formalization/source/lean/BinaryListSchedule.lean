import BinaryBlockEnumeration
import BinaryResidualIteration

/-! # Polynomial binary selection of a leaf and its parent

The list representation permits duplicate block masks. Selection scans
candidate masks and parent vertices; equality deletes all copies at once.
-/

namespace UnifiedPSD.BinaryListSchedule

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.BinaryArithmetic
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask

attribute [local irreducible] WordList.mapWith WordList.Find.run WordList.Lookup.run
  WordList.Indices.run RationalMatrix.getEntry WordList.Fold.run BoundedIteration.run

variable {n : ℕ}

def indicesCode (n : ℕ) : Word := WordList.encode (List.ofFn (fun v : Fin n => v.val.bits))
def masksCode (cs : List (Finset (Fin n))) : Word := WordList.encode (cs.map maskCode)
def stepCode (s : Finset (Fin n) × Fin n) : Word := pairBits (maskCode s.1,s.2.val.bits)
def stepsCode (os : List (Finset (Fin n) × Fin n)) : Word := WordList.encode (os.map stepCode)
def input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n)) : Word :=
  pairBits (indicesCode n,pairBits (masksCode cs,stepsCode os))

def indices : Word → Word := extractPrefix
def blocks : Word → Word := extractPrefix ∘ discardPrefix
def output : Word → Word := discardPrefix ∘ discardPrefix
noncomputable def indices_computes : PolyComputes indices := extractPrefix_computes
noncomputable def blocks_computes : PolyComputes blocks := discardPrefix_computes.comp extractPrefix_computes
noncomputable def output_computes : PolyComputes output := discardPrefix_computes.comp discardPrefix_computes

@[simp] theorem indices_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n)) :
    indices (input cs os) = indicesCode n := by simp only [indices,input,extractPrefix_pairBits]
@[simp] theorem blocks_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n)) :
    blocks (input cs os) = masksCode cs := by simp only [blocks,input,Function.comp_apply,
      extractPrefix_pairBits,discardPrefix_pairBits]
@[simp] theorem output_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n)) :
    output (input cs os) = stepsCode os := by simp only [output,input,Function.comp_apply,discardPrefix_pairBits]

/-- Parent query: `pair(pair(state, candidateBlock), parentVertex)`. -/
def parentState : Word → Word := extractPrefix ∘ extractPrefix
def parentBlock : Word → Word := discardPrefix ∘ extractPrefix
def parentVertex : Word → Word := discardPrefix
noncomputable def parentState_computes : PolyComputes parentState := extractPrefix_computes.comp extractPrefix_computes
noncomputable def parentBlock_computes : PolyComputes parentBlock := extractPrefix_computes.comp discardPrefix_computes
noncomputable def parentVertex_computes : PolyComputes parentVertex := discardPrefix_computes

/-- Other-block query: `pair(pair(parentQuery, vertex), otherBlock)`. -/
noncomputable def otherFlag (x : Word) : Bool :=
  !wordEq (pairBits (discardPrefix x,parentBlock (extractPrefix (extractPrefix x)))) &&
    member (pairBits (discardPrefix x,discardPrefix (extractPrefix x)))
noncomputable def otherFlag_computes : PolyComputes (fun x => [otherFlag x]) :=
  and_computes
    (not_computes ((discardPrefix_computes.pair
      ((extractPrefix_computes.comp extractPrefix_computes).comp parentBlock_computes)).comp
        wordEq_computes))
    ((discardPrefix_computes.pair (extractPrefix_computes.comp discardPrefix_computes)).comp
      member_computes)

@[simp] theorem otherFlag_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B C : Finset (Fin n)) (p v : Fin n) :
    otherFlag (pairBits (pairBits (pairBits (pairBits (input cs os,maskCode B),p.val.bits),v.val.bits),
      maskCode C)) = (decide (C ≠ B) && decide (v ∈ C)) := by
  simp only [otherFlag,parentBlock,Function.comp_apply,extractPrefix_pairBits,
    discardPrefix_pairBits,wordEq_pair,maskCode_eq_iff,member_maskCode,← decide_not]

noncomputable def other (x : Word) : Bool :=
  BinaryFiniteBool.any otherFlag
    (pairBits (x,blocks (parentState (extractPrefix x))))
noncomputable def other_computes : PolyComputes (fun x => [other x]) :=
  (id_computes.pair ((extractPrefix_computes.comp parentState_computes).comp blocks_computes)).comp
    (any_computes otherFlag_computes)

theorem other_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B : Finset (Fin n)) (p v : Fin n) :
    other (pairBits (pairBits (pairBits (input cs os,maskCode B),p.val.bits),v.val.bits)) = true ↔
      ∃ C ∈ cs, C ≠ B ∧ v ∈ C := by
  simp only [other,parentState,Function.comp_apply,extractPrefix_pairBits,blocks_input,
    masksCode,any_encode,List.any_eq_true,List.mem_map]
  constructor
  · rintro ⟨w,⟨C,hC,rfl⟩,hw⟩
    exact ⟨C,hC,by simpa only [otherFlag_input,Bool.and_eq_true,decide_eq_true_eq] using hw⟩
  · rintro ⟨C,hC,hneq,hv⟩
    refine ⟨maskCode C,⟨C,hC,rfl⟩,?_⟩
    simp only [otherFlag_input,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hneq,hv⟩

noncomputable def boundaryOK (x : Word) : Bool :=
  !(member (pairBits (parentBlock (extractPrefix x),discardPrefix x)) && other x) ||
    wordEq (pairBits (discardPrefix x,parentVertex (extractPrefix x)))
noncomputable def boundaryOK_computes : PolyComputes (fun x => [boundaryOK x]) :=
  or_computes
    (not_computes (and_computes
      (((extractPrefix_computes.comp parentBlock_computes).pair discardPrefix_computes).comp
        member_computes) other_computes))
    ((discardPrefix_computes.pair (extractPrefix_computes.comp parentVertex_computes)).comp
      wordEq_computes)

theorem boundaryOK_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B : Finset (Fin n)) (p v : Fin n) :
    boundaryOK (pairBits (pairBits (pairBits (input cs os,maskCode B),p.val.bits),v.val.bits)) = true ↔
      v ∈ BlockLeafElimination.boundary (ListBlockSchedule.family cs) B ∅ → v = p := by
  simp only [boundaryOK,parentBlock,parentVertex,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,member_maskCode,wordEq_pair,bits_eq_iff,
    Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not,
    decide_eq_true_eq,ListBlockSchedule.boundary_member]
  constructor
  · rintro ((hvB | hfalse) | heq) hboundary
    · exact (hvB hboundary.1).elim
    · have htrue := (other_input cs os B p v).mpr hboundary.2
      have hbad : (false : Bool) = true := hfalse.symm.trans htrue
      cases hbad
    · exact heq
  · intro h
    by_cases hvB : v ∈ B
    · by_cases ho : ∃ C ∈ cs, C ≠ B ∧ v ∈ C
      · exact Or.inr (h ⟨hvB,ho⟩)
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr
          (fun htrue => ho ((other_input cs os B p v).mp htrue))))
    · exact Or.inl (Or.inl hvB)

noncomputable def parentFlag (x : Word) : Bool :=
  member (pairBits (parentBlock x,parentVertex x)) &&
    BinaryFiniteBool.all boundaryOK (pairBits (x,indices (parentState x)))
noncomputable def parentFlag_computes : PolyComputes (fun x => [parentFlag x]) :=
  and_computes ((parentBlock_computes.pair parentVertex_computes).comp member_computes)
    ((id_computes.pair (parentState_computes.comp indices_computes)).comp
      (all_computes boundaryOK_computes))

theorem parentFlag_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B : Finset (Fin n)) (p : Fin n) :
    parentFlag (pairBits (pairBits (input cs os,maskCode B),p.val.bits)) =
      ListBlockSchedule.parentOK cs B p := by
  apply Bool.eq_iff_iff.mpr
  simp only [parentFlag,parentBlock,parentVertex,parentState,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,member_maskCode,indices_input,indicesCode,
    all_encode,List.all_eq_true,List.forall_mem_ofFn_iff,Bool.and_eq_true,
    decide_eq_true_eq,ListBlockSchedule.parentOK,boundaryOK_input,Finset.subset_iff,
    Finset.mem_singleton]

noncomputable def foundParent (x : Word) : Word :=
  Find.run parentFlag (pairBits (x,indices (extractPrefix x)))
noncomputable def foundParent_computes : PolyComputes foundParent :=
  (id_computes.pair (extractPrefix_computes.comp indices_computes)).comp
    (Find.run_computes parentFlag_computes)

theorem foundParent_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B : Finset (Fin n)) :
    foundParent (pairBits (input cs os,maskCode B)) =
      Find.optionEncode ((ListBlockSchedule.parent cs B).map (fun p => p.val.bits)) := by
  simp only [foundParent,extractPrefix_pairBits,indices_input,indicesCode,Find.run_encode]
  congr 1
  rw [List.ofFn_eq_map,List.find?_map]
  congr 1
  apply congrArg (fun f => (List.finRange n).find? f)
  funext p
  exact parentFlag_input cs os B p

noncomputable def leafFlag (x : Word) : Bool := decide (foundParent x ≠ [])
noncomputable def leafFlag_computes : PolyComputes (fun x => [leafFlag x]) := by
  simpa only [leafFlag,← decide_not] using
    not_computes (foundParent_computes.comp isEmpty_computes)

theorem leafFlag_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B : Finset (Fin n)) :
    leafFlag (pairBits (input cs os,maskCode B)) = (ListBlockSchedule.parent cs B).isSome := by
  rw [leafFlag,foundParent_input]
  cases ListBlockSchedule.parent cs B <;> simp [Find.optionEncode]

noncomputable def foundLeaf (x : Word) : Word := Find.run leafFlag (pairBits (x,blocks x))
noncomputable def foundLeaf_computes : PolyComputes foundLeaf :=
  (id_computes.pair blocks_computes).comp (Find.run_computes leafFlag_computes)

theorem foundLeaf_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n)) :
    foundLeaf (input cs os) = Find.optionEncode ((ListBlockSchedule.leaf cs).map maskCode) := by
  simp only [foundLeaf,blocks_input,masksCode,Find.run_encode,List.find?_map]
  congr 1
  congr 1
  apply congrArg (fun f => cs.find? f)
  funext B
  exact leafFlag_input cs os B

noncomputable def selectedParent (x : Word) : Word :=
  foundParent (pairBits (x,(foundLeaf x).tail))
noncomputable def selectedParent_computes : PolyComputes selectedParent :=
  (id_computes.pair (foundLeaf_computes.comp WordOperations.tail_computes)).comp foundParent_computes

noncomputable def selectedEntry (x : Word) : Word :=
  pairBits ((foundLeaf x).tail,(selectedParent x).tail)
noncomputable def selectedEntry_computes : PolyComputes selectedEntry :=
  (foundLeaf_computes.comp WordOperations.tail_computes).pair
    (selectedParent_computes.comp WordOperations.tail_computes)

noncomputable def emptyMask (x : Word) : Word :=
  mapWith (fun _ => [false]) (pairBits ([],indices x))
noncomputable def emptyMask_computes : PolyComputes emptyMask :=
  ((const_computes []).pair indices_computes).comp (mapWith_computes (const_computes [false]))

@[simp] theorem emptyMask_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n)) :
    emptyMask (input cs os) = maskCode (∅ : Finset (Fin n)) := by
  simp only [emptyMask,indices_input,indicesCode,mapWith_ofFn,maskCode,Finset.notMem_empty,decide_false]

noncomputable def eraseEntry (x : Word) : Word :=
  if wordEq (pairBits (discardPrefix x,(foundLeaf (extractPrefix x)).tail)) then
    emptyMask (extractPrefix x) else discardPrefix x
noncomputable def eraseEntry_computes : PolyComputes eraseEntry :=
  ((discardPrefix_computes.pair ((extractPrefix_computes.comp foundLeaf_computes).comp
    WordOperations.tail_computes)).comp wordEq_computes).cond
    (extractPrefix_computes.comp emptyMask_computes) discardPrefix_computes

@[simp] theorem eraseEntry_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B C : Finset (Fin n)) (hl : ListBlockSchedule.leaf cs = some B) :
    eraseEntry (pairBits (input cs os,maskCode C)) = maskCode (if C = B then ∅ else C) := by
  simp only [eraseEntry,extractPrefix_pairBits,discardPrefix_pairBits,foundLeaf_input,hl,
    Option.map_some,Find.optionEncode,List.tail_cons,wordEq_pair,maskCode_eq_iff,
    decide_eq_true_eq,emptyMask_input]
  split_ifs <;> rfl

noncomputable def newMasks (x : Word) : Word :=
  mapWith eraseEntry (pairBits (x,blocks x))
noncomputable def newMasks_computes : PolyComputes newMasks :=
  (id_computes.pair blocks_computes).comp (mapWith_computes eraseEntry_computes)

@[simp] theorem newMasks_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B : Finset (Fin n)) (hl : ListBlockSchedule.leaf cs = some B) :
    newMasks (input cs os) = masksCode (ListBlockSchedule.eraseCopies cs B) := by
  simp only [newMasks,blocks_input,masksCode,mapWith_encode,List.map_map,Function.comp_def,
    eraseEntry_input cs os B _ hl,ListBlockSchedule.eraseCopies]

@[simp] theorem selectedParent_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n))
    (B : Finset (Fin n)) (hl : ListBlockSchedule.leaf cs = some B) :
    selectedParent (input cs os) =
      Find.optionEncode ((ListBlockSchedule.parent cs B).map (fun p => p.val.bits)) := by
  simp only [selectedParent,foundLeaf_input,hl,Option.map_some,Find.optionEncode,List.tail_cons,
    foundParent_input]

noncomputable def step (x : Word) : Word :=
  if foundLeaf x = [] then x else pairBits (indices x,
    pairBits (newMasks x,WordList.cons (selectedEntry x) (output x)))
noncomputable def step_computes : PolyComputes step := by
  have h := (foundLeaf_computes.comp isEmpty_computes).cond id_computes
    (indices_computes.pair (newMasks_computes.pair
      (WordList.cons_computes selectedEntry_computes output_computes)))
  unfold step
  simpa only [Function.comp_def,decide_eq_true_eq,id_eq] using h

theorem step_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n)) :
    step (input cs os) = match ListBlockSchedule.next cs with
      | none => input cs os
      | some (B,p) => input (ListBlockSchedule.eraseCopies cs B) ((B,p)::os) := by
  cases hl : ListBlockSchedule.leaf cs with
  | none => simp only [step,foundLeaf_input,hl,Option.map_none,Find.optionEncode,ite_true,
      ListBlockSchedule.next,Option.bind_none]
  | some B =>
    have hpSome := List.find?_some hl
    cases hp : ListBlockSchedule.parent cs B with
    | none => simp only [hp,Option.isSome_none,Bool.false_eq_true] at hpSome
    | some p =>
      simp only [step,foundLeaf_input,hl,Option.map_some,Find.optionEncode,List.cons_ne_nil,
        ite_false,indices_input,newMasks_input cs os B hl,output_input,
        ListBlockSchedule.next,Option.bind_some,hp,Option.map_some,selectedEntry,
        selectedParent_input cs os B hl,List.tail_cons]
      rfl


/-- Iteration preserves every mask slot and accumulates the chosen steps in reverse. -/
theorem iterate_input (k : ℕ) (cs : List (Finset (Fin n)))
    (os : List (Finset (Fin n) × Fin n)) :
    step^[k] (input cs os) = input (ListBlockSchedule.remaining k cs)
      ((ListBlockSchedule.run k cs).reverse ++ os) := by
  induction k generalizing cs os with
  | zero => simp only [Function.iterate_zero_apply,ListBlockSchedule.remaining,
      ListBlockSchedule.run,List.reverse_nil,List.nil_append]
  | succ k ih =>
    rw [Function.iterate_succ_apply,step_input]
    cases hn : ListBlockSchedule.next cs with
    | none =>
      have hfix : ∀ j, step^[j] (input cs os) = input cs os := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => rw [Function.iterate_succ_apply',hj,step_input,hn]
      simp only [hn,ListBlockSchedule.remaining,ListBlockSchedule.run,List.reverse_nil,
        List.nil_append,hfix]
    | some bp =>
      rcases bp with ⟨B,p⟩
      rw [ih]
      simp only [ListBlockSchedule.remaining,ListBlockSchedule.run,hn,List.reverse_cons,
        List.append_assoc,List.singleton_append]

theorem masksCode_length (cs : List (Finset (Fin n))) :
    (masksCode cs).length = cs.length * (8*n+2) := by
  induction cs with
  | nil => simp [masksCode,WordList.encode]
  | cons C cs ih =>
    simp only [masksCode,List.map_cons,WordList.encode,WordList.length_cons,
      List.length_cons]
    change 2*(maskCode C).length+(masksCode cs).length+2 = _
    rw [maskCode_length,ih]
    ring

theorem stepCode_length (s : Finset (Fin n) × Fin n) :
    (stepCode s).length ≤ 9*n+1 := by
  have hv := BinaryResidualIteration.vertexCode_length s.2
  change (s.2.val.bits).length ≤ n at hv
  simp only [stepCode,pairBits_length,maskCode_length]
  omega

theorem stepsCode_length (os : List (Finset (Fin n) × Fin n)) :
    (stepsCode os).length ≤ os.length * (18*n+4) := by
  have h := WordList.encode_le_bound (os.map stepCode) (9*n+1) (by
    intro w hw
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hw
    exact stepCode_length s)
  simpa only [stepsCode,List.length_map,
    show 2*(9*n+1)+2=18*n+4 by omega] using h

noncomputable def storagePoly : Polynomial ℕ := 100*(Polynomial.X+1)^2

theorem state_length_bound (cs : List (Finset (Fin n))) (k : ℕ) (hk : k ≤ cs.length) :
    (step^[k] (input cs [])).length ≤ storagePoly.eval (input cs []).length := by
  let L := (input cs []).length
  have hbase : 2*(indicesCode n).length + 2*(masksCode cs).length+2 = L := by
    simp [L,input,stepsCode,WordList.encode,pairBits_length]
    omega
  have hn : n ≤ L := by
    have hi := WordList.length_le_encode (List.ofFn (fun v : Fin n => v.val.bits))
    change _ ≤ (indicesCode n).length at hi
    simp only [List.length_ofFn] at hi
    omega
  have hc : cs.length ≤ L := by
    have hh := WordList.length_le_encode (cs.map maskCode)
    change _ ≤ (masksCode cs).length at hh
    simp only [List.length_map] at hh
    omega
  have hs := stepsCode_length ((ListBlockSchedule.run k cs).reverse ++ [])
  have hl := ListBlockSchedule.run_length_le k cs
  simp only [List.length_append,List.length_reverse,List.length_nil,Nat.add_zero] at hs
  have hm : (masksCode (ListBlockSchedule.remaining k cs)).length = (masksCode cs).length := by
    simp only [masksCode_length,ListBlockSchedule.remaining_length]
  have hbound : (ListBlockSchedule.run k cs).length * (18*n+4) ≤ L*(18*L+4) := by
    exact Nat.mul_le_mul (hl.trans (hk.trans hc)) (by omega)
  have hstate : (step^[k] (input cs [])).length =
      L+(stepsCode ((ListBlockSchedule.run k cs).reverse ++ [])).length := by
    rw [iterate_input]
    simp only [input,pairBits_length,hm]
    omega
  rw [hstate]
  change _ ≤ storagePoly.eval L
  simp only [storagePoly,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  nlinarith [hs.trans hbound]

noncomputable def ruler (x : Word) : Word := BinaryResidualIteration.listRuler (blocks x)
noncomputable def ruler_computes : PolyComputes ruler :=
  blocks_computes.comp BinaryResidualIteration.listRuler_computes
noncomputable def widthCounter : PolynomialCounter storagePoly := PolynomialCounter.choose storagePoly
noncomputable def prepared (x : Word) : Word := pairBits (ruler x,pairBits (widthCounter.word x,x))
noncomputable def prepared_computes : PolyComputes prepared :=
  ruler_computes.pair (widthCounter.computes.pair id_computes)
noncomputable def iterated : Word → Word := BoundedIteration.run step ∘ prepared
noncomputable def iterated_computes : PolyComputes iterated :=
  prepared_computes.comp (BoundedIteration.run_computes step_computes)

@[simp] theorem ruler_input (cs : List (Finset (Fin n))) (os : List (Finset (Fin n) × Fin n)) :
    ruler (input cs os) = List.replicate cs.length true := by
  simp only [ruler,blocks_input,masksCode,BinaryResidualIteration.listRuler_encode,List.length_map]

theorem iterated_input (cs : List (Finset (Fin n))) :
    iterated (input cs []) = input (ListBlockSchedule.remaining cs.length cs)
      (ListBlockSchedule.run cs.length cs).reverse := by
  simp only [iterated,Function.comp_apply,prepared]
  rw [BoundedIteration.run_eq]
  · rw [ruler_input,List.length_replicate,iterate_input,List.append_nil]
  · intro k hk
    rw [widthCounter.word_length]
    apply state_length_bound
    simpa only [ruler_input,List.length_replicate] using hk

noncomputable def run (x : Word) : Word := WordList.reverse (output (iterated x))
noncomputable def run_computes : PolyComputes run :=
  (iterated_computes.comp output_computes).comp WordList.reverse_computes

theorem run_input (cs : List (Finset (Fin n))) :
    run (input cs []) = stepsCode (ListBlockSchedule.run cs.length cs) := by
  simp only [run,iterated_input,output_input,stepsCode,WordList.reverse_encode,
    ← List.map_reverse,List.reverse_reverse]

/-- Initialize a schedule from the polynomial n² list of canonical block candidates. -/
noncomputable def initial (x : Word) : Word :=
  pairBits (Indices.run (extractPrefix x),pairBits (BinaryBlockEnumeration.flat x,[]))
noncomputable def initial_computes : PolyComputes initial :=
  (extractPrefix_computes.comp Indices.run_computes).pair
    (BinaryBlockEnumeration.flat_computes.pair (const_computes []))

@[simp] theorem initial_input (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    initial (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S) =
      input (BinaryBlockEnumeration.candidateList G S) [] := by
  rw [initial,BinaryBlockEnumeration.flat_input]
  simp only [input,BinaryGraphMask.input,
    extractPrefix_pairBits,RationalMatrix.encode,indices_ofFn,indicesCode,masksCode,
    stepsCode,List.map_nil,WordList.encode]

noncomputable def runGraph : Word → Word := run ∘ initial
noncomputable def runGraph_computes : PolyComputes runGraph := initial_computes.comp run_computes

/-- The complete binary machine outputs the encoded steps of a genuine canonical-block schedule. -/
theorem runGraph_correct (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ∃ schedule : BlockAllocationDP.Schedule (FiniteBlockDecomposition.blocks G S),
      runGraph (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) S) =
        stepsCode (ListBlockSchedule.scheduleList schedule) := by
  have hf := BinaryBlockEnumeration.candidate_family G S
  rw [ComputableBlockEnumeration.computedBlocks_eq] at hf
  have hc : (ListBlockSchedule.family (BinaryBlockEnumeration.candidateList G S)).card ≤
      (BinaryBlockEnumeration.candidateList G S).length :=
    Finset.card_erase_le.trans (List.toFinset_card_le _)
  obtain ⟨schedule,hs⟩ := ListBlockSchedule.run_correct G S
    (BinaryBlockEnumeration.candidateList G S) (by rw [hf])
    (BinaryBlockEnumeration.candidateList G S).length hc
  let canonical : BlockAllocationDP.Schedule (FiniteBlockDecomposition.blocks G S) := hf ▸ schedule
  refine ⟨canonical,?_⟩
  rw [show ListBlockSchedule.scheduleList canonical = ListBlockSchedule.scheduleList schedule from
    ListBlockSchedule.scheduleList_cast _ _]
  rw [runGraph,Function.comp_apply,initial_input,run_input,hs]

end UnifiedPSD.BinaryListSchedule
