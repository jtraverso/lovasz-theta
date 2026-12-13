import BinaryAllocationReplay
import OAI.Combinatorics.KMedianRecovery.Encoding.Words

/-! # One binary allocation step from concrete local machine contracts

The selector and value evaluator are binary machines. Their graph-specific
implementations can be composed without changing the forward state layout.
-/

namespace UnifiedPSD.BinaryAllocationStep
open scoped BigOperators
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask MaterializedAllocationDriver ConstructiveAllocationDP

attribute [local irreducible] WordList.mapWith WordList.Lookup.run WordList.Indices.run
  BinaryRational.leWords

variable {n : ℕ}

def stepCode (step : Step (Fin n)) : Word := pairBits (maskCode step.1,step.2.val.bits)
def stateCode (state : ForwardState (Fin n)) : Word :=
  pairBits (RationalMatrix.rowEncode state.free,pairBits (RationalMatrix.rowEncode state.busy,
    WordList.encode (state.stack.map BinaryAllocationReplay.frameCode)))
def input (ctx : Word) (step : Step (Fin n)) (state : ForwardState (Fin n)) : Word :=
  pairBits (ctx,pairBits (stepCode step,stateCode state))

def contextWord : Word → Word := extractPrefix
def stepWord : Word → Word := extractPrefix ∘ discardPrefix
def stateWord : Word → Word := discardPrefix ∘ discardPrefix
def blockWord : Word → Word := extractPrefix ∘ stepWord
def parentWord : Word → Word := discardPrefix ∘ stepWord
def freeWord : Word → Word := extractPrefix ∘ stateWord
def busyWord : Word → Word := extractPrefix ∘ discardPrefix ∘ stateWord
def stackWord : Word → Word := discardPrefix ∘ discardPrefix ∘ stateWord

noncomputable def contextWord_computes : PolyComputes contextWord := extractPrefix_computes
noncomputable def stepWord_computes : PolyComputes stepWord := discardPrefix_computes.comp extractPrefix_computes
noncomputable def stateWord_computes : PolyComputes stateWord := discardPrefix_computes.comp discardPrefix_computes
noncomputable def blockWord_computes : PolyComputes blockWord := stepWord_computes.comp extractPrefix_computes
noncomputable def parentWord_computes : PolyComputes parentWord := stepWord_computes.comp discardPrefix_computes
noncomputable def freeWord_computes : PolyComputes freeWord := stateWord_computes.comp extractPrefix_computes
noncomputable def busyWord_computes : PolyComputes busyWord :=
  (stateWord_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def stackWord_computes : PolyComputes stackWord :=
  (stateWord_computes.comp discardPrefix_computes).comp discardPrefix_computes

def selectInput (t : Bool) (x : Word) : Word :=
  pairBits (contextWord x,pairBits (stepWord x,pairBits ([t],pairBits (freeWord x,busyWord x))))
noncomputable def selectInput_computes (t : Bool) : PolyComputes (selectInput t) :=
  contextWord_computes.pair (stepWord_computes.pair
    ((const_computes [t]).pair (freeWord_computes.pair busyWord_computes)))

def selectorInput (ctx : Word) (B : Finset (Fin n)) (p : Fin n) (t : Bool)
    (F0 F1 : Fin n → ℚ) : Word :=
  pairBits (ctx,pairBits (pairBits (maskCode B,p.val.bits),
    pairBits ([t],pairBits (RationalMatrix.rowEncode F0,RationalMatrix.rowEncode F1))))

def valueInput (ctx : Word) (B S : Finset (Fin n)) : Word :=
  pairBits (ctx,pairBits (maskCode B,maskCode S))

def selected (select : Word → Word) (t : Bool) : Word → Word := select ∘ selectInput t
noncomputable def selected_computes {select : Word → Word} (hs : PolyComputes select) (t : Bool) :
    PolyComputes (selected select t) := (selectInput_computes t).comp hs

noncomputable def entry (row index : Word → Word) (x : Word) : Word :=
  Lookup.run (pairBits (index x,row x))
noncomputable def entry_computes {row index : Word → Word}
    (hr : PolyComputes row) (hi : PolyComputes index) : PolyComputes (entry row index) :=
  (hi.pair hr).comp Lookup.run_computes

def queryContext : Word → Word := extractPrefix
def queryVertex : Word → Word := discardPrefix
noncomputable def queryContext_computes : PolyComputes queryContext := extractPrefix_computes
noncomputable def queryVertex_computes : PolyComputes queryVertex := discardPrefix_computes

noncomputable def memberQuery (mask : Word → Word) (x : Word) : Bool :=
  member (pairBits (mask (queryContext x),queryVertex x))
noncomputable def memberQuery_computes {mask : Word → Word} (hm : PolyComputes mask) :
    PolyComputes (fun x => [memberQuery mask x]) :=
  ((queryContext_computes.comp hm).pair queryVertex_computes).comp member_computes

def parentQuery (x : Word) : Bool := wordEq (pairBits (queryVertex x,parentWord (queryContext x)))
noncomputable def parentQuery_computes : PolyComputes (fun x => [parentQuery x]) :=
  (queryVertex_computes.pair (queryContext_computes.comp parentWord_computes)).comp wordEq_computes

noncomputable def childQuery (x : Word) : Bool := memberQuery blockWord x && !parentQuery x
noncomputable def childQuery_computes : PolyComputes (fun x => [childQuery x]) :=
  and_computes (memberQuery_computes blockWord_computes) (not_computes parentQuery_computes)

noncomputable def freeEntry : Word → Word := entry (freeWord ∘ queryContext) queryVertex
noncomputable def busyEntry : Word → Word := entry (busyWord ∘ queryContext) queryVertex
noncomputable def freeEntry_computes : PolyComputes freeEntry :=
  entry_computes (queryContext_computes.comp freeWord_computes) queryVertex_computes
noncomputable def busyEntry_computes : PolyComputes busyEntry :=
  entry_computes (queryContext_computes.comp busyWord_computes) queryVertex_computes

noncomputable def scorePoint (select : Word → Word) (t : Bool) (x : Word) : Word :=
  if childQuery x then
    if memberQuery (selected select t) x then busyEntry x else freeEntry x
  else BinaryRational.encode 0
noncomputable def scorePoint_computes {select : Word → Word} (hs : PolyComputes select) (t : Bool) :
    PolyComputes (scorePoint select t) :=
  childQuery_computes.cond
    ((memberQuery_computes (selected_computes hs t)).cond busyEntry_computes freeEntry_computes)
    (RatOps.const 0)

noncomputable def scoreTerms (select : Word → Word) (t : Bool) (x : Word) : Word :=
  mapWith (scorePoint select t) (pairBits (x,Indices.run (blockWord x)))
noncomputable def scoreTerms_computes {select : Word → Word} (hs : PolyComputes select) (t : Bool) :
    PolyComputes (scoreTerms select t) :=
  (id_computes.pair (blockWord_computes.comp Indices.run_computes)).comp
    (mapWith_computes (scorePoint_computes hs t))

def localQuery (select : Word → Word) (t : Bool) (x : Word) : Word :=
  pairBits (contextWord x,pairBits (blockWord x,selected select t x))
noncomputable def localQuery_computes {select : Word → Word} (hs : PolyComputes select) (t : Bool) :
    PolyComputes (localQuery select t) :=
  contextWord_computes.pair (blockWord_computes.pair (selected_computes hs t))

noncomputable def scoreWord (select value : Word → Word) (t : Bool) (x : Word) : Word :=
  BinaryRational.encode (BinaryRational.decode (value (localQuery select t x))+
    BinaryRational.decode (RationalArray.sumWords (scoreTerms select t x)))
noncomputable def scoreWord_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) (t : Bool) :
    PolyComputes (scoreWord select value t) :=
  RatOps.add (RatOps.ofWords ((localQuery_computes hs t).comp hv))
    (RatOps.ofWords ((scoreTerms_computes hs t).comp RationalArray.sumWords_computes))

noncomputable def parentFree : Word → Word := entry freeWord parentWord
noncomputable def parentBusy : Word → Word := entry busyWord parentWord
noncomputable def parentFree_computes : PolyComputes parentFree := entry_computes freeWord_computes parentWord_computes
noncomputable def parentBusy_computes : PolyComputes parentBusy := entry_computes busyWord_computes parentWord_computes

noncomputable def zeroTotal (select value : Word → Word) (x : Word) : Word :=
  BinaryRational.encode (BinaryRational.decode (parentFree x)+BinaryRational.decode (scoreWord select value false x))
noncomputable def oneTotal (select value : Word → Word) (x : Word) : Word :=
  BinaryRational.encode (BinaryRational.decode (parentBusy x)+BinaryRational.decode (scoreWord select value true x))
noncomputable def busyTotal (select value : Word → Word) (x : Word) : Word :=
  BinaryRational.encode (BinaryRational.decode (parentBusy x)+BinaryRational.decode (scoreWord select value false x))

noncomputable def zeroTotal_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (zeroTotal select value) :=
  RatOps.add (RatOps.ofWords parentFree_computes) (RatOps.ofWords (scoreWord_computes hs hv false))
noncomputable def oneTotal_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (oneTotal select value) :=
  RatOps.add (RatOps.ofWords parentBusy_computes) (RatOps.ofWords (scoreWord_computes hs hv true))
noncomputable def busyTotal_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (busyTotal select value) :=
  RatOps.add (RatOps.ofWords parentBusy_computes) (RatOps.ofWords (scoreWord_computes hs hv false))

noncomputable def preferOne (select value : Word → Word) (x : Word) : Bool :=
  decide (BinaryRational.decode (zeroTotal select value x) ≤ BinaryRational.decode (oneTotal select value x))
noncomputable def preferOne_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (fun x => [preferOne select value x]) := by
  have h := ((RatOps.ofWords (zeroTotal_computes hs hv)).pair
    (RatOps.ofWords (oneTotal_computes hs hv))).comp BinaryRational.leWords_computes
  simpa only [preferOne,Function.comp_def,BinaryRational.leWords_pair] using h

noncomputable def freeTotal (select value : Word → Word) (x : Word) : Word :=
  if preferOne select value x then oneTotal select value x else zeroTotal select value x
noncomputable def freeTotal_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (freeTotal select value) :=
  (preferOne_computes hs hv).cond (oneTotal_computes hs hv) (zeroTotal_computes hs hv)

noncomputable def nextPoint (select value : Word → Word) (busy : Bool) (x : Word) : Word :=
  if parentQuery x then
    if busy then busyTotal select value (queryContext x) else freeTotal select value (queryContext x)
  else if memberQuery blockWord x then BinaryRational.encode 0
    else if busy then busyEntry x else freeEntry x
noncomputable def nextPoint_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) (busy : Bool) :
    PolyComputes (nextPoint select value busy) := by
  cases busy
  · exact parentQuery_computes.cond (queryContext_computes.comp (freeTotal_computes hs hv))
      ((memberQuery_computes blockWord_computes).cond (RatOps.const 0) freeEntry_computes)
  · exact parentQuery_computes.cond (queryContext_computes.comp (busyTotal_computes hs hv))
      ((memberQuery_computes blockWord_computes).cond (RatOps.const 0) busyEntry_computes)

noncomputable def nextRow (select value : Word → Word) (busy : Bool) (x : Word) : Word :=
  mapWith (nextPoint select value busy) (pairBits (x,Indices.run (freeWord x)))
noncomputable def nextRow_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) (busy : Bool) :
    PolyComputes (nextRow select value busy) :=
  (id_computes.pair (freeWord_computes.comp Indices.run_computes)).comp
    (mapWith_computes (nextPoint_computes hs hv busy))

noncomputable def frameWord (select value : Word → Word) (x : Word) : Word :=
  pairBits (blockWord x,pairBits (parentWord x,pairBits (selected select false x,
    pairBits (selected select true x,[preferOne select value x]))))
noncomputable def frameWord_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (frameWord select value) :=
  blockWord_computes.pair (parentWord_computes.pair ((selected_computes hs false).pair
    ((selected_computes hs true).pair (preferOne_computes hs hv))))

noncomputable def operation (select value : Word → Word) (x : Word) : Word :=
  pairBits (nextRow select value false x,pairBits (nextRow select value true x,
    WordList.cons (frameWord select value x) (stackWord x)))
noncomputable def operation_computes {select value : Word → Word}
    (hs : PolyComputes select) (hv : PolyComputes value) : PolyComputes (operation select value) :=
  (nextRow_computes hs hv false).pair ((nextRow_computes hs hv true).pair
    (cons_computes (frameWord_computes hs hv) stackWord_computes))

def SelectorContract (ctx : Word) (select : Word → Word) (selector : Selector (Fin n)) : Prop :=
  ∀ B p (hp : p ∈ B) t F0 F1,
    select (selectorInput ctx B p t F0 F1) = maskCode (selector B p hp t F0 F1)
def ValueContract (ctx : Word) (value : Word → Word)
    (localValue : Finset (Fin n) → Finset (Fin n) → ℚ) : Prop :=
  ∀ B S,value (valueInput ctx B S) = BinaryRational.encode (localValue B S)

section Contracts
variable (ctx : Word) (select value : Word → Word) (selector : Selector (Fin n))
  (localValue : Finset (Fin n) → Finset (Fin n) → ℚ)
  (hs : SelectorContract ctx select selector) (hv : ValueContract ctx value localValue)

include hs in
theorem selected_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B) (t : Bool)
    (state : ForwardState (Fin n)) :
    selected select t (input ctx (B,p) state) = maskCode (selector B p hp t state.free state.busy) := by
  simpa only [selected,selectInput,Function.comp_apply,contextWord,stepWord,freeWord,busyWord,
    stateWord,input,stepCode,stateCode,extractPrefix_pairBits,discardPrefix_pairBits,selectorInput]
    using hs B p hp t state.free state.busy

theorem childQuery_input (B : Finset (Fin n)) (p v : Fin n) (state : ForwardState (Fin n)) :
    childQuery (pairBits (input ctx (B,p) state,v.val.bits)) = decide (v ∈ B.erase p) := by
  simp only [childQuery,memberQuery,parentQuery,queryContext,queryVertex,blockWord,parentWord,
    stepWord,input,stepCode,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,
    member_maskCode,wordEq_pair,bits_eq_iff,← Bool.decide_and,← decide_not,Finset.mem_erase]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  tauto

theorem freeEntry_input (B : Finset (Fin n)) (p v : Fin n) (state : ForwardState (Fin n)) :
    freeEntry (pairBits (input ctx (B,p) state,v.val.bits)) = BinaryRational.encode (state.free v) := by
  simp only [freeEntry,entry,freeWord,stateWord,queryContext,queryVertex,input,stateCode,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,RationalMatrix.rowEncode_eq,lookup_ofFn]

theorem busyEntry_input (B : Finset (Fin n)) (p v : Fin n) (state : ForwardState (Fin n)) :
    busyEntry (pairBits (input ctx (B,p) state,v.val.bits)) = BinaryRational.encode (state.busy v) := by
  simp only [busyEntry,entry,busyWord,stateWord,queryContext,queryVertex,input,stateCode,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,RationalMatrix.rowEncode_eq,lookup_ofFn]

include hs in
theorem selectedMember_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B) (t : Bool)
    (state : ForwardState (Fin n)) (v : Fin n) :
    memberQuery (selected select t) (pairBits (input ctx (B,p) state,v.val.bits)) =
      decide (v ∈ selector B p hp t state.free state.busy) := by
  simp only [memberQuery,queryContext,queryVertex,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [selected_input ctx select selector hs B p hp t state,member_maskCode]

include hs in
theorem scorePoint_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B) (t : Bool)
    (state : ForwardState (Fin n)) (v : Fin n) :
    scorePoint select t (pairBits (input ctx (B,p) state,v.val.bits)) =
      BinaryRational.encode (if v ∈ B.erase p then
        if v ∈ selector B p hp t state.free state.busy then state.busy v else state.free v else 0) := by
  simp only [scorePoint,childQuery_input,selectedMember_input ctx select selector hs B p hp t state v,
    freeEntry_input,busyEntry_input,decide_eq_true_eq]
  split_ifs <;> rfl

include hs in
theorem scoreTerms_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B) (t : Bool)
    (state : ForwardState (Fin n)) :
    scoreTerms select t (input ctx (B,p) state) = RationalArray.encode
      (List.ofFn (fun v : Fin n => if v ∈ B.erase p then
        if v ∈ selector B p hp t state.free state.busy then state.busy v else state.free v else 0)) := by
  unfold scoreTerms
  have hB : blockWord (input ctx (B,p) state) = maskCode B := by
    simp only [blockWord,stepWord,input,stepCode,Function.comp_apply,
      extractPrefix_pairBits,discardPrefix_pairBits]
  rw [hB]
  simp only [maskCode,indices_ofFn,mapWith_ofFn]
  change WordList.encode (List.ofFn (fun v : Fin n => scorePoint select t
      (pairBits (input ctx (B,p) state,v.val.bits)))) = _
  simp only [scorePoint_input ctx select selector hs B p hp t state,RationalArray.encode,List.map_ofFn,Function.comp_def]

include hs hv in
theorem scoreWord_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B) (t : Bool)
    (state : ForwardState (Fin n)) :
    scoreWord select value t (input ctx (B,p) state) = BinaryRational.encode
      (localScore B p (localValue B) state.free state.busy (selector B p hp t state.free state.busy)) := by
  have hQ : localQuery select t (input ctx (B,p) state) =
      valueInput ctx B (selector B p hp t state.free state.busy) := by
    unfold localQuery
    rw [selected_input ctx select selector hs B p hp t state]
    simp only [contextWord,blockWord,stepWord,input,stepCode,Function.comp_apply,
      extractPrefix_pairBits,discardPrefix_pairBits,valueInput]
  unfold scoreWord
  rw [hQ,hv B (selector B p hp t state.free state.busy),
    scoreTerms_input ctx select selector hs B p hp t state]
  simp only [RationalArray.sumWords_encode,BinaryRational.decode_encode,List.sum_ofFn,localScore]
  congr 2
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

def stateScore (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B) (t : Bool)
    (state : ForwardState (Fin n)) : ℚ :=
  localScore B p (localValue B) state.free state.busy (selector B p hp t state.free state.busy)

theorem parentFree_input (B : Finset (Fin n)) (p : Fin n) (state : ForwardState (Fin n)) :
    parentFree (input ctx (B,p) state) = BinaryRational.encode (state.free p) := by
  simp only [parentFree,entry,freeWord,stateWord,parentWord,stepWord,input,stepCode,stateCode,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,RationalMatrix.rowEncode_eq,lookup_ofFn]

theorem parentBusy_input (B : Finset (Fin n)) (p : Fin n) (state : ForwardState (Fin n)) :
    parentBusy (input ctx (B,p) state) = BinaryRational.encode (state.busy p) := by
  simp only [parentBusy,entry,busyWord,stateWord,parentWord,stepWord,input,stepCode,stateCode,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,RationalMatrix.rowEncode_eq,lookup_ofFn]

include hs hv in
theorem zeroTotal_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) :
    zeroTotal select value (input ctx (B,p) state) = BinaryRational.encode
      (state.free p+stateScore selector localValue B p hp false state) := by
  simp only [zeroTotal,parentFree_input,scoreWord_input ctx select value selector localValue hs hv B p hp false state,
    BinaryRational.decode_encode,stateScore]

include hs hv in
theorem oneTotal_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) :
    oneTotal select value (input ctx (B,p) state) = BinaryRational.encode
      (state.busy p+stateScore selector localValue B p hp true state) := by
  simp only [oneTotal,parentBusy_input,scoreWord_input ctx select value selector localValue hs hv B p hp true state,
    BinaryRational.decode_encode,stateScore]

include hs hv in
theorem busyTotal_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) :
    busyTotal select value (input ctx (B,p) state) = BinaryRational.encode
      (state.busy p+stateScore selector localValue B p hp false state) := by
  simp only [busyTotal,parentBusy_input,scoreWord_input ctx select value selector localValue hs hv B p hp false state,
    BinaryRational.decode_encode,stateScore]

include hs hv in
theorem preferOne_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) :
    preferOne select value (input ctx (B,p) state) = decide
      (state.free p+stateScore selector localValue B p hp false state ≤
        state.busy p+stateScore selector localValue B p hp true state) := by
  simp only [preferOne,zeroTotal_input ctx select value selector localValue hs hv B p hp state,
    oneTotal_input ctx select value selector localValue hs hv B p hp state,BinaryRational.decode_encode]

include hs hv in
theorem freeTotal_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) :
    freeTotal select value (input ctx (B,p) state) = BinaryRational.encode
      (max (state.free p+stateScore selector localValue B p hp false state)
        (state.busy p+stateScore selector localValue B p hp true state)) := by
  simp only [freeTotal,preferOne_input ctx select value selector localValue hs hv B p hp state,
    zeroTotal_input ctx select value selector localValue hs hv B p hp state,
    oneTotal_input ctx select value selector localValue hs hv B p hp state,decide_eq_true_eq]
  split_ifs with h
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h)]

theorem parentQuery_input (B : Finset (Fin n)) (p v : Fin n) (state : ForwardState (Fin n)) :
    parentQuery (pairBits (input ctx (B,p) state,v.val.bits)) = decide (v=p) := by
  simp only [parentQuery,queryContext,queryVertex,parentWord,stepWord,input,stepCode,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,wordEq_pair,bits_eq_iff]

theorem memberBlock_input (B : Finset (Fin n)) (p v : Fin n) (state : ForwardState (Fin n)) :
    memberQuery blockWord (pairBits (input ctx (B,p) state,v.val.bits)) = decide (v ∈ B) := by
  simp only [memberQuery,queryContext,queryVertex,blockWord,stepWord,input,stepCode,
    Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,member_maskCode]

include hs hv in
theorem nextPoint_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) (busy : Bool) (v : Fin n) :
    nextPoint select value busy (pairBits (input ctx (B,p) state,v.val.bits)) =
      BinaryRational.encode (if busy then
        BlockLeafMessages.updateBusy B p state.busy (stateScore selector localValue B p hp false state) v
      else BlockLeafMessages.updateFree B p state.free state.busy
        (stateScore selector localValue B p hp false state) (stateScore selector localValue B p hp true state) v) := by
  simp only [nextPoint,parentQuery_input,memberBlock_input,queryContext,extractPrefix_pairBits,
    busyTotal_input ctx select value selector localValue hs hv B p hp state,
    freeTotal_input ctx select value selector localValue hs hv B p hp state,freeEntry_input,busyEntry_input,
    decide_eq_true_eq]
  cases busy <;> by_cases hvp : v=p <;> by_cases hvB : v ∈ B <;>
    simp only [hvp,hvB,Bool.false_eq_true,ite_false,ite_true,
      BlockLeafMessages.updateFree,BlockLeafMessages.updateBusy]

include hs hv in
theorem nextRow_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) (busy : Bool) :
    nextRow select value busy (input ctx (B,p) state) = RationalMatrix.rowEncode
      (fun v => if busy then
        BlockLeafMessages.updateBusy B p state.busy (stateScore selector localValue B p hp false state) v
      else BlockLeafMessages.updateFree B p state.free state.busy
        (stateScore selector localValue B p hp false state) (stateScore selector localValue B p hp true state) v) := by
  unfold nextRow
  have hF : freeWord (input ctx (B,p) state) = RationalMatrix.rowEncode state.free := by
    simp only [freeWord,stateWord,input,stateCode,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [hF]
  simp only [RationalMatrix.rowEncode_eq,indices_ofFn,mapWith_ofFn]
  simp only [nextPoint_input ctx select value selector localValue hs hv B p hp state busy]

include hs hv in
theorem frameWord_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) :
    frameWord select value (input ctx (B,p) state) = BinaryAllocationReplay.frameCode
      ⟨B,p,selector B p hp false state.free state.busy,selector B p hp true state.free state.busy,
        decide (state.free p+stateScore selector localValue B p hp false state ≤
          state.busy p+stateScore selector localValue B p hp true state)⟩ := by
  unfold frameWord
  rw [selected_input ctx select selector hs B p hp false state,
    selected_input ctx select selector hs B p hp true state,
    preferOne_input ctx select value selector localValue hs hv B p hp state]
  simp only [blockWord,parentWord,stepWord,input,stepCode,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,BinaryAllocationReplay.frameCode]

include hs hv in
/-- Exact implementation of the materialized numerical step. The contract
contains no PSD witness and no supplied optimality assumption. -/
theorem operation_input (B : Finset (Fin n)) (p : Fin n) (hp : p ∈ B)
    (state : ForwardState (Fin n)) :
    operation select value (input ctx (B,p) state) =
      stateCode (advance localValue selector state (B,p)) := by
  unfold operation
  rw [nextRow_input ctx select value selector localValue hs hv B p hp,
    nextRow_input ctx select value selector localValue hs hv B p hp,
    frameWord_input ctx select value selector localValue hs hv B p hp]
  simp only [Bool.false_eq_true,ite_false,ite_true,stateCode,advance,
    totalSelect_of_mem selector B p hp,stateScore,stackWord,stateWord,input,
    Function.comp_apply,discardPrefix_pairBits,List.map_cons,WordList.encode]
  rfl
end Contracts

end UnifiedPSD.BinaryAllocationStep
