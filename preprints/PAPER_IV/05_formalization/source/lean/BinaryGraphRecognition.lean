import BinaryGraphQuery
import GraphLocalRecognition

/-! # Polynomial binary recognition of book and triangle-free blocks

All bounded scans run over the indices explicitly present in the encoded
adjacency matrix. Membership guards restrict them to the supplied vertex
mask, so no subset enumeration or recognition oracle is supplied.
-/

namespace UnifiedPSD.BinaryGraphRecognition
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open BinaryFiniteBool BinaryGraphMask GraphLocalRecognition ChordalBookStructure

attribute [local irreducible] WordList.Find.run WordList.Indices.run WordList.Lookup.run
  RationalMatrix.getEntry BinaryRational.leWords WordList.mapWith

def p1 : Word → Word := extractPrefix
def p2 : Word → Word := extractPrefix ∘ p1
def p3 : Word → Word := extractPrefix ∘ p2
def lastWord : Word → Word := discardPrefix
def prevWord : Word → Word := discardPrefix ∘ p1
def beforeWord : Word → Word := discardPrefix ∘ p2

noncomputable def p1_computes : PolyComputes p1 := extractPrefix_computes
noncomputable def p2_computes : PolyComputes p2 := p1_computes.comp extractPrefix_computes
noncomputable def p3_computes : PolyComputes p3 := p2_computes.comp extractPrefix_computes
noncomputable def lastWord_computes : PolyComputes lastWord := discardPrefix_computes
noncomputable def prevWord_computes : PolyComputes prevWord := p1_computes.comp discardPrefix_computes
noncomputable def beforeWord_computes : PolyComputes beforeWord := p2_computes.comp discardPrefix_computes

noncomputable def scanAll (p : Word → Bool) (raw : Word → Word) (x : Word) : Bool :=
  BinaryFiniteBool.all p (pairBits (x,Indices.run (extractPrefix (raw x))))
noncomputable def scanAny (p : Word → Bool) (raw : Word → Word) (x : Word) : Bool :=
  BinaryFiniteBool.any p (pairBits (x,Indices.run (extractPrefix (raw x))))

noncomputable def scanAll_computes {p : Word → Bool} {raw : Word → Word}
    (hp : PolyComputes (fun x => [p x])) (hr : PolyComputes raw) :
    PolyComputes (fun x => [scanAll p raw x]) :=
  (id_computes.pair ((hr.comp extractPrefix_computes).comp Indices.run_computes)).comp
    (all_computes hp)
noncomputable def scanAny_computes {p : Word → Bool} {raw : Word → Word}
    (hp : PolyComputes (fun x => [p x])) (hr : PolyComputes raw) :
    PolyComputes (fun x => [scanAny p raw x]) :=
  (id_computes.pair ((hr.comp extractPrefix_computes).comp Indices.run_computes)).comp
    (any_computes hp)

theorem scanAll_true {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (B : Finset (Fin n))
    (p : Word → Bool) (raw : Word → Word) (x : Word)
    (hr : raw x = BinaryGraphMask.input A B) :
    scanAll p raw x = true ↔ ∀ v : Fin n,p (pairBits (x,v.val.bits)) = true := by
  simp only [scanAll,hr,BinaryGraphMask.input,extractPrefix_pairBits,RationalMatrix.encode,
    indices_ofFn,all_encode]
  simp [List.all_eq_true]

theorem scanAny_true {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (B : Finset (Fin n))
    (p : Word → Bool) (raw : Word → Word) (x : Word)
    (hr : raw x = BinaryGraphMask.input A B) :
    scanAny p raw x = true ↔ ∃ v : Fin n,p (pairBits (x,v.val.bits)) = true := by
  simp only [scanAny,hr,BinaryGraphMask.input,extractPrefix_pairBits,RationalMatrix.encode,
    indices_ofFn,any_encode]
  simp [List.any_eq_true]

def eqAt (u v : Word → Word) (x : Word) : Bool := wordEq (pairBits (u x,v x))
noncomputable def memberAt (raw v : Word → Word) (x : Word) : Bool :=
  member (pairBits (discardPrefix (raw x),v x))
noncomputable def adjacentAt (raw u v : Word → Word) (x : Word) : Bool :=
  BinaryGraphQuery.adjacent (pairBits (raw x,pairBits (u x,v x)))

noncomputable def eqAt_computes {u v : Word → Word}
    (hu : PolyComputes u) (hv : PolyComputes v) : PolyComputes (fun x => [eqAt u v x]) :=
  (hu.pair hv).comp wordEq_computes
noncomputable def memberAt_computes {raw v : Word → Word}
    (hr : PolyComputes raw) (hv : PolyComputes v) : PolyComputes (fun x => [memberAt raw v x]) :=
  ((hr.comp discardPrefix_computes).pair hv).comp member_computes
noncomputable def adjacentAt_computes {raw u v : Word → Word}
    (hr : PolyComputes raw) (hu : PolyComputes u) (hv : PolyComputes v) :
    PolyComputes (fun x => [adjacentAt raw u v x]) :=
  (hr.pair (hu.pair hv)).comp BinaryGraphQuery.adjacent_computes

def same (a b : Bool) : Bool := (a && b) || (!a && !b)
noncomputable def same_computes {a b : Word → Bool}
    (ha : PolyComputes (fun x => [a x])) (hb : PolyComputes (fun x => [b x])) :
    PolyComputes (fun x => [same (a x) (b x)]) :=
  or_computes (and_computes ha hb) (and_computes (not_computes ha) (not_computes hb))

theorem adjacent_encoded {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (u v : Fin n) :
    BinaryGraphQuery.adjacent (pairBits
      (pairBits (RationalMatrix.encode (GraphResidualConnectivity.capacity G),maskCode B),
        pairBits (u.val.bits,v.val.bits))) = decide (G.Adj u v) :=
  BinaryGraphQuery.adjacent_graph G B u v

def hubA : Word → Word := BinaryGraphQuery.firstWord ∘ p2
def hubB : Word → Word := BinaryGraphQuery.secondWord ∘ p2
noncomputable def hubA_computes : PolyComputes hubA := p2_computes.comp BinaryGraphQuery.firstWord_computes
noncomputable def hubB_computes : PolyComputes hubB := p2_computes.comp BinaryGraphQuery.secondWord_computes

def expected (x : Word) : Bool := !eqAt prevWord lastWord x &&
  (eqAt prevWord hubA x || eqAt prevWord hubB x || eqAt lastWord hubA x || eqAt lastWord hubB x)
noncomputable def expected_computes : PolyComputes (fun x => [expected x]) :=
  and_computes (not_computes (eqAt_computes prevWord_computes lastWord_computes))
    (or_computes (or_computes (or_computes (eqAt_computes prevWord_computes hubA_computes)
      (eqAt_computes prevWord_computes hubB_computes)) (eqAt_computes lastWord_computes hubA_computes))
        (eqAt_computes lastWord_computes hubB_computes))

noncomputable def hubPair (x : Word) : Bool :=
  !(memberAt p3 prevWord x && memberAt p3 lastWord x) ||
    same (adjacentAt p3 prevWord lastWord x) (expected x)
noncomputable def hubPair_computes : PolyComputes (fun x => [hubPair x]) :=
  or_computes (not_computes (and_computes (memberAt_computes p3_computes prevWord_computes)
    (memberAt_computes p3_computes lastWord_computes)))
    (same_computes (adjacentAt_computes p3_computes prevWord_computes lastWord_computes) expected_computes)

noncomputable def hubRow : Word → Bool := scanAll hubPair p2
noncomputable def hubRow_computes : PolyComputes (fun x => [hubRow x]) := scanAll_computes hubPair_computes p2_computes

noncomputable def hubGuard (x : Word) : Bool :=
  memberAt p1 BinaryGraphQuery.firstWord x && memberAt p1 BinaryGraphQuery.secondWord x &&
    !eqAt BinaryGraphQuery.firstWord BinaryGraphQuery.secondWord x
noncomputable def hubGuard_computes : PolyComputes (fun x => [hubGuard x]) :=
  and_computes (and_computes (memberAt_computes p1_computes BinaryGraphQuery.firstWord_computes)
    (memberAt_computes p1_computes BinaryGraphQuery.secondWord_computes))
      (not_computes (eqAt_computes BinaryGraphQuery.firstWord_computes BinaryGraphQuery.secondWord_computes))

noncomputable def hub (x : Word) : Bool := hubGuard x && scanAll hubRow p1 x
noncomputable def hub_computes : PolyComputes (fun x => [hub x]) :=
  and_computes hubGuard_computes (scanAll_computes hubRow_computes p1_computes)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem hubPair_graph (B : Finset (Fin n)) (a b u v : Fin n) :
    hubPair (pairBits (pairBits (BinaryGraphQuery.input (GraphResidualConnectivity.capacity G) B a b,
      u.val.bits),v.val.bits)) = true ↔
      u ∈ B → v ∈ B → (G.Adj u v ↔ u ≠ v ∧ (u=a ∨ u=b ∨ v=a ∨ v=b)) := by
  simp only [hubPair,expected,same,memberAt,adjacentAt,eqAt,hubA,hubB,
    p1,p2,p3,prevWord,lastWord,BinaryGraphQuery.firstWord,BinaryGraphQuery.secondWord,
    BinaryGraphQuery.input,BinaryGraphMask.input,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,member_maskCode,wordEq_pair,bits_eq_iff,adjacent_encoded]
  simp only [← Bool.decide_and,← Bool.decide_or,← decide_not,decide_eq_true_eq]
  tauto

theorem hub_graph_correct (B : Finset (Fin n)) (a b : Fin n) :
    hub (BinaryGraphQuery.input (GraphResidualConnectivity.capacity G) B a b) = true ↔ BookOn G B a b := by
  let x := BinaryGraphQuery.input (GraphResidualConnectivity.capacity G) B a b
  have hp : p1 x = BinaryGraphMask.input (GraphResidualConnectivity.capacity G) B := by
    simp [x,p1,BinaryGraphQuery.input]
  have rows (u : Fin n) : hubRow (pairBits (x,u.val.bits)) = true ↔
      ∀ v : Fin n,u ∈ B → v ∈ B →
        (G.Adj u v ↔ u ≠ v ∧ (u=a ∨ u=b ∨ v=a ∨ v=b)) := by
    rw [hubRow,scanAll_true (GraphResidualConnectivity.capacity G) B hubPair p2 (pairBits (x,u.val.bits)) (by
      simp only [p2,p1,Function.comp_apply,extractPrefix_pairBits]
      exact hp)]
    simp only [x,hubPair_graph]
  change (hubGuard x && scanAll hubRow p1 x) = true ↔ _
  rw [Bool.and_eq_true,scanAll_true (GraphResidualConnectivity.capacity G) B hubRow p1 x hp]
  simp only [rows]
  have guard : hubGuard x = true ↔ a ∈ B ∧ b ∈ B ∧ a ≠ b := by
    simp only [hubGuard,memberAt,eqAt,p1,BinaryGraphQuery.firstWord,BinaryGraphQuery.secondWord,
      x,BinaryGraphQuery.input,BinaryGraphMask.input,Function.comp_apply,extractPrefix_pairBits,
      discardPrefix_pairBits,member_maskCode,wordEq_pair,bits_eq_iff,← Bool.decide_and,← decide_not,decide_eq_true_eq]
    tauto
  rw [guard]
  constructor
  · rintro ⟨⟨ha,hb,hab⟩,h⟩
    exact ⟨ha,hb,hab,fun u hu v hv => h u v hu hv⟩
  · intro h
    exact ⟨⟨h.first_mem,h.second_mem,h.hubs_ne⟩,fun u v hu hv => h.adj_iff u hu v hv⟩

theorem hub_graph (B : Finset (Fin n)) (a b : Fin n) :
    hub (BinaryGraphQuery.input (GraphResidualConnectivity.capacity G) B a b) = hubTest G B a b := by
  apply Bool.eq_iff_iff.mpr
  exact (hub_graph_correct G B a b).trans (hubTest_eq_true G B a b).symm

def hubInput (x : Word) : Word := pairBits (p2 x,pairBits (prevWord x,lastWord x))
noncomputable def hubInput_computes : PolyComputes hubInput := p2_computes.pair (prevWord_computes.pair lastWord_computes)
noncomputable def hubFromPair (x : Word) : Bool := hub (hubInput x)
noncomputable def hubFromPair_computes : PolyComputes (fun x => [hubFromPair x]) :=
  hubInput_computes.comp hub_computes
noncomputable def bookRow : Word → Bool := scanAny hubFromPair p1
noncomputable def bookRow_computes : PolyComputes (fun x => [bookRow x]) := scanAny_computes hubFromPair_computes p1_computes
noncomputable def book : Word → Bool := scanAny bookRow id
noncomputable def book_computes : PolyComputes (fun x => [book x]) := scanAny_computes bookRow_computes id_computes

theorem book_graph (B : Finset (Fin n)) :
    book (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) B) = bookTest G B := by
  let raw := BinaryGraphMask.input (GraphResidualConnectivity.capacity G) B
  have row (a : Fin n) : bookRow (pairBits (raw,a.val.bits)) = true ↔ ∃ b,BookOn G B a b := by
    rw [bookRow,scanAny_true (GraphResidualConnectivity.capacity G) B _ _ _ (by simp [p1,raw])]
    apply exists_congr
    intro b
    simpa only [hubFromPair,hubInput,p1,p2,prevWord,lastWord,Function.comp_apply,
      extractPrefix_pairBits,discardPrefix_pairBits,raw,BinaryGraphQuery.input] using hub_graph_correct G B a b
  apply Bool.eq_iff_iff.mpr
  rw [book,scanAny_true (GraphResidualConnectivity.capacity G) B bookRow id raw rfl,bookTest_eq_true]
  change (∃ a : Fin n,bookRow (pairBits (raw,a.val.bits)) = true) ↔ _
  simp only [row]

noncomputable def trianglePoint (x : Word) : Bool :=
  !(memberAt p3 beforeWord x && memberAt p3 prevWord x && memberAt p3 lastWord x) ||
    !(adjacentAt p3 beforeWord prevWord x && adjacentAt p3 beforeWord lastWord x &&
      adjacentAt p3 prevWord lastWord x)
noncomputable def trianglePoint_computes : PolyComputes (fun x => [trianglePoint x]) :=
  or_computes (not_computes (and_computes
    (and_computes (memberAt_computes p3_computes beforeWord_computes)
      (memberAt_computes p3_computes prevWord_computes)) (memberAt_computes p3_computes lastWord_computes)))
    (not_computes (and_computes
      (and_computes (adjacentAt_computes p3_computes beforeWord_computes prevWord_computes)
        (adjacentAt_computes p3_computes beforeWord_computes lastWord_computes))
      (adjacentAt_computes p3_computes prevWord_computes lastWord_computes)))
noncomputable def trianglePair : Word → Bool := scanAll trianglePoint p2
noncomputable def trianglePair_computes : PolyComputes (fun x => [trianglePair x]) :=
  scanAll_computes trianglePoint_computes p2_computes
noncomputable def triangleRow : Word → Bool := scanAll trianglePair p1
noncomputable def triangleRow_computes : PolyComputes (fun x => [triangleRow x]) :=
  scanAll_computes trianglePair_computes p1_computes
noncomputable def triangleFree : Word → Bool := scanAll triangleRow id
noncomputable def triangleFree_computes : PolyComputes (fun x => [triangleFree x]) :=
  scanAll_computes triangleRow_computes id_computes

theorem trianglePoint_graph (B : Finset (Fin n)) (a b c : Fin n) :
    trianglePoint (pairBits (pairBits (pairBits
      (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) B,a.val.bits),b.val.bits),c.val.bits)) = true ↔
      a ∈ B → b ∈ B → c ∈ B → ¬(G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  simp only [trianglePoint,memberAt,adjacentAt,p1,p2,p3,beforeWord,prevWord,lastWord,
    BinaryGraphMask.input,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,
    member_maskCode,adjacent_encoded]
  simp only [← Bool.decide_and,← Bool.decide_or,← decide_not,decide_eq_true_eq]
  tauto

theorem triangleFree_graph (B : Finset (Fin n)) :
    triangleFree (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) B) = triangleFreeTest G B := by
  let raw := BinaryGraphMask.input (GraphResidualConnectivity.capacity G) B
  have pair (a b : Fin n) : trianglePair (pairBits (pairBits (raw,a.val.bits),b.val.bits)) = true ↔
      ∀ c : Fin n,a ∈ B → b ∈ B → c ∈ B → ¬(G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    rw [trianglePair,scanAll_true (GraphResidualConnectivity.capacity G) B _ _ _ (by simp [p2,p1,raw])]
    simp only [raw,trianglePoint_graph]
  have row (a : Fin n) : triangleRow (pairBits (raw,a.val.bits)) = true ↔
      ∀ b c : Fin n,a ∈ B → b ∈ B → c ∈ B → ¬(G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    rw [triangleRow,scanAll_true (GraphResidualConnectivity.capacity G) B _ _ _ (by simp [p1,raw])]
    simp only [pair]
  apply Bool.eq_iff_iff.mpr
  rw [triangleFree,scanAll_true (GraphResidualConnectivity.capacity G) B triangleRow id raw rfl]
  change (∀ a : Fin n,triangleRow (pairBits (raw,a.val.bits)) = true) ↔ _
  simp only [row,triangleFreeTest,FiniteBoolTests.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h a ha b hb c hc => h a b c ha hb hc
  · exact fun h a b c ha hb hc => h a ha b hb c hc

noncomputable def permitted (x : Word) : Bool := book x || triangleFree x
noncomputable def permitted_computes : PolyComputes (fun x => [permitted x]) :=
  or_computes book_computes triangleFree_computes

theorem permitted_graph (B : Finset (Fin n)) :
    permitted (BinaryGraphMask.input (GraphResidualConnectivity.capacity G) B) = permittedTest G B := by
  rw [permitted,book_graph,triangleFree_graph]
  rfl

end UnifiedPSD.BinaryGraphRecognition
