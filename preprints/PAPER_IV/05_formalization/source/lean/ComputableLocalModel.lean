import ComputableBookHubs

/-!
# Computing the local graph model from the recognition Boolean

The positive branch returns the explicit least certified hub pair. The
other branch uses the triangle-free Boolean. No book representation or
choice of a local model is supplied by the caller.
-/

namespace UnifiedPSD.ComputableLocalModel

open GraphLocalRecognition ChordalBookStructure GraphBlockGraphs ComputableBookHubs

variable {V : Type*} [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

inductive Model (B : Finset V) : Type _
  | book (a b : V) (h : BookOn G B a b)
  | triangleFree (h : (blockGraph G B).CliqueFree 3)

/-- Model extraction evaluates the book test and computes its hubs. -/
def selectModel (B : Finset V) (h : permittedTest G B = true) : Model G B :=
  if hb : bookTest G B = true then
    let pair := selectBookHubs G B hb
    .book pair.val.1 pair.val.2 pair.property
  else
    .triangleFree (by
      have hp : bookTest G B = true ∨ triangleFreeTest G B = true :=
        by simpa only [permittedTest,Bool.or_eq_true] using h
      exact (triangleFreeTest_eq_true G B).mp (hp.resolve_left hb))

omit [LinearOrder V] [DecidableRel G.Adj] in
/-- Every returned model certifies the ordinary induced graph class. -/
theorem model_sound (B : Finset V) (model : Model G B) :
    (∃ a b,BookOn G B a b) ∨ (blockGraph G B).CliqueFree 3 := by
  cases model with
  | book a b h => exact Or.inl ⟨a,b,h⟩
  | triangleFree h => exact Or.inr h

end UnifiedPSD.ComputableLocalModel
