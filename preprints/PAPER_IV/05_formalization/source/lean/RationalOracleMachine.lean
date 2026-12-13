import RationalExpressionMachine
import PairRationalOracle

/-! # Binary polynomial-time machines for the triangle and coordinate-pair oracles

The machines compute the actual six rational coordinates/value fields used
by the verified geometric pair optimizer. Their time bound is in the standard
bitstring Turing-machine class FP, not a unit-cost rational model.
-/

namespace UnifiedPSD.RationalOracleMachine

open BeyondBethe Complexity RationalExpressionMachine RationalOracleBounds
  RationalOracleRealization PairRationalOracle TriangleSupportScalar TriangleRationalOracle

namespace Expr

variable {n : ℕ}

def sub (a b : Expr n) : Expr n := .add a (.neg b)
def div (a b : Expr n) : Expr n := .mul a (.inv b)
def sq (a : Expr n) : Expr n := .mul a a
def abs (a : Expr n) : Expr n := .iteLe (.const 0) a a (.neg a)
def min (a b : Expr n) : Expr n := .iteLe a b a b
def max (a b : Expr n) : Expr n := .iteLe a b b a
def sign (a : Expr n) : Expr n := .iteLe (.const 0) a (.const 1) (.const (-1))
def iteZero (a yes no : Expr n) : Expr n :=
  .iteLe (.const 0) a (.iteLe a (.const 0) yes no) no

@[simp] theorem eval_sub (ρ : Fin n → ℚ) (a b : Expr n) :
    eval ρ (sub a b) = eval ρ a - eval ρ b := by simp [sub, eval, sub_eq_add_neg]
@[simp] theorem eval_div (ρ : Fin n → ℚ) (a b : Expr n) :
    eval ρ (div a b) = eval ρ a / eval ρ b := by simp [div, eval, div_eq_mul_inv]
@[simp] theorem eval_sq (ρ : Fin n → ℚ) (a : Expr n) :
    eval ρ (sq a) = (eval ρ a) ^ 2 := by simp [sq, eval, pow_two]
@[simp] theorem eval_abs (ρ : Fin n → ℚ) (a : Expr n) :
    eval ρ (abs a) = |eval ρ a| := by
  by_cases h : 0 ≤ eval ρ a
  · simp [abs, eval, h, abs_of_nonneg h]
  · simp [abs, eval, h, abs_of_neg (lt_of_not_ge h)]
@[simp] theorem eval_min (ρ : Fin n → ℚ) (a b : Expr n) :
    eval ρ (min a b) = Min.min (eval ρ a) (eval ρ b) := by
  by_cases h : eval ρ a ≤ eval ρ b
  · dsimp only [min, eval]
    rw [ite_eq_left h, min_eq_left h]
  · dsimp only [min, eval]
    rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]
@[simp] theorem eval_max (ρ : Fin n → ℚ) (a b : Expr n) :
    eval ρ (max a b) = Max.max (eval ρ a) (eval ρ b) := by
  by_cases h : eval ρ a ≤ eval ρ b
  · dsimp only [max, eval]
    rw [ite_eq_left h, max_eq_right h]
  · dsimp only [max, eval]
    rw [ite_eq_right h, max_eq_left (le_of_not_ge h)]
@[simp] theorem eval_sign (ρ : Fin n → ℚ) (a : Expr n) :
    eval ρ (sign a) = signQ (eval ρ a) := rfl
@[simp] theorem eval_iteZero (ρ : Fin n → ℚ) (a yes no : Expr n) :
    eval ρ (iteZero a yes no) = if eval ρ a = 0 then eval ρ yes else eval ρ no := by
  simp only [iteZero, eval]
  by_cases h : eval ρ a = 0
  · simp [h]
  · by_cases hp : 0 ≤ eval ρ a
    · have hn : ¬ eval ρ a ≤ 0 := fun hh => h (le_antisymm hh hp)
      simp [hp, hn, h]
    · simp [hp, h]

def radius (a b c : Expr n) : Expr n :=
  let q := div c (.mul (.mul (.const 2) a) b)
  let l := abs (sub (abs a) (abs b))
  let u := .add (abs a) (abs b)
  .iteLe (.const 0) q u (min u (max l (div (.const (-1)) (.mul (.const 2) q))))

def parameter (a b c : Expr n) : Expr n :=
  div (sub (sub (sq (radius a b c)) (sq a)) (sq b)) (.mul (.mul (.const 2) a) b)

def supportValue (a b c : Expr n) : Expr n :=
  .add (radius a b c) (.mul c (parameter a b c))

@[simp] theorem eval_radius (ρ : Fin n → ℚ) (a b c : Expr n) :
    eval ρ (radius a b c) = bestRationalRadius (eval ρ a) (eval ρ b) (eval ρ c) := by
  simp [radius, eval, bestRationalRadius]

@[simp] theorem eval_parameter (ρ : Fin n → ℚ) (a b c : Expr n) :
    eval ρ (parameter a b c) =
      bestRationalParameter (eval ρ a) (eval ρ b) (eval ρ c) := by
  simp [parameter, eval, bestRationalParameter]

@[simp] theorem eval_supportValue (ρ : Fin n → ℚ) (a b c : Expr n) :
    eval ρ (supportValue a b c) = bestRationalValue (eval ρ a) (eval ρ b) (eval ρ c) := by
  simp [supportValue, eval, bestRationalValue]

def triangleR (a b c : Expr n) : Expr n :=
  iteZero a (.mul (sign b) (sign c))
    (iteZero b (sign a)
      (iteZero (radius a b c) (.const 1)
        (div (.add a (.mul b (parameter a b c))) (radius a b c))))

def triangleS (a b c : Expr n) : Expr n :=
  iteZero a (sign b)
    (iteZero b (.mul (sign a) (sign c))
      (iteZero (radius a b c) (parameter a b c)
        (div (.add b (.mul a (parameter a b c))) (radius a b c))))

def triangleT (a b c : Expr n) : Expr n :=
  iteZero a (sign c) (iteZero b (sign c) (parameter a b c))

def triangleValue (a b c : Expr n) : Expr n :=
  iteZero a (.add (abs b) (abs c))
    (iteZero b (.add (abs a) (abs c)) (supportValue a b c))

@[simp] theorem eval_triangleR (ρ : Fin n → ℚ) (a b c : Expr n) :
    eval ρ (triangleR a b c) = (triangleOracle (eval ρ a) (eval ρ b) (eval ρ c)).r := by
  simp [triangleR, triangleOracle, eval]
  split_ifs <;> rfl

@[simp] theorem eval_triangleS (ρ : Fin n → ℚ) (a b c : Expr n) :
    eval ρ (triangleS a b c) = (triangleOracle (eval ρ a) (eval ρ b) (eval ρ c)).s := by
  simp [triangleS, triangleOracle, eval]
  split_ifs <;> rfl

@[simp] theorem eval_triangleT (ρ : Fin n → ℚ) (a b c : Expr n) :
    eval ρ (triangleT a b c) = (triangleOracle (eval ρ a) (eval ρ b) (eval ρ c)).t := by
  simp [triangleT, triangleOracle]
  split_ifs <;> rfl

@[simp] theorem eval_triangleValue (ρ : Fin n → ℚ) (a b c : Expr n) :
    eval ρ (triangleValue a b c) = (triangleOracle (eval ρ a) (eval ρ b) (eval ρ c)).value := by
  simp [triangleValue, triangleOracle, eval]
  split_ifs <;> rfl

end Expr

def triangleExpressions : List (Expr 3) :=
  [Expr.triangleR (.var 0) (.var 1) (.var 2),
   Expr.triangleS (.var 0) (.var 1) (.var 2),
   Expr.triangleT (.var 0) (.var 1) (.var 2),
   Expr.triangleValue (.var 0) (.var 1) (.var 2)]

def triangleProgram : List Bool → List Bool := tupleCompile triangleExpressions

theorem triangleProgram_mem_FP : triangleProgram ∈ Complexity.FP :=
  tupleCompile_mem_FP triangleExpressions

theorem triangleProgram_spec (a b c : ℚ) :
    triangleProgram (environmentCode (fun i : Fin 3 => rawRatOfRat (![a, b, c] i))) =
      binaryListCode rationalEntryBinaryCode
        [(triangleOracle a b c).r, (triangleOracle a b c).s,
          (triangleOracle a b c).t, (triangleOracle a b c).value] := by
  rw [triangleProgram, tupleCompile_spec]
  simp [triangleExpressions, eval]

def pairExpressions : List (Expr 5) :=
  let a₁ : Expr 5 := .var 0
  let a₂ : Expr 5 := .var 1
  let b₁ : Expr 5 := .var 2
  let b₂ : Expr 5 := .var 3
  let c : Expr 5 := .var 4
  let α := Expr.sub a₁ a₂
  let β := Expr.sub b₁ b₂
  let r := Expr.triangleR α β c
  let s := Expr.triangleS α β c
  let t := Expr.triangleT α β c
  let h := Expr.triangleValue α β c
  [Expr.div (.add (.const 1) r) (.const 2),
   Expr.div (Expr.sub (.const 1) r) (.const 2),
   Expr.div (.add (.const 1) s) (.const 2),
   Expr.div (Expr.sub (.const 1) s) (.const 2),
   Expr.div (.add (.const 1) t) (.const 2),
   Expr.div (.add (.add (.add (.add (.add a₁ a₂) b₁) b₂) c) h) (.const 2)]

def pairProgram : List Bool → List Bool := tupleCompile pairExpressions

theorem pairProgram_mem_FP : pairProgram ∈ Complexity.FP := tupleCompile_mem_FP pairExpressions

theorem pairProgram_spec (a₁ a₂ b₁ b₂ c : ℚ) :
    pairProgram (environmentCode (fun i : Fin 5 => rawRatOfRat (![a₁, a₂, b₁, b₂, c] i))) =
      binaryListCode rationalEntryBinaryCode
        [(pairOracle a₁ a₂ b₁ b₂ c).u₁sq, (pairOracle a₁ a₂ b₁ b₂ c).u₂sq,
          (pairOracle a₁ a₂ b₁ b₂ c).v₁sq, (pairOracle a₁ a₂ b₁ b₂ c).v₂sq,
          (pairOracle a₁ a₂ b₁ b₂ c).dotsq, (pairOracle a₁ a₂ b₁ b₂ c).value] := by
  rw [pairProgram, tupleCompile_spec]
  simp [pairExpressions, pairOracle, eval]

/-- The bit-machine's complete output is the squared-coordinate tuple of
one actual globally maximizing pair of unit vectors. -/
theorem pairProgram_realized (a₁ a₂ b₁ b₂ c : ℚ) :
    ∃ w : TwoCoordinateRational.RationalPairWitness a₁ a₂ b₁ b₂ c,
      pairProgram (environmentCode (fun i : Fin 5 => rawRatOfRat (![a₁, a₂, b₁, b₂, c] i))) =
        binaryListCode rationalEntryBinaryCode
          [w.u₁sq, w.u₂sq, w.v₁sq, w.v₂sq, w.dotsq, w.value] := by
  obtain ⟨w, hu₁, hu₂, hv₁, hv₂, hd, hval⟩ := pairOracle_realized a₁ a₂ b₁ b₂ c
  exact ⟨w, by rw [hu₁, hu₂, hv₁, hv₂, hd, hval]; exact pairProgram_spec a₁ a₂ b₁ b₂ c⟩

end UnifiedPSD.RationalOracleMachine
