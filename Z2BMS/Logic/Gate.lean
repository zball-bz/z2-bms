import Z2BM4.Equality
import Mathlib.Tactic.DeriveCountable

/-!
# Reusable gate syntax for second-order arithmetic

Defines first-order arithmetic expressions (`Expr`) and gate formulas (`Gate`)
built from atomic equalities, set membership, `nand`, number negation-quantifier
(`negNum`), and deferred block negation-quantifier (`negBlock`).

Interpretation is parameterized by an `Algebra I S`, supporting both arbitrary
models `M : Structure.{0,0,0,0} sig` (`algebra M`) and standard natural numbers
paired with an arbitrary second sort `X` (`natAlgebra P`).
-/

set_option autoImplicit false

namespace Z2BMS.Logic

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4

/-- Arithmetic expressions over de Bruijn number variables. -/
inductive Expr where
  | var (i : Nat)
  | zero
  | succ (x : Expr)
  | add (x y : Expr)
  | mul (x y : Expr)
  deriving Countable

/-- Gate formulas over de Bruijn number and set variables. -/
inductive Gate where
  | eq (x y : Expr)
  | mem (x : Expr) (i : Nat)
  | nand (p q : Gate)
  | negNum (p : Gate)
  | negBlock (m : Nat) (p : Gate)
  deriving Countable

/-- Two-sorted interpretation structure for `Expr` and `Gate`. -/
structure Algebra (I S : Type) where
  zero : I
  succ : I → I
  add : I → I → I
  mul : I → I → I
  mem : I → S → Prop

/-- Evaluate an expression in `A` under number assignment `ns`. -/
def Expr.read {I S : Type} (e : Expr) (A : Algebra I S) (ns : List I) : I :=
  match e with
  | .var i => ns[i]?.getD A.zero
  | .zero => A.zero
  | .succ x => A.succ (x.read A ns)
  | .add x y => A.add (x.read A ns) (y.read A ns)
  | .mul x y => A.mul (x.read A ns) (y.read A ns)

/-- Evaluate a gate formula in `A` under number assignment `ns` and set assignment `xs`. -/
def Gate.read {I S : Type} (g : Gate) (A : Algebra I S) (ns : List I) (xs : List S) : Prop :=
  match g with
  | .eq x y => x.read A ns = y.read A ns
  | .mem x i => ∃ X, xs[i]? = some X ∧ A.mem (x.read A ns) X
  | .nand p q => ¬ (p.read A ns xs ∧ q.read A ns xs)
  | .negNum p => ¬ ∃ i : I, p.read A (i :: ns) xs
  | .negBlock m p => ¬ ∃ ys : List S, ys.length = m ∧ p.read A ns (ys ++ xs)

/-- Block-quantifier alternation depth of a gate formula. -/
def Gate.depth : Gate → Nat
  | .eq _ _ => 0
  | .mem _ _ => 0
  | .nand p q => max p.depth q.depth
  | .negNum p => p.depth
  | .negBlock _ p => p.depth + 1

/-- Immediate Boolean and number-quantifier width before the next `negBlock`. -/
def Gate.width : Gate → Nat
  | .eq _ _ => 0
  | .mem _ _ => 0
  | .nand p q => 1 + p.width + q.width
  | .negNum p => 1 + p.width
  | .negBlock _ _ => 1

namespace Gate

/-- Classical negation via `nand`. -/
def neg (p : Gate) : Gate := .nand p p

/-- Classical conjunction via `nand`. -/
def conj (p q : Gate) : Gate := .neg (.nand p q)

/-- Classical disjunction via `nand`. -/
def disj (p q : Gate) : Gate := .nand (.neg p) (.neg q)

/-- Classical implication via `nand`. -/
def imp (p q : Gate) : Gate := .nand p (.neg q)

/-- Classical bi-implication via `conj` and `imp`. -/
def iff (p q : Gate) : Gate := .conj (.imp p q) (.imp q p)

/-- Constant true gate. -/
def truth : Gate := .eq .zero .zero

/-- Constant false gate. -/
def falsum : Gate := .neg .truth

/-- Existential number quantifier. -/
def exNum (p : Gate) : Gate := .neg (.negNum p)

/-- Universal number quantifier. -/
def allNum (p : Gate) : Gate := .negNum (.neg p)

/-- Existential block quantifier of length `m`. -/
def exBlock (m : Nat) (p : Gate) : Gate := .neg (.negBlock m p)

/-- Universal block quantifier of length `m`. -/
def allBlock (m : Nat) (p : Gate) : Gate := .negBlock m (.neg p)

section Semantics

variable {I S : Type} (A : Algebra I S) (ns : List I) (xs : List S)

@[simp] theorem read_neg (p : Gate) :
    p.neg.read A ns xs ↔ ¬ p.read A ns xs := by
  simp [neg, read]

@[simp] theorem read_conj (p q : Gate) :
    (p.conj q).read A ns xs ↔ p.read A ns xs ∧ q.read A ns xs := by
  simp [conj, read]

@[simp] theorem read_disj (p q : Gate) :
    (p.disj q).read A ns xs ↔ p.read A ns xs ∨ q.read A ns xs := by
  simp only [disj, read, read_neg]
  tauto

@[simp] theorem read_imp (p q : Gate) :
    (p.imp q).read A ns xs ↔ (p.read A ns xs → q.read A ns xs) := by
  simp only [imp, read, read_neg]
  tauto

@[simp] theorem read_iff (p q : Gate) :
    (p.iff q).read A ns xs ↔ (p.read A ns xs ↔ q.read A ns xs) := by
  simp only [iff, read_conj, read_imp]
  tauto

@[simp] theorem read_truth :
    truth.read A ns xs ↔ True := by
  simp [truth, read]

@[simp] theorem read_falsum :
    falsum.read A ns xs ↔ False := by
  simp [falsum]

@[simp] theorem read_exNum (p : Gate) :
    p.exNum.read A ns xs ↔ ∃ i : I, p.read A (i :: ns) xs := by
  simp [exNum, read]

@[simp] theorem read_allNum (p : Gate) :
    p.allNum.read A ns xs ↔ ∀ i : I, p.read A (i :: ns) xs := by
  simp [allNum, read]

@[simp] theorem read_exBlock (m : Nat) (p : Gate) :
    (exBlock m p).read A ns xs ↔ ∃ ys : List S, ys.length = m ∧ p.read A ns (ys ++ xs) := by
  simp [exBlock, read]

@[simp] theorem read_allBlock (m : Nat) (p : Gate) :
    (allBlock m p).read A ns xs ↔ ∀ ys : List S, ys.length = m → p.read A ns (ys ++ xs) := by
  simp [allBlock, read]

end Semantics

@[simp] theorem depth_neg (p : Gate) :
    p.neg.depth = p.depth := by
  simp [neg, depth]

@[simp] theorem depth_conj (p q : Gate) :
    (p.conj q).depth = max p.depth q.depth := by
  simp [conj, depth]

@[simp] theorem depth_disj (p q : Gate) :
    (p.disj q).depth = max p.depth q.depth := by
  simp [disj, depth]

@[simp] theorem depth_imp (p q : Gate) :
    (p.imp q).depth = max p.depth q.depth := by
  simp [imp, depth]

@[simp] theorem depth_iff (p q : Gate) :
    (p.iff q).depth = max p.depth q.depth := by
  simp [iff, Nat.max_comm]

@[simp] theorem depth_truth :
    truth.depth = 0 := rfl

@[simp] theorem depth_falsum :
    falsum.depth = 0 := by
  simp [falsum]

@[simp] theorem depth_exNum (p : Gate) :
    p.exNum.depth = p.depth := by
  simp [exNum, depth]

@[simp] theorem depth_allNum (p : Gate) :
    p.allNum.depth = p.depth := by
  simp [allNum, depth]

@[simp] theorem depth_exBlock (m : Nat) (p : Gate) :
    (exBlock m p).depth = p.depth + 1 := by
  simp [exBlock, depth]

@[simp] theorem depth_allBlock (m : Nat) (p : Gate) :
    (allBlock m p).depth = p.depth + 1 := by
  simp [allBlock, depth]

end Gate

/-- Algebra induced by a model of the two-sorted arithmetic signature. -/
def algebra (M : Structure.{0, 0, 0, 0} sig) :
    Algebra (DiagramColumns.Num M) (DiagramColumns.Real M) where
  zero := DiagramColumns.zero M
  succ := DiagramColumns.succ
  add x y := M.funcInterp .add (.cons x (.cons y .nil))
  mul x y := M.funcInterp .mul (.cons x (.cons y .nil))
  mem := DiagramColumns.member

/-- Standard natural-number algebra paired with an arbitrary second sort and membership predicate. -/
def natAlgebra {X : Type} (P : Nat → X → Prop) : Algebra Nat X where
  zero := 0
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul
  mem := P

/-- Evaluating an expression in `natAlgebra P` does not depend on the second sort `X` or `P`. -/
theorem Expr.read_nat_independent (e : Expr) {X Y : Type}
    (P : Nat → X → Prop) (Q : Nat → Y → Prop) (ns : List Nat) :
    e.read (natAlgebra P) ns = e.read (natAlgebra Q) ns := by
  induction e with
  | var i => rfl
  | zero => rfl
  | succ x ih => exact congrArg Nat.succ ih
  | add x y ihx ihy => exact congrArg₂ Nat.add ihx ihy
  | mul x y ihx ihy => exact congrArg₂ Nat.mul ihx ihy

end Z2BMS.Logic
