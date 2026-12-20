import Z2BMS.Logic.Gate
import Fragment

/-!
# Compiling bounded-prefix arithmetic formulas to gates

Flattens typed bound and free variable contexts separately for numbers and sets
(bound variables before free variables, preserving de Bruijn order within each
sort), compiles arithmetical matrices to depth-zero `Gate` formulas, and
compiles `BMSBounds.Prefix u n φ` formulas to uniform `Gate` formulas of block
alternation depth at most `n` by grouping consecutive set binders of the same
polarity.
-/

set_option autoImplicit false

namespace Z2BMS.Logic

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)

/-- Number of number-sorted slots in a sort context. -/
def numCount : SortContext sig → Nat
  | [] => 0
  | .num :: Γ => numCount Γ + 1
  | .set :: Γ => numCount Γ

/-- Number of set-sorted slots in a sort context. -/
def setCount : SortContext sig → Nat
  | [] => 0
  | .num :: Γ => setCount Γ
  | .set :: Γ => setCount Γ + 1

/-- Project a typed variable to its de Bruijn index among slots of the same sort. -/
def varIndex {Γ : SortContext sig} {s : SortName} : Variable Γ s → Nat
  | .here => 0
  | .there (t := t) v =>
    match t, s with
    | .num, .num | .set, .set => varIndex v + 1
    | .num, .set | .set, .num => varIndex v

/-- Extract all number values from a typed assignment in context order. -/
def numList {M : Structure.{0, 0, 0, 0} sig} :
    {Γ : SortContext sig} → Assignment M Γ → List (DiagramColumns.Num M)
  | [], _ => []
  | .num :: _, α => α .here :: numList (fun v => α (.there v))
  | .set :: _, α => numList (fun v => α (.there v))

/-- Extract all set values from a typed assignment in context order. -/
def setList {M : Structure.{0, 0, 0, 0} sig} :
    {Γ : SortContext sig} → Assignment M Γ → List (DiagramColumns.Real M)
  | [], _ => []
  | .num :: _, α => setList (fun v => α (.there v))
  | .set :: _, α => α .here :: setList (fun v => α (.there v))

/-- Flatten bound then free number slots of `η`, preserving order. -/
def numbers {M : Structure.{0, 0, 0, 0} sig} {B F : SortContext sig}
    (η : Env M B F) : List (DiagramColumns.Num M) :=
  numList η.boundVal ++ numList η.freeVal

/-- Flatten bound then free set slots of `η`, preserving order. -/
def sets {M : Structure.{0, 0, 0, 0} sig} {B F : SortContext sig}
    (η : Env M B F) : List (DiagramColumns.Real M) :=
  setList η.boundVal ++ setList η.freeVal

section ContextEquations

variable {M : Structure.{0, 0, 0, 0} sig} {B F : SortContext sig}

@[simp] theorem numList_length {Γ : SortContext sig} (α : Assignment M Γ) :
    (numList α).length = numCount Γ := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih =>
    cases t <;> simp [numList, numCount, ih]

@[simp] theorem setList_length {Γ : SortContext sig} (α : Assignment M Γ) :
    (setList α).length = setCount Γ := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih =>
    cases t <;> simp [setList, setCount, ih]

@[simp] theorem varIndex_lt_numCount {Γ : SortContext sig} :
    (v : Variable Γ SortName.num) → varIndex v < numCount Γ
  | .here => by simp [varIndex, numCount]
  | .there (t := SortName.num) v => by
    simpa [varIndex, numCount] using Nat.succ_lt_succ (varIndex_lt_numCount v)
  | .there (t := SortName.set) v => by
    simpa [varIndex, numCount] using varIndex_lt_numCount v

@[simp] theorem varIndex_lt_setCount {Γ : SortContext sig} :
    (v : Variable Γ SortName.set) → varIndex v < setCount Γ
  | .here => by simp [varIndex, setCount]
  | .there (t := SortName.num) v => by
    simpa [varIndex, setCount] using varIndex_lt_setCount v
  | .there (t := SortName.set) v => by
    simpa [varIndex, setCount] using Nat.succ_lt_succ (varIndex_lt_setCount v)

private theorem numList_getElem?_aux {Γ : SortContext sig} :
    (v : Variable Γ SortName.num) → (α : Assignment M Γ) →
      (numList α)[varIndex v]? = some (α v)
  | .here, _ => rfl
  | .there (t := SortName.num) v, α => by
    simpa [varIndex, numList] using numList_getElem?_aux v (fun w => α (.there w))
  | .there (t := SortName.set) v, α => by
    simpa [varIndex, numList] using numList_getElem?_aux v (fun w => α (.there w))

private theorem setList_getElem?_aux {Γ : SortContext sig} :
    (v : Variable Γ SortName.set) → (α : Assignment M Γ) →
      (setList α)[varIndex v]? = some (α v)
  | .here, _ => rfl
  | .there (t := SortName.num) v, α => by
    simpa [varIndex, setList] using setList_getElem?_aux v (fun w => α (.there w))
  | .there (t := SortName.set) v, α => by
    simpa [varIndex, setList] using setList_getElem?_aux v (fun w => α (.there w))

@[simp] theorem numList_getElem?_varIndex {Γ : SortContext sig} (α : Assignment M Γ)
    (v : Variable Γ SortName.num) :
    (numList α)[varIndex v]? = some (α v) :=
  numList_getElem?_aux v α

@[simp] theorem setList_getElem?_varIndex {Γ : SortContext sig} (α : Assignment M Γ)
    (v : Variable Γ SortName.set) :
    (setList α)[varIndex v]? = some (α v) :=
  setList_getElem?_aux v α

theorem numbers_getElem?_bound (η : Env M B F) (v : Variable B SortName.num) :
    (numbers η)[varIndex v]? = some (η.boundVal v) := by
  rw [numbers, List.getElem?_append_left (by simp)]
  exact numList_getElem?_varIndex η.boundVal v

theorem numbers_getElem?_free (η : Env M B F) (v : Variable F SortName.num) :
    (numbers η)[numCount B + varIndex v]? = some (η.freeVal v) := by
  rw [numbers, List.getElem?_append_right (by simp)]
  have hsub : numCount B + varIndex v - (numList η.boundVal).length = varIndex v := by
    simp
  rw [hsub]
  exact numList_getElem?_varIndex η.freeVal v

theorem sets_getElem?_bound (η : Env M B F) (v : Variable B SortName.set) :
    (sets η)[varIndex v]? = some (η.boundVal v) := by
  rw [sets, List.getElem?_append_left (by simp)]
  exact setList_getElem?_varIndex η.boundVal v

theorem sets_getElem?_free (η : Env M B F) (v : Variable F SortName.set) :
    (sets η)[setCount B + varIndex v]? = some (η.freeVal v) := by
  rw [sets, List.getElem?_append_right (by simp)]
  have hsub : setCount B + varIndex v - (setList η.boundVal).length = varIndex v := by
    simp
  rw [hsub]
  exact setList_getElem?_varIndex η.freeVal v

@[simp] theorem numbers_empty :
    numbers (Env.empty (M := M)) = [] := rfl

@[simp] theorem sets_empty :
    sets (Env.empty (M := M)) = [] := rfl

@[simp] theorem numbers_pushBound_num (η : Env M B F) (x : DiagramColumns.Num M) :
    numbers (η.pushBound (sort := SortName.num) x) = x :: numbers η := rfl

@[simp] theorem numbers_pushBound_set (η : Env M B F) (X : DiagramColumns.Real M) :
    numbers (η.pushBound (sort := SortName.set) X) = numbers η := rfl

@[simp] theorem sets_pushBound_num (η : Env M B F) (x : DiagramColumns.Num M) :
    sets (η.pushBound (sort := SortName.num) x) = sets η := rfl

@[simp] theorem sets_pushBound_set (η : Env M B F) (X : DiagramColumns.Real M) :
    sets (η.pushBound (sort := SortName.set) X) = X :: sets η := rfl

@[simp] theorem numbers_pushFree_num (η : Env M [] F) (x : DiagramColumns.Num M) :
    numbers (η.pushFree (sort := SortName.num) x) = x :: numbers η := rfl

@[simp] theorem numbers_pushFree_set (η : Env M [] F) (X : DiagramColumns.Real M) :
    numbers (η.pushFree (sort := SortName.set) X) = numbers η := rfl

@[simp] theorem sets_pushFree_num (η : Env M [] F) (x : DiagramColumns.Num M) :
    sets (η.pushFree (sort := SortName.num) x) = sets η := rfl

@[simp] theorem sets_pushFree_set (η : Env M [] F) (X : DiagramColumns.Real M) :
    sets (η.pushFree (sort := SortName.set) X) = X :: sets η := rfl

end ContextEquations

/-- Compile any typed term: number terms to `Expr`, set terms to flattened indices. -/
private def compileTerm {B F : SortContext sig} :
    {s : SortName} → Term sig B F s →
      match s with | SortName.num => Expr | SortName.set => Nat
  | SortName.num, .bvar v => .var (varIndex v)
  | SortName.set, .bvar v => varIndex v
  | SortName.num, .fvar v => .var (numCount B + varIndex v)
  | SortName.set, .fvar v => setCount B + varIndex v
  | _, .app Func.zero .nil => .zero
  | _, .app Func.succ (.cons x .nil) => .succ (compileTerm x)
  | _, .app Func.add (.cons x (.cons y .nil)) => .add (compileTerm x) (compileTerm y)
  | _, .app Func.mul (.cons x (.cons y .nil)) => .mul (compileTerm x) (compileTerm y)

/-- Compile a number-sorted term to an arithmetic gate expression. -/
def compileNumTerm {B F : SortContext sig} (t : Term sig B F SortName.num) : Expr :=
  compileTerm t

/-- Compile a set-sorted term to its flattened set-variable index. -/
def compileSetVar {B F : SortContext sig} (t : Term sig B F SortName.set) : Nat :=
  compileTerm t

private theorem eval_compileTerm {M : Structure.{0, 0, 0, 0} sig} {B F : SortContext sig}
    (η : Env M B F) :
    {s : SortName} → (t : Term sig B F s) →
      match s, t with
      | SortName.num, t => (compileTerm t).read (algebra M) (numbers η) = t.eval η
      | SortName.set, t => (sets η)[compileTerm t]? = some (t.eval η)
  | SortName.num, .bvar v => by
    simp [compileTerm, Expr.read, numbers_getElem?_bound, Term.eval]
  | SortName.set, .bvar v => sets_getElem?_bound η v
  | SortName.num, .fvar v => by
    simp [compileTerm, Expr.read, numbers_getElem?_free, Term.eval]
  | SortName.set, .fvar v => sets_getElem?_free η v
  | _, .app Func.zero .nil => rfl
  | _, .app Func.succ (.cons x .nil) =>
    congrArg DiagramColumns.succ (eval_compileTerm η x)
  | _, .app Func.add (.cons x (.cons y .nil)) =>
    congrArg₂ (algebra M).add (eval_compileTerm η x) (eval_compileTerm η y)
  | _, .app Func.mul (.cons x (.cons y .nil)) =>
    congrArg₂ (algebra M).mul (eval_compileTerm η x) (eval_compileTerm η y)

theorem eval_compileNumTerm {M : Structure.{0, 0, 0, 0} sig} {B F : SortContext sig}
    (η : Env M B F) (t : Term sig B F SortName.num) :
    (compileNumTerm t).read (algebra M) (numbers η) = t.eval η :=
  eval_compileTerm η t

theorem eval_compileSetVar {M : Structure.{0, 0, 0, 0} sig} {B F : SortContext sig}
    (η : Env M B F) (t : Term sig B F SortName.set) :
    (sets η)[compileSetVar t]? = some (t.eval η) :=
  eval_compileTerm η t

/-- Compile an arithmetical matrix to a depth-zero gate formula. -/
def compileArith {B F : SortContext sig} :
    (φ : Formula sig B F) → BMSBounds.ArithMatrix φ → Gate
  | .falsum, _ => .falsum
  | .truth, _ => .truth
  | .rel () (.cons x (.cons X .nil)), _ => .mem (compileNumTerm x) (compileSetVar X)
  | .equal (sort := SortName.num) x y, _ => .eq (compileNumTerm x) (compileNumTerm y)
  | .equal (sort := SortName.set) _ _, h => nomatch h
  | .neg a, h => .neg (compileArith a h)
  | .conj a b, h => .conj (compileArith a h.1) (compileArith b h.2)
  | .disj a b, h => .disj (compileArith a h.1) (compileArith b h.2)
  | .imp a b, h => .imp (compileArith a h.1) (compileArith b h.2)
  | .iff a b, h => .iff (compileArith a h.1) (compileArith b h.2)
  | .forallE SortName.num a, h => .allNum (compileArith a h.2)
  | .forallE SortName.set _, h => nomatch h.1
  | .existsE SortName.num a, h => .exNum (compileArith a h.2)
  | .existsE SortName.set _, h => nomatch h.1

theorem depth_compileArith {B F : SortContext sig}
    (φ : Formula sig B F) (h : BMSBounds.ArithMatrix φ) :
    (compileArith φ h).depth = 0 := by
  match φ with
  | .falsum => simp [compileArith]
  | .truth => simp [compileArith]
  | .rel () (.cons x (.cons X .nil)) => simp [compileArith, Gate.depth]
  | .equal (sort := SortName.num) x y => simp [compileArith, Gate.depth]
  | .equal (sort := SortName.set) _ _ => nomatch h
  | .neg a => simp [compileArith, depth_compileArith a h]
  | .conj a b => simp [compileArith, depth_compileArith a h.1, depth_compileArith b h.2]
  | .disj a b => simp [compileArith, depth_compileArith a h.1, depth_compileArith b h.2]
  | .imp a b => simp [compileArith, depth_compileArith a h.1, depth_compileArith b h.2]
  | .iff a b => simp [compileArith, depth_compileArith a h.1, depth_compileArith b h.2]
  | .forallE SortName.num a => simp [compileArith, depth_compileArith a h.2]
  | .forallE SortName.set _ => nomatch h.1
  | .existsE SortName.num a => simp [compileArith, depth_compileArith a h.2]
  | .existsE SortName.set _ => nomatch h.1

theorem read_compileArith {M : Structure.{0, 0, 0, 0} sig} {B F : SortContext sig}
    (η : Env M B F) (φ : Formula sig B F) (h : BMSBounds.ArithMatrix φ) :
    (compileArith φ h).read (algebra M) (numbers η) (sets η) ↔ φ.satisfies η := by
  match φ with
  | .falsum => simp [compileArith, Formula.satisfies]
  | .truth => simp [compileArith, Formula.satisfies]
  | .rel () (.cons x (.cons X .nil)) =>
    simp only [compileArith, Gate.read, eval_compileNumTerm, eval_compileSetVar,
      Option.some.injEq, exists_eq_left', Formula.satisfies, Arguments.eval]
    rfl
  | .equal (sort := SortName.num) x y =>
    simp only [compileArith, Gate.read, eval_compileNumTerm, Formula.satisfies]
  | .equal (sort := SortName.set) _ _ => nomatch h
  | .neg a =>
    simp only [compileArith, Gate.read_neg, read_compileArith η a h, Formula.satisfies]
  | .conj a b =>
    simp only [compileArith, Gate.read_conj, read_compileArith η a h.1,
      read_compileArith η b h.2, Formula.satisfies]
  | .disj a b =>
    simp only [compileArith, Gate.read_disj, read_compileArith η a h.1,
      read_compileArith η b h.2, Formula.satisfies]
  | .imp a b =>
    simp only [compileArith, Gate.read_imp, read_compileArith η a h.1,
      read_compileArith η b h.2, Formula.satisfies]
  | .iff a b =>
    simp only [compileArith, Gate.read_iff, read_compileArith η a h.1,
      read_compileArith η b h.2, Formula.satisfies]
  | .forallE SortName.num a =>
    simp only [compileArith, Gate.read_allNum, Formula.satisfies]
    refine forall_congr' fun i => ?_
    simpa [numbers_pushBound_num, sets_pushBound_num] using
      read_compileArith (η.pushBound i) a h.2
  | .forallE SortName.set _ => nomatch h.1
  | .existsE SortName.num a =>
    simp only [compileArith, Gate.read_exNum, Formula.satisfies]
    refine exists_congr fun i => ?_
    simpa [numbers_pushBound_num, sets_pushBound_num] using
      read_compileArith (η.pushBound i) a h.2
  | .existsE SortName.set _ => nomatch h.1

/-- Semantic reading of a gate under an outer homogeneous block of `m` set quantifiers
(`∀` for `u = true`, `∃` for `u = false`) placed ahead of `xs`. -/
private def blockRead {I S : Type} (u : Bool) (m : Nat) (g : Gate)
    (A : Algebra I S) (ns : List I) (xs : List S) : Prop :=
  if u then
    ∀ ys : List S, ys.length = m → g.read A ns (ys ++ xs)
  else
    ∃ ys : List S, ys.length = m ∧ g.read A ns (ys ++ xs)

/-- Close a block of `m` set quantifiers into a single gate node. -/
private def wrapBlock (u : Bool) (m : Nat) (g : Gate) : Gate :=
  if u then Gate.allBlock m g else Gate.exBlock m g

private theorem read_wrapBlock {I S : Type} (u : Bool) (m : Nat) (g : Gate)
    (A : Algebra I S) (ns : List I) (xs : List S) :
    (wrapBlock u m g).read A ns xs ↔ blockRead u m g A ns xs := by
  cases u <;> simp [wrapBlock, blockRead]

private theorem depth_wrapBlock (u : Bool) (m : Nat) (g : Gate) :
    (wrapBlock u m g).depth = g.depth + 1 := by
  cases u <;> simp [wrapBlock]

private theorem blockRead_zero {I S : Type} (u : Bool) (g : Gate)
    (A : Algebra I S) (ns : List I) (xs : List S) :
    blockRead u 0 g A ns xs ↔ g.read A ns xs := by
  cases u <;> simp [blockRead]

private theorem forall_length_succ {α : Type} {m : Nat} {P : List α → Prop} :
    (∀ zs : List α, zs.length = m + 1 → P zs) ↔
      ∀ x : α, ∀ ys : List α, ys.length = m → P (ys ++ [x]) := by
  constructor
  · intro h x ys hy
    exact h (ys ++ [x]) (by simp [hy])
  · intro h zs hz
    have hne : zs ≠ [] := by
      intro hnil
      simp [hnil] at hz
    have hsplit : zs.dropLast ++ [zs.getLast hne] = zs :=
      List.dropLast_append_getLast hne
    rw [← hsplit]
    exact h (zs.getLast hne) zs.dropLast (by simp [hz])

private theorem exists_length_succ {α : Type} {m : Nat} {P : List α → Prop} :
    (∃ zs : List α, zs.length = m + 1 ∧ P zs) ↔
      ∃ x : α, ∃ ys : List α, ys.length = m ∧ P (ys ++ [x]) := by
  constructor
  · rintro ⟨zs, hz, hp⟩
    have hne : zs ≠ [] := by
      intro hnil
      simp [hnil] at hz
    refine ⟨zs.getLast hne, zs.dropLast, by simp [hz], ?_⟩
    rwa [List.dropLast_append_getLast hne]
  · rintro ⟨x, ys, hy, hp⟩
    exact ⟨ys ++ [x], by simp [hy], hp⟩

private theorem closeBlockStep {u v : Bool} {k : Nat} {B F : SortContext sig}
    {φ : Formula sig B F}
    (ih : ∃ (m : Nat) (g : Gate),
      (k = 0 → m = 0) ∧
      g.depth ≤ k - 1 ∧
      ∀ (M : Structure.{0, 0, 0, 0} sig) (η : Env M B F),
        blockRead v m g (algebra M) (numbers η) (sets η) ↔ φ.satisfies η) :
    ∃ (m : Nat) (g : Gate),
      (k + 1 = 0 → m = 0) ∧
      g.depth ≤ (k + 1) - 1 ∧
      ∀ (M : Structure.{0, 0, 0, 0} sig) (η : Env M B F),
        blockRead u m g (algebra M) (numbers η) (sets η) ↔ φ.satisfies η := by
  obtain ⟨m, g, hm, hd, hs⟩ := ih
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, g, by omega, by omega, fun M η => ?_⟩
    rw [blockRead_zero]
    exact (blockRead_zero v g (algebra M) (numbers η) (sets η)).symm.trans (hs M η)
  · have hk : k ≠ 0 := fun h0 => hm0 (hm h0)
    refine ⟨0, wrapBlock v m g, by omega, by rw [depth_wrapBlock]; omega, fun M η => ?_⟩
    rw [blockRead_zero, read_wrapBlock]
    exact hs M η

private theorem compile_prefix_aux {u : Bool} {n : Nat} {B F : SortContext sig}
    {φ : Formula sig B F} (h : BMSBounds.Prefix u n φ) :
    ∃ (m : Nat) (g : Gate),
      (n = 0 → m = 0) ∧
      g.depth ≤ n - 1 ∧
      ∀ (M : Structure.{0, 0, 0, 0} sig) (η : Env M B F),
        blockRead u m g (algebra M) (numbers η) (sets η) ↔ φ.satisfies η := by
  induction h with
  | @matrix u k B F a ok =>
    refine ⟨0, compileArith a ok, fun _ => rfl, ?_, fun M η => ?_⟩
    · rw [depth_compileArith]
      exact Nat.zero_le _
    · rw [blockRead_zero]
      exact read_compileArith η a ok
  | @all k B F a _ ih =>
    obtain ⟨m, g, _, hd, hs⟩ := ih
    refine ⟨m + 1, g, by omega, hd, fun M η => ?_⟩
    simp only [blockRead, ↓reduceIte, Formula.satisfies]
    rw [forall_length_succ]
    refine forall_congr' fun X => ?_
    simpa [blockRead, numbers_pushBound_set, sets_pushBound_set, List.append_assoc] using
      hs M (η.pushBound X)
  | @ex k B F a _ ih =>
    obtain ⟨m, g, _, hd, hs⟩ := ih
    refine ⟨m + 1, g, by omega, hd, fun M η => ?_⟩
    simp only [blockRead, Bool.false_eq_true, ↓reduceIte, Formula.satisfies]
    rw [exists_length_succ]
    refine exists_congr fun X => ?_
    simpa [blockRead, numbers_pushBound_set, sets_pushBound_set, List.append_assoc] using
      hs M (η.pushBound X)
  | next _ ih => exact closeBlockStep ih
  | weaken _ ih => exact closeBlockStep ih

/-- Every `BMSBounds.Prefix u n φ` formula compiles uniformly across all
structures and environments to a `Gate` formula of depth at most `n`. -/
theorem compile_prefix {u : Bool} {n : Nat} {B F : SortContext sig}
    {φ : Formula sig B F} (h : BMSBounds.Prefix u n φ) :
    ∃ g : Gate, g.depth ≤ n ∧
      ∀ (M : Structure.{0, 0, 0, 0} sig) (η : Env M B F),
        g.read (algebra M) (numbers η) (sets η) ↔ φ.satisfies η := by
  obtain ⟨m, g, hm, hd, hs⟩ := compile_prefix_aux h
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨g, by omega, fun M η => ?_⟩
    exact (blockRead_zero u g (algebra M) (numbers η) (sets η)).symm.trans (hs M η)
  · have hn : n ≠ 0 := fun h0 => hm0 (hm h0)
    refine ⟨wrapBlock u m g, by rw [depth_wrapBlock]; omega, fun M η => ?_⟩
    rw [read_wrapBlock]
    exact hs M η

end Z2BMS.Logic
