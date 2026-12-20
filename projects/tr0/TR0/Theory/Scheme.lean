import Z2BM4.Equality

/-!
# Literal transfinite recursion scheme

First-order syntax and model-theoretic interpretation of the transfinite
recursion scheme over arbitrary internal strict well-orders in the native
two-sorted language `Item1SchemaChallenge.sig`.

An operator `a : Operator F` is an open formula in free context
`N :: N :: S :: F`, ordered as stage `i`, bit `t`, previous history `V`,
followed by arbitrary free parameters `F`. The sentence `scheme a` is the
universal closure over `F` of the literal assertion that for every domain
set `D` and relation set `R` forming an internal strict well-order on `D`,
there exists a history set `H` supported on pairs over `D` such that at
every stage `i ∈ D` there exists a set `V` coding the strict predecessors
of `i` in `H` for which column `i` of `H` agrees with `a(i, t, V, params)`.
No external well-foundedness predicate or recursion theorem is inserted into
the syntax.
-/

namespace TR0

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member pair column pairAt columnAt column_read)

/-- An object-language recursion operator with stage `i`, bit `t`,
previous history `V`, and arbitrary free parameters `F`. -/
abbrev Operator (F : SortContext sig) := OpenFormula sig (N :: N :: S :: F)

section Semantics

variable {M : Structure.{0, 0, 0, 0} sig}

/-- `R` restricted to `D` is an internal strict well-order: irreflexive,
transitive, and comparable on `D`, with every set meeting `D` having an
`R`-minimal element in `D`. No constraints are placed outside `D`, and
`D` may be empty. -/
def InternalWO (D R : Real M) : Prop :=
  (∀ i, member i D → ¬ column R i i) ∧
  (∀ i j k, member i D → member j D → member k D →
    column R i j → column R j k → column R i k) ∧
  (∀ i j, member i D → member j D →
    i = j ∨ column R i j ∨ column R j i) ∧
  (∀ X : Real M, (∃ x, member x X ∧ member x D) →
    ∃ i, member i X ∧ member i D ∧
      ∀ j, member j X → member j D → ¬ column R j i)

/-- `V` consists exactly of the coded pairs `(j, t)` with `j ∈ D`,
`column R j i`, and `column H j t`. -/
def Previous (D R H : Real M) (i : Num M) (V : Real M) : Prop :=
  ∀ c, member c V ↔
    ∃ j t, member j D ∧ column R j i ∧ c = pair j t ∧ column H j t

/-- `H` is a solution to the recursion along `(D, R)` for semantic operator
`op`: every element of `H` is a pair `(i, t)` with `i ∈ D`, and every stage
`i ∈ D` has a previous-history set `V` such that column `i` of `H` matches
`op i · V`. -/
def Solution (D R : Real M) (op : Num M → Num M → Real M → Prop)
    (H : Real M) : Prop :=
  (∀ c, member c H → ∃ i t, member i D ∧ c = pair i t) ∧
  (∀ i, member i D →
    ∃ V : Real M, Previous D R H i V ∧ ∀ t, column H i t ↔ op i t V)

/-- Semantic evaluation of `a : Operator F` under parameter environment `η`,
extending free variables by `V`, then `t`, then `i`. -/
def evalOp {F : SortContext sig} (a : Operator F) (η : Env M [] F)
    (i t : Num M) (V : Real M) : Prop :=
  a.satisfies (((η.pushFree V).pushFree t).pushFree i)

end Semantics

section Syntax

private abbrev liftN {B F : SortContext sig} {s : sig.SortSymbol}
    (t : Term sig B F s) : Term sig (N :: B) F s :=
  t.weakenBound N

private abbrev liftS {B F : SortContext sig} {s : sig.SortSymbol}
    (t : Term sig B F s) : Term sig (S :: B) F s :=
  t.weakenBound S

private abbrev b0 {B F : SortContext sig} {s : sig.SortSymbol} :
    Term sig (s :: B) F s :=
  .bvar .here

private abbrev b1 {B F : SortContext sig} {s0 s1 : sig.SortSymbol} :
    Term sig (s0 :: s1 :: B) F s1 :=
  .bvar (.there .here)

private abbrev b2 {B F : SortContext sig} {s0 s1 s2 : sig.SortSymbol} :
    Term sig (s0 :: s1 :: s2 :: B) F s2 :=
  .bvar (.there (.there .here))

private def memberAt {B F : SortContext sig}
    (x : NT B F) (Z : ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons Z .nil))

private theorem member_read {M : Structure.{0, 0, 0, 0} sig}
    {B F : SortContext sig} (η : Env M B F) (x : NT B F) (Z : ST B F) :
    (memberAt x Z).satisfies η ↔ member (x.eval η) (Z.eval η) :=
  Iff.rfl

/-- `∀ i ∈ D, ¬ column R i i`. -/
def irreflFormula {B F : SortContext sig} (D R : ST B F) : Formula sig B F :=
  .forallE N (.imp (memberAt b0 (liftN D)) (.neg (columnAt (liftN R) b0 b0)))

/-- `∀ i j k ∈ D, column R i j → column R j k → column R i k`. -/
def transFormula {B F : SortContext sig} (D R : ST B F) : Formula sig B F :=
  let D3 := liftN (liftN (liftN D))
  let R3 := liftN (liftN (liftN R))
  .forallE N (.forallE N (.forallE N
    (.imp (memberAt b2 D3)
      (.imp (memberAt b1 D3)
        (.imp (memberAt b0 D3)
          (.imp (columnAt R3 b2 b1)
            (.imp (columnAt R3 b1 b0)
              (columnAt R3 b2 b0))))))))

/-- `∀ i j ∈ D, i = j ∨ column R i j ∨ column R j i`. -/
def compFormula {B F : SortContext sig} (D R : ST B F) : Formula sig B F :=
  let D2 := liftN (liftN D)
  let R2 := liftN (liftN R)
  .forallE N (.forallE N
    (.imp (memberAt b1 D2)
      (.imp (memberAt b0 D2)
        (.disj (.equal b1 b0)
          (.disj (columnAt R2 b1 b0) (columnAt R2 b0 b1))))))

/-- `∀ X, (∃ x, x ∈ X ∧ x ∈ D) → ∃ i, i ∈ X ∧ i ∈ D ∧ ∀ j, j ∈ X → j ∈ D → ¬ column R j i`. -/
def minFormula {B F : SortContext sig} (D R : ST B F) : Formula sig B F :=
  let D2 := liftN (liftS D)
  let D3 := liftN D2
  let R3 := liftN (liftN (liftS R))
  .forallE S (.imp
    (.existsE N (.conj (memberAt b0 b1) (memberAt b0 D2)))
    (.existsE N (.conj (memberAt b0 b1) (.conj (memberAt b0 D2)
      (.forallE N (.imp (memberAt b0 b2) (.imp (memberAt b0 D3)
        (.neg (columnAt R3 b0 b1)))))))))

/-- First-order formula expressing `InternalWO D R`. -/
def internalWOFormula {B F : SortContext sig} (D R : ST B F) : Formula sig B F :=
  .conj (irreflFormula D R)
    (.conj (transFormula D R)
      (.conj (compFormula D R) (minFormula D R)))

/-- `∀ c ∈ H, ∃ i ∈ D, ∃ t, c = pair i t`. -/
def rangeFormula {B F : SortContext sig} (D H : ST B F) : Formula sig B F :=
  let D3 := liftN (liftN (liftN D))
  .forallE N (.imp (memberAt b0 (liftN H))
    (.existsE N (.existsE N (.conj (memberAt b1 D3) (.equal b2 (pairAt b1 b0))))))

/-- `∀ c, c ∈ V ↔ ∃ j ∈ D, ∃ t, column R j i ∧ c = pair j t ∧ column H j t`. -/
def previousFormula {B F : SortContext sig}
    (D R H : ST B F) (i : NT B F) (V : ST B F) : Formula sig B F :=
  let D3 := liftN (liftN (liftN D))
  let R3 := liftN (liftN (liftN R))
  let H3 := liftN (liftN (liftN H))
  let i3 := liftN (liftN (liftN i))
  .forallE N (.iff (memberAt b0 (liftN V))
    (.existsE N (.existsE N
      (.conj (memberAt b1 D3)
        (.conj (columnAt R3 b1 i3)
          (.conj (.equal b2 (pairAt b1 b0)) (columnAt H3 b1 b0)))))))

/-- Substitution replacing an operator's `(stage, bit, history)` free
variables by terms `(i, t, V)` while preserving all free parameters in `F`. -/
def operatorSubst {B F : SortContext sig}
    (i t : NT B F) (V : ST B F) :
    Substitution sig [] (N :: N :: S :: F) B F :=
  .map (fun v => nomatch v) fun v =>
    match v with
    | .here => i
    | .there v =>
      match v with
      | .here => t
      | .there v =>
        match v with
        | .here => V
        | .there p => .fvar p

/-- Apply `a : Operator F` to terms `(i, t, V)` under any bound context `B`,
keeping all free parameters `F` intact and avoiding capture under binders
inside `a`. -/
def applyOperator {B F : SortContext sig}
    (a : Operator F) (i t : NT B F) (V : ST B F) : Formula sig B F :=
  a.substitute (operatorSubst i t V)

/-- First-order formula expressing `Solution D R (evalOp a η) H`. -/
def solutionFormula {B F : SortContext sig}
    (a : Operator F) (D R H : ST B F) : Formula sig B F :=
  let D1 := liftN D
  let R1 := liftN R
  let H1 := liftN H
  let D2 := liftS D1
  let R2 := liftS R1
  let H2 := liftS H1
  let H3 := liftN H2
  .conj (rangeFormula D H)
    (.forallE N (.imp (memberAt b0 D1)
      (.existsE S (.conj (previousFormula D2 R2 H2 b1 b0)
        (.forallE N (.iff (columnAt H3 b2 b0) (applyOperator a b2 b0 b1)))))))

/-- Open body of the transfinite recursion scheme for operator `a`. -/
def schemeBody {F : SortContext sig} (a : Operator F) : OpenFormula sig F :=
  .forallE S (.forallE S
    (.imp (internalWOFormula b1 b0)
      (.existsE S (solutionFormula a b2 b1 b0))))

/-- Literal closed transfinite recursion scheme for `a : Operator F`,
universally closing all free parameters in `F`. -/
def scheme {F : SortContext sig} (a : Operator F) : Sentence sig :=
  Metatheory.Formula.forall_close (schemeBody a)

end Syntax

section Reading

variable {M : Structure.{0, 0, 0, 0} sig}

/-- Universal closure of an open formula is true in `M` iff the formula
holds under every parameter assignment. -/
theorem forall_close_trueIn_iff {F : SortContext sig} (φ : OpenFormula sig F) :
    (Metatheory.Formula.forall_close φ).TrueIn M ↔
      ∀ η : Env M [] F, φ.satisfies η := by
  induction F with
  | nil =>
    constructor
    · intro h η
      have eq : η = Env.empty := Env.empty_unique η
      exact eq ▸ h
    · intro h
      exact h Env.empty
  | cons s F ih =>
    rw [Metatheory.Formula.forall_close_cons, ih]
    constructor
    · intro h η
      let tail : Env M [] F := ⟨η.boundVal, fun v => η.freeVal (.there v)⟩
      have head :=
        (Formula.satisfies_forallFreeTop tail φ).mp (h tail)
          (η.freeVal (.here : Variable (s :: F) s))
      have eq : tail.pushFree (η.freeVal (.here : Variable (s :: F) s)) = η :=
        Env.ext (fun v => nomatch v) (fun v => by cases v <;> rfl)
      exact eq ▸ head
    · intro h tail
      exact (Formula.satisfies_forallFreeTop tail φ).mpr
        (fun x => h (tail.pushFree x))

theorem irrefl_read {B F : SortContext sig} (η : Env M B F) (D R : ST B F) :
    (irreflFormula D R).satisfies η ↔
      ∀ i, member i (D.eval η) → ¬ column (R.eval η) i i := by
  simp only [irreflFormula, Formula.satisfies, member_read, column_read,
    liftN, b0, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]

theorem trans_read {B F : SortContext sig} (η : Env M B F) (D R : ST B F) :
    (transFormula D R).satisfies η ↔
      ∀ i j k, member i (D.eval η) → member j (D.eval η) → member k (D.eval η) →
        column (R.eval η) i j → column (R.eval η) j k → column (R.eval η) i k := by
  simp only [transFormula, Formula.satisfies, member_read, column_read,
    liftN, b0, b1, b2, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]

theorem comp_read {B F : SortContext sig} (η : Env M B F) (D R : ST B F) :
    (compFormula D R).satisfies η ↔
      ∀ i j, member i (D.eval η) → member j (D.eval η) →
        i = j ∨ column (R.eval η) i j ∨ column (R.eval η) j i := by
  simp only [compFormula, Formula.satisfies, member_read, column_read,
    liftN, b0, b1, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]

theorem min_read {B F : SortContext sig} (η : Env M B F) (D R : ST B F) :
    (minFormula D R).satisfies η ↔
      ∀ X : Real M, (∃ x, member x X ∧ member x (D.eval η)) →
        ∃ i, member i X ∧ member i (D.eval η) ∧
          ∀ j, member j X → member j (D.eval η) → ¬ column (R.eval η) j i := by
  simp only [minFormula, Formula.satisfies, member_read, column_read,
    liftN, liftS, b0, b1, b2, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]

/-- Reading of `internalWOFormula` in an arbitrary model and environment. -/
theorem internalWO_read {B F : SortContext sig}
    (η : Env M B F) (D R : ST B F) :
    (internalWOFormula D R).satisfies η ↔ InternalWO (D.eval η) (R.eval η) := by
  simp only [internalWOFormula, InternalWO, Formula.satisfies,
    irrefl_read, trans_read, comp_read, min_read]

theorem range_read {B F : SortContext sig} (η : Env M B F) (D H : ST B F) :
    (rangeFormula D H).satisfies η ↔
      ∀ c, member c (H.eval η) → ∃ i t, member i (D.eval η) ∧ c = pair i t := by
  simp only [rangeFormula, Formula.satisfies, member_read,
    liftN, b0, b1, b2, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]
  rfl

/-- Reading of `previousFormula` in an arbitrary model and environment. -/
theorem previous_read {B F : SortContext sig}
    (η : Env M B F) (D R H : ST B F) (i : NT B F) (V : ST B F) :
    (previousFormula D R H i V).satisfies η ↔
      Previous (D.eval η) (R.eval η) (H.eval η) (i.eval η) (V.eval η) := by
  simp only [previousFormula, Previous, Formula.satisfies, member_read, column_read,
    liftN, b0, b1, b2, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]
  rfl

/-- Reading of `applyOperator` via the satisfaction substitution lemma. -/
theorem applyOperator_read {B F : SortContext sig}
    (a : Operator F) (η : Env M B F) (i t : NT B F) (V : ST B F) :
    (applyOperator a i t V).satisfies η ↔
      evalOp a ⟨Assignment.empty, η.freeVal⟩ (i.eval η) (t.eval η) (V.eval η) := by
  rw [applyOperator, Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e : Env M [] (N :: N :: S :: F) => a.satisfies e)
  apply Env.ext
  · intro _ v
    exact nomatch v
  · intro _ v
    cases v with
    | here => rfl
    | there v =>
      cases v with
      | here => rfl
      | there v =>
        cases v with
        | here => rfl
        | there p => rfl

/-- Reading of `solutionFormula` in an arbitrary model and environment. -/
theorem solution_read {B F : SortContext sig}
    (a : Operator F) (η : Env M B F) (D R H : ST B F) :
    (solutionFormula a D R H).satisfies η ↔
      Solution (D.eval η) (R.eval η)
        (evalOp a ⟨Assignment.empty, η.freeVal⟩) (H.eval η) := by
  simp only [solutionFormula, Solution, Formula.satisfies, range_read,
    member_read, previous_read, column_read, applyOperator_read,
    liftN, liftS, b0, b1, b2, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]

/-- Reading of `schemeBody` under a parameter environment `η`. -/
theorem schemeBody_read {F : SortContext sig}
    (a : Operator F) (η : Env M [] F) :
    (schemeBody a).satisfies η ↔
      ∀ D R : Real M, InternalWO D R →
        ∃ H : Real M, Solution D R (evalOp a η) H := by
  have hη : (⟨Assignment.empty, η.freeVal⟩ : Env M [] F) = η :=
    Env.ext (fun v => nomatch v) (fun _ => rfl)
  simp only [schemeBody, Formula.satisfies, internalWO_read, solution_read,
    b0, b1, b2, Term.eval, Env.pushBound, Assignment.push, hη]

/-- Interpretation of the literal transfinite recursion scheme in an arbitrary
`sig`-structure `M` (in particular, any Henkin model). -/
theorem scheme_iff {F : SortContext sig} (a : Operator F) :
    (scheme a).TrueIn M ↔
      ∀ (η : Env M [] F) (D R : Real M), InternalWO D R →
        ∃ H : Real M, Solution D R (evalOp a η) H := by
  rw [scheme, forall_close_trueIn_iff]
  exact forall_congr' (schemeBody_read a)

end Reading

end TR0
