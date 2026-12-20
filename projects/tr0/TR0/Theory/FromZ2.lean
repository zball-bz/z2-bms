import TR0.Theory.Glue
import TR0.Theory.System

/-!
# Soundness of transfinite recursion in arbitrary models of `Z₂`

Proves that every model `M` of full second-order arithmetic `Z₂` satisfies
every transfinite recursion theory `TR0.theory n`, with no external
well-foundedness assumption on internal well-orders.

For any operator `a : Operator F`, parameter environment `η`, and sets
`D R : Real M`, all five comprehension instances required by
`TR0.Glue.Closure D R (evalOp a η)` are built explicitly as object-language
formulas (reusing `previousFormula`, `applyOperator`, and their satisfaction
lemmas from `TR0.Theory.Scheme`) and discharged via `Z2.comprehension` and
`Z2BM4.DiagramColumns.comprehension_read`. Gluing uses `TR0.Glue.solve`
together with pairing injectivity (`Z2BM4.DiagramPairing.injective`) and
`Z2.extensionality`.
-/

namespace TR0

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member pair column pairAt columnAt column_read comprehension_read)

section Helpers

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

private abbrev f0 {B F : SortContext sig} {s : sig.SortSymbol} :
    Term sig B (s :: F) s :=
  .fvar .here

private abbrev f1 {B F : SortContext sig} {s0 s1 : sig.SortSymbol} :
    Term sig B (s0 :: s1 :: F) s1 :=
  .fvar (.there .here)

private abbrev f2 {B F : SortContext sig} {s0 s1 s2 : sig.SortSymbol} :
    Term sig B (s0 :: s1 :: s2 :: F) s2 :=
  .fvar (.there (.there .here))

private abbrev f3 {B F : SortContext sig} {s0 s1 s2 s3 : sig.SortSymbol} :
    Term sig B (s0 :: s1 :: s2 :: s3 :: F) s3 :=
  .fvar (.there (.there (.there .here)))

private abbrev f4 {B F : SortContext sig} {s0 s1 s2 s3 s4 : sig.SortSymbol} :
    Term sig B (s0 :: s1 :: s2 :: s3 :: s4 :: F) s4 :=
  .fvar (.there (.there (.there (.there .here))))

private def memberAt {B F : SortContext sig}
    (x : NT B F) (Z : ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons Z .nil))

private theorem member_read {M : Structure.{0, 0, 0, 0} sig}
    {B F : SortContext sig} (η : Env M B F) (x : NT B F) (Z : ST B F) :
    (memberAt x Z).satisfies η ↔ member (x.eval η) (Z.eval η) :=
  Iff.rfl

/-- Insert one unused free parameter of sort `s` immediately after the
`(stage, bit, history)` variables of an operator. -/
private def opConsSubst {F : SortContext sig} (s : sig.SortSymbol) :
    Substitution sig [] (N :: N :: S :: F) [] (N :: N :: S :: s :: F) :=
  .map (fun v => nomatch v) fun v =>
    match v with
    | .here => .fvar .here
    | .there v =>
      match v with
      | .here => .fvar (.there .here)
      | .there v =>
        match v with
        | .here => .fvar (.there (.there .here))
        | .there p => .fvar (.there (.there (.there (.there p))))

private def opCons {F : SortContext sig} (s : sig.SortSymbol) (a : Operator F) :
    Operator (s :: F) :=
  a.substitute (opConsSubst s)

private theorem evalOp_opCons {M : Structure.{0, 0, 0, 0} sig} {F : SortContext sig}
    (s : sig.SortSymbol) (a : Operator F) (η : Env M [] F) (x : M.Carrier s)
    (i t : Num M) (V : Real M) :
    evalOp (opCons s a) (η.pushFree x) i t V ↔ evalOp a η i t V := by
  rw [evalOp, evalOp, opCons, Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e : Env M [] (N :: N :: S :: F) => a.satisfies e)
  apply Env.ext
  · intro _ v; exact nomatch v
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

/-- First-order formula expressing `Glue.Stage D R (evalOp a η) H i`. -/
private def stageFormula {B F : SortContext sig}
    (a : Operator F) (D R H : ST B F) (i : NT B F) : Formula sig B F :=
  let D1 := liftS D
  let R1 := liftS R
  let H1 := liftS H
  let i1 := liftS i
  let H2 := liftN H1
  let i2 := liftN i1
  .existsE S (.conj (previousFormula D1 R1 H1 i1 b0)
    (.forallE N (.iff (columnAt H2 i2 b0) (applyOperator a i2 b0 b1))))

private theorem stage_read {M : Structure.{0, 0, 0, 0} sig}
    {B F : SortContext sig} (a : Operator F) (η : Env M B F)
    (D R H : ST B F) (i : NT B F) :
    (stageFormula a D R H i).satisfies η ↔
      Glue.Stage (D.eval η) (R.eval η)
        (evalOp a ⟨Assignment.empty, η.freeVal⟩) (H.eval η) (i.eval η) := by
  simp only [stageFormula, Glue.Stage, Formula.satisfies, previous_read,
    column_read, applyOperator_read, liftN, liftS, b0, b1, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]

/-- First-order formula expressing `Glue.Through D R (evalOp a η) H i`,
bounding the stage quantifier by `j ≤ i` while keeping the full domain `D`
inside `previousFormula`. -/
private def throughFormula {B F : SortContext sig}
    (a : Operator F) (D R H : ST B F) (i : NT B F) : Formula sig B F :=
  let D1 := liftN D
  let R1 := liftN R
  let H1 := liftN H
  let i1 := liftN i
  .forallE N (.imp (memberAt b0 D1)
    (.imp (.disj (columnAt R1 b0 i1) (.equal b0 i1))
      (stageFormula a D1 R1 H1 b0)))

private theorem through_read {M : Structure.{0, 0, 0, 0} sig}
    {B F : SortContext sig} (a : Operator F) (η : Env M B F)
    (D R H : ST B F) (i : NT B F) :
    (throughFormula a D R H i).satisfies η ↔
      Glue.Through (D.eval η) (R.eval η)
        (evalOp a ⟨Assignment.empty, η.freeVal⟩) (H.eval η) (i.eval η) := by
  simp only [throughFormula, Glue.Through, Formula.satisfies, member_read,
    column_read, stage_read, liftN, b0, Term.eval_weakenBound]
  simp only [Term.eval, Env.pushBound, Assignment.push]

/-- Comprehension body for `Glue.Closure.diff` with free context `(i, H, K)`. -/
private def diffBody : OpenFormula sig [N, S, S] :=
  .existsE N (.neg (.iff
    (columnAt (liftN f1) (liftN f0) b0)
    (columnAt (liftN f2) (liftN f0) b0)))

/-- Comprehension body for `Glue.Closure.previous` with free context `(c, i, H, R, D)`. -/
private def previousBody : OpenFormula sig [N, N, S, S, S] :=
  let c2 := liftN (liftN f0)
  let i2 := liftN (liftN f1)
  let H2 := liftN (liftN f2)
  let R2 := liftN (liftN f3)
  let D2 := liftN (liftN f4)
  .existsE N (.existsE N
    (.conj (memberAt b1 D2)
      (.conj (columnAt R2 b1 i2)
        (.conj (.equal c2 (pairAt b1 b0)) (columnAt H2 b1 b0)))))

/-- Comprehension body for `Glue.Closure.unsolved` with free context `(i, D, R, ...)`. -/
private def unsolvedBody {F : SortContext sig} (a : Operator F) :
    OpenFormula sig (N :: S :: S :: F) :=
  .neg (.existsE S (throughFormula (opCons N (opCons S (opCons S a)))
    (liftS f1) (liftS f2) b0 (liftS f0)))

/-- Comprehension body for `Glue.Closure.union` with free context `(c, D, R, ...)`. -/
private def unionBody {F : SortContext sig} (a : Operator F) :
    OpenFormula sig (N :: S :: S :: F) :=
  let c2 := liftN (liftN f0)
  let D2 := liftN (liftN f1)
  let R2 := liftN (liftN f2)
  .existsE N (.existsE N
    (.conj (memberAt b1 D2)
      (.conj (.equal c2 (pairAt b1 b0))
        (.existsE S (.conj
          (throughFormula (opCons N (opCons S (opCons S a)))
            (liftS D2) (liftS R2) b0 (liftS b1))
          (columnAt b0 (liftS b1) (liftS b0)))))))

/-- Comprehension body for `Glue.Closure.extend` with free context `(c, i, V, ...)`. -/
private def extendBody {F : SortContext sig} (a : Operator F) :
    OpenFormula sig (N :: N :: S :: F) :=
  .disj (memberAt f0 f2)
    (.existsE N (.conj
      (.equal (liftN f0) (pairAt (liftN f1) b0))
      (applyOperator (opCons N (opCons N (opCons S a))) (liftN f1) b0 (liftN f2))))

private theorem op_unsolved_eval {M : Structure.{0, 0, 0, 0} sig} {F : SortContext sig}
    (a : Operator F) (η : Env M [] F) (D R : Real M) (i : Num M)
    (j t : Num M) (V : Real M) :
    evalOp (opCons N (opCons S (opCons S a)))
      (((η.pushFree R).pushFree D).pushFree i) j t V ↔
    evalOp a η j t V := by
  rw [evalOp_opCons, evalOp_opCons, evalOp_opCons]

private theorem op_extend_eval {M : Structure.{0, 0, 0, 0} sig} {F : SortContext sig}
    (a : Operator F) (η : Env M [] F) (V : Real M) (i c : Num M)
    (j t : Num M) (W : Real M) :
    evalOp (opCons N (opCons N (opCons S a)))
      (((η.pushFree V).pushFree i).pushFree c) j t W ↔
    evalOp a η j t W := by
  rw [evalOp_opCons, evalOp_opCons, evalOp_opCons]

private theorem env_empty_free {M : Structure.{0, 0, 0, 0} sig} {F : SortContext sig}
    (η : Env M [] F) :
    (⟨Assignment.empty, η.freeVal⟩ : Env M [] F) = η :=
  Env.ext (fun v => nomatch v) (fun _ => rfl)

/-- Every model of `Z₂` satisfies all five comprehension hypotheses of
`TR0.Glue.Closure` for every object-language operator `a` and sets `D R`. -/
theorem closure_of_z2 {M : Structure.{0, 0, 0, 0} sig} (hm : Theory.Models M Z2)
    {F : SortContext sig} (a : Operator F) (η : Env M [] F) (D R : Real M) :
    Glue.Closure D R (evalOp a η) where
  diff H K := by
    let ρ : Env M [] [S, S] := ((Env.empty (M := M)).pushFree K).pushFree H
    obtain ⟨Z, hZ⟩ := comprehension_read diffBody (hm _ (.comprehension diffBody)) ρ
    refine ⟨Z, fun i => (hZ i).trans ?_⟩
    simp only [diffBody, Formula.satisfies, column_read, liftN, f0, f1, f2, b0,
      Term.eval, Env.pushBound, Assignment.push, ρ, Env.pushFree]
    rfl
  previous H i := by
    let ρ : Env M [] [N, S, S, S] :=
      ((((Env.empty (M := M)).pushFree D).pushFree R).pushFree H).pushFree i
    obtain ⟨V, hV⟩ := comprehension_read previousBody (hm _ (.comprehension previousBody)) ρ
    refine ⟨V, fun c => (hV c).trans ?_⟩
    simp only [previousBody, Formula.satisfies, member_read, column_read, liftN,
      f0, f1, f2, f3, f4, b0, b1, Term.eval, Env.pushBound,
      Assignment.push, ρ, Env.pushFree]
    rfl
  unsolved := by
    let ρ : Env M [] (S :: S :: F) := (η.pushFree R).pushFree D
    obtain ⟨Z, hZ⟩ :=
      comprehension_read (unsolvedBody a) (hm _ (.comprehension (unsolvedBody a))) ρ
    refine ⟨Z, fun i => (hZ i).trans ?_⟩
    have hop :
        evalOp (opCons N (opCons S (opCons S a)))
          (⟨Assignment.empty, (ρ.pushFree i).freeVal⟩ : Env M [] (N :: S :: S :: F)) =
        evalOp a η := by
      funext j t V
      apply propext
      rw [env_empty_free]
      exact op_unsolved_eval a η D R i j t V
    simp only [unsolvedBody, Formula.satisfies, through_read, liftS, f0, f1, f2, b0,
      Term.eval, Env.pushBound, Assignment.push]
    change (¬ ∃ H : Real M, Glue.Through D R
        (evalOp (opCons N (opCons S (opCons S a))) ⟨Assignment.empty, (ρ.pushFree i).freeVal⟩)
        H i) ↔
      ¬ ∃ H : Real M, Glue.Through D R (evalOp a η) H i
    rw [hop]
  union := by
    let ρ : Env M [] (S :: S :: F) := (η.pushFree R).pushFree D
    obtain ⟨U, hU⟩ :=
      comprehension_read (unionBody a) (hm _ (.comprehension (unionBody a))) ρ
    refine ⟨U, fun c => (hU c).trans ?_⟩
    have hop :
        evalOp (opCons N (opCons S (opCons S a)))
          (⟨Assignment.empty, (ρ.pushFree c).freeVal⟩ : Env M [] (N :: S :: S :: F)) =
        evalOp a η := by
      funext j t V
      apply propext
      rw [env_empty_free]
      exact op_unsolved_eval a η D R c j t V
    simp only [unionBody, Formula.satisfies, member_read, through_read, column_read,
      liftN, liftS, f0, f1, f2, b0, b1, Term.eval,
      Env.pushBound, Assignment.push]
    change (∃ j t : Num M, member j D ∧ c = pair j t ∧
        ∃ H : Real M, Glue.Through D R
          (evalOp (opCons N (opCons S (opCons S a))) ⟨Assignment.empty, (ρ.pushFree c).freeVal⟩)
          H j ∧ column H j t) ↔
      ∃ j t : Num M, member j D ∧ c = pair j t ∧
        ∃ H : Real M, Glue.Through D R (evalOp a η) H j ∧ column H j t
    rw [hop]
  extend i V := by
    let ρ : Env M [] (N :: S :: F) := (η.pushFree V).pushFree i
    obtain ⟨Q, hQ⟩ :=
      comprehension_read (extendBody a) (hm _ (.comprehension (extendBody a))) ρ
    refine ⟨Q, fun c => (hQ c).trans ?_⟩
    have hop :
        evalOp (opCons N (opCons N (opCons S a)))
          (⟨Assignment.empty, (ρ.pushFree c).freeVal⟩ : Env M [] (N :: N :: S :: F)) =
        evalOp a η := by
      funext j t W
      apply propext
      rw [env_empty_free]
      exact op_extend_eval a η V i c j t W
    simp only [extendBody, Formula.satisfies, member_read, applyOperator_read,
      liftN, f0, f1, f2, b0, Term.eval, Env.pushBound,
      Assignment.push]
    change (member c V ∨ ∃ t : Num M, c = pair i t ∧
        evalOp (opCons N (opCons N (opCons S a))) ⟨Assignment.empty, (ρ.pushFree c).freeVal⟩
          i t V) ↔
      member c V ∨ ∃ t : Num M, c = pair i t ∧ evalOp a η i t V
    rw [hop]

end Helpers

/-- Every model of full second-order arithmetic `Z₂` satisfies every
transfinite recursion theory `TR_n`, with no external well-foundedness
assumption on internal well-orders. -/
theorem z2_models_tr {M : Structure.{0, 0, 0, 0} sig}
    (hm : Theory.Models M Z2) (n : Nat) :
    Theory.Models M (theory n) := by
  rw [models_iff]
  refine ⟨fun s hs => hm s (BMSBounds.theory_sub_z2 0 hs), ?_⟩
  intro F a _ η D R hwo
  exact Glue.solve D R (evalOp a η) hwo
    (fun _ _ _ _ eq => Z2BM4.DiagramPairing.injective hm eq)
    (fun X Y h => hm _ .extensionality X Y h)
    (closure_of_z2 hm a η D R)

end TR0
