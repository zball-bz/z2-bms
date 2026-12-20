import TR0.Theory.Scheme
import Fragment

/-!
# Comprehension from transfinite recursion on a singleton

Derives parameterized prenex `Π¹ₙ` comprehension (`BMSBounds.theory n`) in any
`sig`-structure `M` satisfying `BMSBounds.theory 0` and the literal
transfinite recursion scheme `TR0.scheme a` for every `Π¹ₙ` operator `a`.

Given `a(t, params)` with `BMSBounds.Prefix true n a`, we insert a fresh
stage variable `i` and an ignored previous-history variable `V`, reindexing
`t` to index `1` and shifting the parameter context `F` by two. Because
`Item1ComparisonEvidence.Supported` and `BMSBounds.Prefix` are invariant under
variable renaming, `singletonOp a` remains `Π¹ₙ`. Over the arithmetically
comprehended singleton domain `D = {0}` with empty relation `R = ∅` (which
forms an `InternalWO` in any model of `BMSBounds.theory 0`), any solution `H`
satisfies `column H 0 t ↔ a(t, params)` for all `t`, and a second arithmetic
comprehension extracts `{t | column H 0 t}` inside `M` (including for
nonstandard models `M`).
-/

namespace TR0

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N S NT)
open Z2BM4.DiagramColumns (Num Real zero member column columnAt comprehension_read)

section Syntax

private def zeroAt {B F : SortContext sig} : NT B F :=
  Term.app (σ := sig) Func.zero .nil

private theorem eval_zeroAt {M : Structure.{0, 0, 0, 0} sig}
    {B F : SortContext sig} (η : Env M B F) :
    (zeroAt : NT B F).eval η = zero M :=
  rfl

private theorem arithMatrix_renameMapped {B1 F1 B2 F2 : SortContext sig}
    (ρB : VariableRenaming B1 B2) (ρF : VariableRenaming F1 F2)
    {φ : Formula sig B1 F1} (h : BMSBounds.ArithMatrix φ) :
    BMSBounds.ArithMatrix (Formula.renameMapped ρB ρF φ) := by
  induction φ generalizing B2 F2 with
  | truth | falsum => trivial
  | rel _ _ => exact h
  | equal _ _ => exact h
  | neg _ ih => exact ih ρB ρF h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | imp _ _ ih1 ih2 | iff _ _ ih1 ih2 =>
    exact ⟨ih1 ρB ρF h.1, ih2 ρB ρF h.2⟩
  | forallE _ _ ih | existsE _ _ ih =>
    exact ⟨h.1, ih (VariableRenaming.lift ρB) ρF h.2⟩

private theorem arithMatrix_rename {B1 F1 B2 F2 : SortContext sig}
    (ρ : Renaming sig B1 F1 B2 F2) {φ : Formula sig B1 F1}
    (h : BMSBounds.ArithMatrix φ) :
    BMSBounds.ArithMatrix (φ.rename ρ) := by
  cases ρ with
  | id => exact h
  | map ρB ρF => exact arithMatrix_renameMapped ρB ρF h

private theorem prefix_rename {u : Bool} {k : Nat} {B1 F1 B2 F2 : SortContext sig}
    (ρ : Renaming sig B1 F1 B2 F2) {φ : Formula sig B1 F1}
    (h : BMSBounds.Prefix u k φ) :
    BMSBounds.Prefix u k (φ.rename ρ) := by
  induction h generalizing B2 F2 with
  | matrix ok => exact .matrix (arithMatrix_rename ρ ok)
  | all _ ih =>
    cases ρ with
    | id => exact .all ‹_›
    | map ρB ρF => exact .all (ih (.map (VariableRenaming.lift ρB) ρF))
  | ex _ ih =>
    cases ρ with
    | id => exact .ex ‹_›
    | map ρB ρF => exact .ex (ih (.map (VariableRenaming.lift ρB) ρF))
  | next _ ih => exact .next (ih ρ)
  | weaken _ ih => exact .weaken (ih ρ)

/-- Free-variable renaming taking `(t, params)` in `N :: F` to
`(i, t, V, params)` in `N :: N :: S :: F`, leaving stage `i` and previous
history `V` unused. -/
private def singletonRen {F : SortContext sig} :
    VariableRenaming (N :: F) (N :: N :: S :: F) :=
  fun v =>
    match v with
    | .here => .there .here
    | .there p => .there (.there (.there p))

/-- Lift a comprehension matrix `a(t, params)` to a recursion operator that
ignores its stage `i` and previous history `V`. -/
private def singletonOp {F : SortContext sig}
    (a : OpenFormula sig (N :: F)) : Operator F :=
  a.renameFree singletonRen

private theorem singletonOp_prefix {F : SortContext sig} {n : Nat}
    {a : OpenFormula sig (N :: F)} (ha : BMSBounds.Prefix true n a) :
    BMSBounds.Prefix true n (singletonOp a) :=
  prefix_rename (Renaming.free singletonRen) ha

end Syntax

section Semantics

variable {M : Structure.{0, 0, 0, 0} sig}

private theorem evalOp_singletonOp {F : SortContext sig}
    (a : OpenFormula sig (N :: F)) (η : Env M [] F)
    (i t : Num M) (V : Real M) :
    evalOp (singletonOp a) η i t V ↔ a.satisfies (η.pushFree t) := by
  rw [evalOp, singletonOp, Formula.renameFree, Formula.satisfies_rename]
  apply Iff.of_eq
  apply congrArg (fun e : Env M [] (N :: F) => a.satisfies e)
  apply Env.ext
  · intro _ v; exact nomatch v
  · intro _ v
    cases v with
    | here => rfl
    | there _ => rfl

private theorem arith_comp (base : Theory.Models M (BMSBounds.theory 0))
    {F : SortContext sig} (φ : OpenFormula sig (N :: F))
    (hφ : BMSBounds.ArithMatrix φ) (η : Env M [] F) :
    ∃ P : Real M, ∀ t : Num M, member t P ↔ φ.satisfies (η.pushFree t) :=
  comprehension_read φ (base _ (.comprehension φ (.matrix hφ))) η

private theorem exists_singleton_empty (base : Theory.Models M (BMSBounds.theory 0)) :
    ∃ D R : Real M,
      (∀ x : Num M, member x D ↔ x = zero M) ∧
      (∀ x : Num M, ¬ member x R) := by
  let singletonFormula : OpenFormula sig [N] := .equal (.fvar .here) zeroAt
  let emptyFormula : OpenFormula sig [N] := .falsum
  obtain ⟨D, hD⟩ := arith_comp base singletonFormula rfl Env.empty
  obtain ⟨R, hR⟩ := arith_comp base emptyFormula trivial Env.empty
  refine ⟨D, R, ?_, ?_⟩
  · intro x
    simpa only [singletonFormula, Formula.satisfies, Term.eval, Env.pushFree,
      Assignment.push, eval_zeroAt] using hD x
  · intro x hx
    exact (hR x).mp hx

private theorem internalWO_singleton_empty {D R : Real M}
    (hD : ∀ x : Num M, member x D ↔ x = zero M)
    (hR : ∀ x : Num M, ¬ member x R) : InternalWO D R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _ hcol
    exact hR _ hcol
  · intro _ _ _ _ _ _ hcol _
    exact (hR _ hcol).elim
  · intro i j hi hj
    exact Or.inl (((hD i).mp hi).trans ((hD j).mp hj).symm)
  · intro X ⟨x, hxX, hxD⟩
    exact ⟨x, hxX, hxD, fun _ _ _ hcol => hR _ hcol⟩

private theorem exists_column_zero (base : Theory.Models M (BMSBounds.theory 0))
    (H : Real M) :
    ∃ P : Real M, ∀ t : Num M, member t P ↔ column H (zero M) t := by
  let colZeroFormula : OpenFormula sig [N, S] :=
    columnAt (.fvar (.there .here)) zeroAt (.fvar .here)
  obtain ⟨P, hP⟩ := arith_comp base colZeroFormula trivial (Env.empty.pushFree H)
  refine ⟨P, fun t => ?_⟩
  simpa only [colZeroFormula, Z2BM4.DiagramColumns.column_read, Term.eval,
    Env.pushFree, Assignment.push, eval_zeroAt] using hP t

private theorem comprehension_trueIn_of_exists {F : SortContext sig}
    (a : OpenFormula sig (N :: F))
    (hex : ∀ η : Env M [] F, ∃ P : Real M,
      ∀ t : Num M, member t P ↔ a.satisfies (η.pushFree t)) :
    (Metatheory.Formula.forall_close
      (Item1Comprehension.comprehension language.toMembership a)).TrueIn M := by
  rw [forall_close_trueIn_iff]
  intro η
  obtain ⟨P, hP⟩ := hex η
  refine ⟨P, fun t => ?_⟩
  simp only [Item1Comprehension.Membership.atom, Formula.satisfies]
  rw [Formula.satisfies_substitute]
  refine (hP t).trans (Iff.of_eq ?_)
  apply congrArg (fun e : Env M [] (N :: F) => a.satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

/-- In any model of `BMSBounds.theory 0`, the literal transfinite recursion
scheme for all `Π¹ₙ` operators yields all of `BMSBounds.theory n`. -/
theorem ca_of_recursion {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (base : Theory.Models M (BMSBounds.theory 0))
    (recursion : ∀ {F} (a : Operator F),
      BMSBounds.Prefix true n a → (scheme a).TrueIn M) :
    Theory.Models M (BMSBounds.theory n) := by
  intro ax hax
  cases hax with
  | nonzero => exact base _ .nonzero
  | injective => exact base _ .injective
  | predecessor => exact base _ .predecessor
  | addZero => exact base _ .addZero
  | addSucc => exact base _ .addSucc
  | mulZero => exact base _ .mulZero
  | mulSucc => exact base _ .mulSucc
  | extensionality => exact base _ .extensionality
  | induction => exact base _ .induction
  | @comprehension F a ha =>
    apply comprehension_trueIn_of_exists a
    intro η
    obtain ⟨D, R, hD, hR⟩ := exists_singleton_empty base
    have hWO : InternalWO D R := internalWO_singleton_empty hD hR
    have hrec := (scheme_iff (singletonOp a)).mp
      (recursion (singletonOp a) (singletonOp_prefix ha))
    obtain ⟨H, _, hstep⟩ := hrec η D R hWO
    obtain ⟨V, _, hcol⟩ := hstep (zero M) ((hD (zero M)).mpr rfl)
    obtain ⟨P, hP⟩ := exists_column_zero base H
    refine ⟨P, fun t => ?_⟩
    exact (hP t).trans ((hcol t).trans (evalOp_singletonOp a η (zero M) t V))

end Semantics

end TR0
