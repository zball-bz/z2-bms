import TR0.Upper.Arithmetic
import TR0.Upper.Minimum
import Z2BMS.Logic.Compile
import TR0.Theory.Singleton

/-!
# Generic `BMSBounds.theory (k + 1)` from gate comprehension

Assuming `GateCA (Universe.model E L cl) (k + 1)` for a limit ultrafilter `L`
on `Pool Tag k`, derives `Theory.Models (Universe.model E L cl) (BMSBounds.theory (k + 1))`:

- `GateCA`: comprehension for every `Z2BMS.Logic.Gate` of block depth at most `n`.
- The seven Peano arithmetic axioms hold generically via `Universe.sentence_generic`
  and `Item1SchemaChallenge.fullModel_models`.
- Extensionality holds unconditionally via `Universe.model_extensionality`.
- Set induction holds generically by applying `GateCA` to the complement gate and
  extracting a least non-member via `Pool.minimum_generic`, ruled out by `zero` and
  `predecessor` together with `Universe.succ_num_eq_num`.
- Every `Π¹_{k+1}` comprehension instance holds from `GateCA` via
  `Z2BMS.Logic.compile_prefix`, `TR0.forall_close_trueIn_iff`, and substitution.
-/

set_option autoImplicit false

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)

namespace TR0.Upper

/-- Comprehension for all `Z2BMS.Logic.Gate` formulas of block depth at most `n`. -/
def GateCA (M : Structure.{0,0,0,0} sig) (n : Nat) : Prop :=
  ∀ g : Z2BMS.Logic.Gate, g.depth ≤ n → ∀ ns xs,
    ∃ Y : DiagramColumns.Real M,
      ∀ i, DiagramColumns.member i Y ↔ g.read (Z2BMS.Logic.algebra M) (i :: ns) xs

private abbrev N : SortName := .num

private abbrev zeroTerm {B F : SortContext sig} : Term sig B F N :=
  Term.app (σ := sig) Func.zero .nil

private abbrev succTerm {B F : SortContext sig} (x : Term sig B F N) : Term sig B F N :=
  Term.app (σ := sig) Func.succ (.cons x .nil)

private abbrev addTerm {B F : SortContext sig} (x y : Term sig B F N) : Term sig B F N :=
  Term.app (σ := sig) Func.add (.cons x (.cons y .nil))

private abbrev mulTerm {B F : SortContext sig} (x y : Term sig B F N) : Term sig B F N :=
  Term.app (σ := sig) Func.mul (.cons x (.cons y .nil))

private def nonzeroAx : Sentence sig :=
  .forallE N (.neg (.equal (succTerm (.bvar .here)) zeroTerm))

private def injectiveAx : Sentence sig :=
  .forallE N (.forallE N (.imp
    (.equal (succTerm (.bvar (.there .here))) (succTerm (.bvar .here)))
    (.equal (.bvar (.there .here)) (.bvar .here))))

private def predecessorAx : Sentence sig :=
  .forallE N (.disj (.equal (.bvar .here) zeroTerm)
    (.existsE N (.equal (.bvar (.there .here)) (succTerm (.bvar .here)))))

private def addZeroAx : Sentence sig :=
  .forallE N (.equal (addTerm (.bvar .here) zeroTerm) (.bvar .here))

private def addSuccAx : Sentence sig :=
  .forallE N (.forallE N (.equal
    (addTerm (.bvar (.there .here)) (succTerm (.bvar .here)))
    (succTerm (addTerm (.bvar (.there .here)) (.bvar .here)))))

private def mulZeroAx : Sentence sig :=
  .forallE N (.equal (mulTerm (.bvar .here) zeroTerm) zeroTerm)

private def mulSuccAx : Sentence sig :=
  .forallE N (.forallE N (.equal
    (mulTerm (.bvar (.there .here)) (succTerm (.bvar .here)))
    (addTerm (mulTerm (.bvar (.there .here)) (.bvar .here)) (.bvar (.there .here)))))

private theorem arith_trueIn_generic {Tag : Type} {k : Nat} (E : Eval Tag)
    {ax : Sentence sig} (hz2 : Z2 ax)
    (har : Item1IntrinsicArithmeticLeaves.Arithmetic ax) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L, ax.TrueIn (Universe.model E L cl)) :=
  (Universe.sentence_generic (Tag := Tag) (k := k) E ax har).imp fun _ h cl =>
    (h cl).mpr (fullModel_models ax hz2)

private theorem induction_of_min_pred {Tag : Type} {k : Nat}
    {E : Eval Tag} {L : SSO.Limit (Pool Tag k)} {cl : Universe.Closed L}
    (hgate : GateCA (Universe.model E L cl) (k + 1))
    (hpred : predecessorAx.TrueIn (Universe.model E L cl))
    (hmin : ∀ x i : Nat,
      L (fun p => E p.F.s (p.reg x).name (p.reg i).num) →
      ∃ l : Nat,
        L (fun p => E p.F.s (p.reg x).name (p.reg l).num) ∧
        ∀ j : Nat,
          L (fun p => (p.reg j).num < (p.reg l).num) →
          ¬ L (fun p => E p.F.s (p.reg x).name (p.reg j).num)) :
    (Item1TokenSource.Source.inductionSentence
      language.toMembership zeroTerm (succTerm (.bvar .here))).TrueIn (Universe.model E L cl) := by
  let M := Universe.model E L cl
  intro X ⟨h0, hstep⟩ a
  by_contra ha
  let g : Z2BMS.Logic.Gate := .neg (.mem (.var 0) 0)
  have hg : g.depth ≤ k + 1 := by simp [g, Z2BMS.Logic.Gate.depth]
  obtain ⟨Y, hY⟩ := hgate g hg [] [X]
  have hY_iff : ∀ b : DiagramColumns.Num M, DiagramColumns.member b Y ↔ ¬ DiagramColumns.member b X := by
    intro b
    simpa [g, Z2BMS.Logic.Gate.read, Z2BMS.Logic.Expr.read, Z2BMS.Logic.algebra] using hY b
  obtain ⟨y, hy⟩ := Universe.real_surjective E L Y
  obtain ⟨i, hi⟩ := Universe.num_surjective L a
  have hai : L (fun p => E p.F.s (p.reg y).name (p.reg i).num) := by
    change DiagramColumns.member (M := M) (Universe.num L i) (Universe.real E L y)
    rw [hi, hy, hY_iff]
    exact ha
  obtain ⟨l, hl, hlmin⟩ := hmin y i hai
  let nl : DiagramColumns.Num M := Universe.num L l
  have hlnX : ¬ DiagramColumns.member nl X := by
    intro hmem
    exact ((hY_iff nl).mp (hy ▸ hl)) hmem
  rcases hpred nl with hzero | ⟨b, hb⟩
  · have hzero' : nl = DiagramColumns.zero M := hzero
    exact hlnX (hzero' ▸ h0)
  · obtain ⟨r, hr⟩ := Universe.num_surjective L b
    let nr : DiagramColumns.Num M := Universe.num L r
    have hsucc_eq : DiagramColumns.succ (M := M) nr = nl := by
      have hb' : nl = DiagramColumns.succ (M := M) b := hb
      exact hb'.symm ▸ congrArg (DiagramColumns.succ (M := M)) hr
    have hval_succ : L (fun p => Universe.val p l = Universe.val p r + 1) :=
      (Universe.succ_num_eq_num E L cl r l).mp hsucc_eq
    have hval_lt : L (fun p => (p.reg r).num < (p.reg l).num) :=
      L.imp hval_succ fun _ hp => by change Universe.val _ r < Universe.val _ l; omega
    have hrnY : ¬ DiagramColumns.member nr Y := by
      rw [← hy]
      exact hlmin r hval_lt
    have hrX : DiagramColumns.member nr X := by
      by_contra hrnX
      exact hrnY ((hY_iff nr).mpr hrnX)
    exact hlnX (hsucc_eq ▸ hstep nr hrX)

private theorem comprehension_trueIn_of_gateCA {M : Structure.{0,0,0,0} sig} {n : Nat}
    (hgate : GateCA M n) {F : SortContext sig}
    (a : OpenFormula sig (N :: F)) (ha : BMSBounds.Prefix true n a) :
    (Metatheory.Formula.forall_close
      (Item1Comprehension.comprehension language.toMembership a)).TrueIn M := by
  rw [TR0.forall_close_trueIn_iff]
  intro η
  obtain ⟨g, hg, hread⟩ := Z2BMS.Logic.compile_prefix ha
  obtain ⟨Y, hY⟩ := hgate g hg (Z2BMS.Logic.numbers η) (Z2BMS.Logic.sets η)
  refine ⟨Y, fun t => ?_⟩
  simp only [Item1Comprehension.Membership.atom, Formula.satisfies]
  rw [Formula.satisfies_substitute]
  have ht : DiagramColumns.member t Y ↔ a.satisfies (η.pushFree t) := by
    refine (hY t).trans ?_
    simpa [Z2BMS.Logic.numbers_pushFree_num, Z2BMS.Logic.sets_pushFree_num] using
      hread M (η.pushFree t)
  refine ht.trans (Iff.of_eq ?_)
  apply congrArg (fun e : Env M [] (N :: F) => a.satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

/-- Generically, any closed limit model satisfying `GateCA` up to depth `k + 1`
models the full fragment `BMSBounds.theory (k + 1)`. -/
theorem base_generic {Tag : Type} {k : Nat} (E : Eval Tag) (hE : Persistent E) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        GateCA (Universe.model E L cl) (k + 1) →
        Theory.Models (Universe.model E L cl) (BMSBounds.theory (k + 1))) := by
  have hnz := arith_trueIn_generic (Tag := Tag) (k := k) E (ax := nonzeroAx)
    Z2.nonzero ⟨rfl, rfl⟩
  have hinj := arith_trueIn_generic (Tag := Tag) (k := k) E (ax := injectiveAx)
    Z2.injective ⟨rfl, rfl, rfl, rfl⟩
  have hpred := arith_trueIn_generic (Tag := Tag) (k := k) E (ax := predecessorAx)
    Z2.predecessor ⟨rfl, rfl, rfl, rfl⟩
  have hadd0 := arith_trueIn_generic (Tag := Tag) (k := k) E (ax := addZeroAx)
    Z2.addZero ⟨rfl, rfl⟩
  have haddS := arith_trueIn_generic (Tag := Tag) (k := k) E (ax := addSuccAx)
    Z2.addSucc ⟨rfl, rfl, rfl⟩
  have hmul0 := arith_trueIn_generic (Tag := Tag) (k := k) E (ax := mulZeroAx)
    Z2.mulZero ⟨rfl, rfl⟩
  have hmulS := arith_trueIn_generic (Tag := Tag) (k := k) E (ax := mulSuccAx)
    Z2.mulSucc ⟨rfl, rfl, rfl⟩
  have hmin := Pool.minimum_generic (Tag := Tag) (k := k) E hE
  refine (hnz.both (hinj.both (hpred.both (hadd0.both (haddS.both (hmul0.both (hmulS.both hmin))))))).imp ?_
  intro L ⟨hnzL, hinjL, hpredL, hadd0L, haddSL, hmul0L, hmulSL, hminL⟩ cl hgate ax hax
  cases hax with
  | nonzero => exact hnzL cl
  | injective => exact hinjL cl
  | predecessor => exact hpredL cl
  | addZero => exact hadd0L cl
  | addSucc => exact haddSL cl
  | mulZero => exact hmul0L cl
  | mulSucc => exact hmulSL cl
  | extensionality => exact Universe.model_extensionality E L cl
  | induction => exact induction_of_min_pred hgate (hpredL cl) hminL
  | comprehension a ha => exact comprehension_trueIn_of_gateCA hgate a ha

end TR0.Upper
