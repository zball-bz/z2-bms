import TR0.Upper.Universe
import Z2BM4.Comparison

/-!
# Arithmetic absoluteness between `model E L cl` and `fullModel`

Proves that every formula `φ` satisfying `Item1IntrinsicArithmeticLeaves.Arithmetic φ`
(only `.num`-sorted equalities and quantifiers, no relation symbols) is generically
absolute between the limit structure `model E L cl` and the standard full model
`Item1SchemaChallenge.fullModel`, evaluated along register values `val p i`.

- `RegAssign`, `RegEnv`: finite typed assignments of register addresses to `.num`
  variables (with `PUnit` placeholders for `.set` variables), carrying `Countable`,
  address bounds `bound`, and interpretations `toModel` / `toFull`.
- `term_realized`: every `.num`-term evaluated in `model E L cl` is realized by a
  register index agreeing `L`-a.e. with its `fullModel` valuation.
- `skolem_generic`: `Pool.demand_one` (cost `0`) Skolem witness task writing a numeral
  witnessing `∃ n, ψ.satisfies ((ρ.toFull p).pushBound n)` (or its negation) at a fresh
  register preserving all addresses in `ρ`.
- `arithmetic_generic`: structural induction over all `Arithmetic` formulas in arbitrary
  bound/free contexts.
- `comparison_generic`: specialization to `FormulaR` and `Z2BM4.interprets`.
- `sentence_generic`: specialization to closed arithmetical sentences via `TrueIn`.
-/

set_option autoImplicit false

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge

namespace TR0.Upper.Universe

/-- Register address assignment for the numerical variables of a sort context,
storing `PUnit` at `.set` positions (which arithmetic formulas never access). -/
def RegAssign : SortContext sig → Type
  | [] => PUnit
  | .num :: ctx => Nat × RegAssign ctx
  | .set :: ctx => PUnit × RegAssign ctx

instance instCountableRegAssign : ∀ ctx : SortContext sig, Countable (RegAssign ctx)
  | [] => inferInstanceAs (Countable PUnit)
  | .num :: ctx =>
    letI := instCountableRegAssign ctx
    inferInstanceAs (Countable (Nat × RegAssign ctx))
  | .set :: ctx =>
    letI := instCountableRegAssign ctx
    inferInstanceAs (Countable (PUnit × RegAssign ctx))

namespace RegAssign

/-- Extract the register index assigned to a `.num` variable. -/
def getNum : {ctx : SortContext sig} → RegAssign ctx → Variable ctx .num → Nat
  | .num :: _, (i, _), .here => i
  | .num :: _, (_, ρ), .there v => getNum ρ v
  | .set :: _, (_, ρ), .there v => getNum ρ v

/-- Strict upper bound on all register addresses stored in `ρ`. -/
def bound : {ctx : SortContext sig} → RegAssign ctx → Nat
  | [], _ => 0
  | .num :: _, (i, ρ) => max (i + 1) ρ.bound
  | .set :: _, (_, ρ) => ρ.bound

/-- Every register address looked up in `ρ` lies strictly below `ρ.bound`. -/
theorem getNum_lt_bound : {ctx : SortContext sig} →
    (ρ : RegAssign ctx) → (v : Variable ctx .num) → ρ.getNum v < ρ.bound
  | .num :: _, (i, _), .here => Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _)
  | .num :: _, (_, ρ), .there v =>
    Nat.lt_of_lt_of_le (getNum_lt_bound ρ v) (Nat.le_max_right _ _)
  | .set :: _, (_, ρ), .there v => getNum_lt_bound ρ v

/-- Interpret a register assignment in `model E L cl`. -/
def toModel {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L)
    {ctx : SortContext sig} (ρ : RegAssign ctx) :
    Assignment (model E L cl) ctx :=
  fun {s} v =>
    match s with
    | .num => num L (ρ.getNum v)
    | .set => real E L 0

/-- Interpret a register assignment in `fullModel` at pool state `p`. -/
def toFull {Tag : Type} {k : Nat} (p : Pool Tag k)
    {ctx : SortContext sig} (ρ : RegAssign ctx) :
    Assignment fullModel ctx :=
  fun {s} v =>
    match s with
    | .num => val p (ρ.getNum v)
    | .set => fun _ => False

end RegAssign

/-- Paired bound and free register assignments for contexts `B` and `F`. -/
abbrev RegEnv (B F : SortContext sig) : Type :=
  RegAssign B × RegAssign F

namespace RegEnv

/-- Strict upper bound on all register addresses stored in `ρ`. -/
def bound {B F : SortContext sig} (ρ : RegEnv B F) : Nat :=
  max ρ.1.bound ρ.2.bound

/-- Push a fresh `.num` register address onto the bound context. -/
def pushNum {B F : SortContext sig} (ρ : RegEnv B F) (a : Nat) :
    RegEnv (.num :: B) F :=
  ((a, ρ.1), ρ.2)

/-- Interpret `ρ` as an environment in `model E L cl`. -/
def toModel {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L)
    {B F : SortContext sig} (ρ : RegEnv B F) :
    Env (model E L cl) B F :=
  ⟨ρ.1.toModel E L cl, ρ.2.toModel E L cl⟩

/-- Interpret `ρ` as an environment in `fullModel` at pool state `p`. -/
def toFull {Tag : Type} {k : Nat} (p : Pool Tag k)
    {B F : SortContext sig} (ρ : RegEnv B F) :
    Env fullModel B F :=
  ⟨ρ.1.toFull p, ρ.2.toFull p⟩

/-- Pushing `a` onto `ρ` corresponds to pushing `num L a` in `model E L cl`. -/
theorem toModel_pushNum {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L)
    {B F : SortContext sig} (ρ : RegEnv B F) (a : Nat) :
    (ρ.pushNum a).toModel E L cl = Env.pushBound (M := model E L cl) (sort := Item1StructuralExample.SortName.num) (ρ.toModel E L cl) (num L a) := by
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there v => cases s <;> rfl
  · intro s v
    cases s <;> rfl

/-- Pushing `a` onto `ρ` agrees with pushing `n` at `p` whenever `q` preserves all
numerical slots below `a` and stores `n` at `a`. -/
theorem toFull_pushNum_of_agree {Tag : Type} {k : Nat}
    {p q : Pool Tag k} {B F : SortContext sig}
    {ρ : RegEnv B F} {a n : Nat}
    (hbound : ρ.bound ≤ a)
    (hagree : ∀ i, i < a → val q i = val p i)
    (ha : val q a = n) :
    (ρ.pushNum a).toFull q = (ρ.toFull p).pushBound n := by
  apply Env.ext
  · intro s v
    cases v with
    | here => exact ha
    | there v =>
      cases s with
      | set => rfl
      | num =>
        exact hagree _ (lt_of_lt_of_le (ρ.1.getNum_lt_bound v) (le_trans (Nat.le_max_left _ _) hbound))
  · intro s v
    cases s with
    | set => rfl
    | num =>
      exact hagree _ (lt_of_lt_of_le (ρ.2.getNum_lt_bound v) (le_trans (Nat.le_max_right _ _) hbound))

/-- Pushing `a` onto `ρ` corresponds to pushing `val p a` in `fullModel` at `p`. -/
theorem toFull_pushNum {Tag : Type} {k : Nat} (p : Pool Tag k)
    {B F : SortContext sig} (ρ : RegEnv B F) (a : Nat) :
    (ρ.pushNum a).toFull p = (ρ.toFull p).pushBound (sort := Item1StructuralExample.SortName.num) (val p a) := by
  apply Env.ext
  · intro s v
    cases v with
    | here => rfl
    | there v => cases s <;> rfl
  · intro s v
    cases s <;> rfl

end RegEnv

mutual
private def termSize {B F : SortContext sig} : {s : sig.SortSymbol} → FirstOrder.Term sig B F s → Nat
  | _, .bvar _ => 0
  | _, .fvar _ => 0
  | _, .app _ args => argsSize args + 1

private def argsSize {B F : SortContext sig} : {ss : List sig.SortSymbol} → FirstOrder.Arguments sig B F ss → Nat
  | _, .nil => 0
  | _, .cons t rest => termSize t + argsSize rest + 1
end

/-- Every `.num` term evaluated in `model E L cl` at `ρ` is realized by some register
address agreeing `L`-a.e. with its `fullModel` evaluation. -/
theorem term_realized {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L)
    {B F : SortContext sig} (ρ : RegEnv B F) :
    (t : FirstOrder.Term sig B F .num) →
    ∃ r : Nat,
      FirstOrder.Term.eval (ρ.toModel E L cl) t = num L r ∧
      L (fun p => val p r = FirstOrder.Term.eval (ρ.toFull p) t)
  | .bvar v => ⟨ρ.1.getNum v, rfl, SSO.Limit.all fun _ => rfl⟩
  | .fvar v => ⟨ρ.2.getNum v, rfl, SSO.Limit.all fun _ => rfl⟩
  | .app f args =>
    match f, args with
    | .zero, .nil => exists_zero_num E L cl
    | .succ, .cons t .nil => by
      obtain ⟨r1, hm1, hl1⟩ := term_realized E L cl ρ t
      obtain ⟨r, hm, hl⟩ := exists_succ_num E L cl r1
      refine ⟨r, ?_, ?_⟩
      · simpa [FirstOrder.Term.eval, Arguments.eval, hm1] using hm
      · exact SSO.Limit.elim hl hl1 fun _ hr hr1 => by
          simp [FirstOrder.Term.eval, Arguments.eval, hr, hr1]
    | .add, .cons t1 (.cons t2 .nil) => by
      obtain ⟨r1, hm1, hl1⟩ := term_realized E L cl ρ t1
      obtain ⟨r2, hm2, hl2⟩ := term_realized E L cl ρ t2
      obtain ⟨r, hm, hl⟩ := exists_add_num E L cl r1 r2
      refine ⟨r, ?_, ?_⟩
      · simpa [FirstOrder.Term.eval, Arguments.eval, hm1, hm2] using hm
      · exact SSO.Limit.elim hl (L.both hl1 hl2) fun _ hr ⟨hr1, hr2⟩ => by
          simp [FirstOrder.Term.eval, Arguments.eval, hr, hr1, hr2]
    | .mul, .cons t1 (.cons t2 .nil) => by
      obtain ⟨r1, hm1, hl1⟩ := term_realized E L cl ρ t1
      obtain ⟨r2, hm2, hl2⟩ := term_realized E L cl ρ t2
      obtain ⟨r, hm, hl⟩ := exists_mul_num E L cl r1 r2
      refine ⟨r, ?_, ?_⟩
      · simpa [FirstOrder.Term.eval, Arguments.eval, hm1, hm2] using hm
      · exact SSO.Limit.elim hl (L.both hl1 hl2) fun _ hr ⟨hr1, hr2⟩ => by
          simp [FirstOrder.Term.eval, Arguments.eval, hr, hr1, hr2]
termination_by t => termSize t
decreasing_by all_goals (simp [termSize, argsSize]; try omega)

/-- Cost-zero generic Skolem witness task via `Pool.demand_one`: whenever
`∃ n, P ((ρ.toFull p).pushBound n)` holds `L`-a.e., some fresh register `a ≥ ρ.bound`
writes a numeral witnessing `P ((ρ.pushNum a).toFull p)` `L`-a.e. -/
private theorem skolem_generic {Tag : Type} {k : Nat}
    {B F : SortContext sig} (ρ : RegEnv B F)
    (P : Env fullModel (.num :: B) F → Prop) :
    (Pool.basis Tag k).Generic (fun L =>
      L (fun p => ∃ n : Nat, P ((ρ.toFull p).pushBound n)) →
        ∃ a : Nat, ρ.bound ≤ a ∧ L (fun p => P ((ρ.pushNum a).toFull p))) := by
  refine Pool.demand_one
    (fun p => ∃ n : Nat, P ((ρ.toFull p).pushBound n))
    (fun a p => P ((ρ.pushNum a).toFull p))
    ρ.bound 0 ?_
  intro p a _ ⟨n, hn⟩ hbound
  have ha : 0 < p.F.s.a := lt_of_le_of_lt (Nat.zero_le p.F.w) p.F.hi.lt
  refine ⟨p.F, id, ⟨n, 0, .seed⟩, Move.id p.F, by omega,
    ⟨ha, Z2BMS.Model.Name.before_seed p.F.s.a⟩, ?_⟩
  intro q g _ hagree hreg
  have hval : ∀ i, i < a → val q i = val p i := by
    intro i hi
    change (q.reg i).num = (p.reg i).num
    rw [hagree i hi, Z2BMS.Model.Cell.rename_num]
  have hqa : val q a = n := by
    change (q.reg a).num = n
    rw [hreg, Z2BMS.Model.Cell.rename_num]
  rw [RegEnv.toFull_pushNum_of_agree hbound hval hqa]
  exact hn

/-- Generic absoluteness for every formula satisfying `Item1IntrinsicArithmeticLeaves.Arithmetic`,
uniformly over all register environments in its bound and free contexts. -/
theorem arithmetic_generic {Tag : Type} {k : Nat} (E : Eval Tag)
    {B F : SortContext sig} (φ : Formula sig B F)
    (ar : Item1IntrinsicArithmeticLeaves.Arithmetic φ) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Closed L, ∀ ρ : RegEnv B F,
        φ.satisfies (ρ.toModel E L cl) ↔
        L (fun p => φ.satisfies (ρ.toFull p))) := by
  induction φ with
  | truth =>
    exact SSO.Forcing.Generic.every fun L _ _ =>
      ⟨fun _ => L.full, fun _ => trivial⟩
  | falsum =>
    exact SSO.Forcing.Generic.every fun L _ _ =>
      ⟨False.elim, fun h => let ⟨_, hf⟩ := L.some h; hf⟩
  | rel _ _ =>
    exact ar.elim
  | @equal B F s t1 t2 =>
    cases s with
    | set => cases ar
    | num =>
      refine SSO.Forcing.Generic.every fun L cl ρ => ?_
      obtain ⟨r1, hm1, hl1⟩ := term_realized E L cl ρ t1
      obtain ⟨r2, hm2, hl2⟩ := term_realized E L cl ρ t2
      change FirstOrder.Term.eval (ρ.toModel E L cl) t1 =
          FirstOrder.Term.eval (ρ.toModel E L cl) t2 ↔
        L (fun p =>
          FirstOrder.Term.eval (ρ.toFull p) t1 =
          FirstOrder.Term.eval (ρ.toFull p) t2)
      rw [hm1, hm2]
      exact (num_eq L r1 r2).trans <| SSO.Limit.congr <|
        SSO.Limit.elim hl1 hl2 fun _ h1 h2 => by rw [h1, h2]
  | neg a ih =>
    exact (ih ar).imp fun L ihL cl ρ => by
      change ¬ a.satisfies (ρ.toModel E L cl) ↔ L (fun p => ¬ a.satisfies (ρ.toFull p))
      rw [ihL cl ρ, SSO.Limit.not]
  | conj a b iha ihb =>
    exact ((iha ar.1).both (ihb ar.2)).imp fun L ⟨ihaL, ihbL⟩ cl ρ => by
      change (a.satisfies (ρ.toModel E L cl) ∧ b.satisfies (ρ.toModel E L cl)) ↔
        L (fun p => a.satisfies (ρ.toFull p) ∧ b.satisfies (ρ.toFull p))
      rw [ihaL cl ρ, ihbL cl ρ, SSO.Limit.and]
  | disj a b iha ihb =>
    exact ((iha ar.1).both (ihb ar.2)).imp fun L ⟨ihaL, ihbL⟩ cl ρ => by
      change (a.satisfies (ρ.toModel E L cl) ∨ b.satisfies (ρ.toModel E L cl)) ↔
        L (fun p => a.satisfies (ρ.toFull p) ∨ b.satisfies (ρ.toFull p))
      rw [ihaL cl ρ, ihbL cl ρ, SSO.Limit.or]
  | imp a b iha ihb =>
    exact ((iha ar.1).both (ihb ar.2)).imp fun L ⟨ihaL, ihbL⟩ cl ρ => by
      change (a.satisfies (ρ.toModel E L cl) → b.satisfies (ρ.toModel E L cl)) ↔
        L (fun p => a.satisfies (ρ.toFull p) → b.satisfies (ρ.toFull p))
      rw [ihaL cl ρ, ihbL cl ρ, imp_iff_not_or, ← SSO.Limit.not, ← SSO.Limit.or]
      exact SSO.Limit.congr <| SSO.Limit.all fun _ => imp_iff_not_or.symm
  | iff a b iha ihb =>
    exact ((iha ar.1).both (ihb ar.2)).imp fun L ⟨ihaL, ihbL⟩ cl ρ => by
      change (a.satisfies (ρ.toModel E L cl) ↔ b.satisfies (ρ.toModel E L cl)) ↔
        L (fun p => a.satisfies (ρ.toFull p) ↔ b.satisfies (ρ.toFull p))
      rw [ihaL cl ρ, ihbL cl ρ]
      have himp : ∀ P Q : Pool Tag k → Prop,
          (L P → L Q) ↔ L (fun p => P p → Q p) := fun P Q => by
        rw [imp_iff_not_or, ← SSO.Limit.not, ← SSO.Limit.or]
        exact SSO.Limit.congr <| SSO.Limit.all fun _ => imp_iff_not_or.symm
      conv_lhs => rw [iff_iff_implies_and_implies]
      rw [himp, himp, ← SSO.Limit.and]
      exact SSO.Limit.congr <| SSO.Limit.all fun _ => iff_iff_implies_and_implies.symm
  | @forallE B F s a ih =>
    cases s with
    | set => cases ar.1
    | num =>
      have hdem : (Pool.basis Tag k).Generic (fun L =>
          ∀ ρ : RegEnv B F,
            L (fun p => ∃ n : Nat, ¬ a.satisfies ((ρ.toFull p).pushBound n)) →
              ∃ r : Nat, ρ.bound ≤ r ∧ L (fun p => ¬ a.satisfies ((ρ.pushNum r).toFull p))) :=
        SSO.Forcing.Generic.forall' fun ρ =>
          skolem_generic ρ (fun η => ¬ a.satisfies η)
      refine ((ih ar.2).both hdem).imp fun L ⟨ihL, hdemL⟩ cl ρ => ?_
      change (∀ x : Num L, a.satisfies (Env.pushBound (M := model E L cl) (sort := Item1StructuralExample.SortName.num) (ρ.toModel E L cl) x)) ↔
        L (fun p => ∀ n : Nat, a.satisfies ((ρ.toFull p).pushBound n))
      constructor
      · intro h
        by_contra hnot
        have hnex : L (fun p => ∃ n : Nat, ¬ a.satisfies ((ρ.toFull p).pushBound n)) :=
          L.imp ((SSO.Limit.not).mpr hnot) fun _ hp => Classical.not_forall.mp hp
        obtain ⟨r, _, hr⟩ := hdemL ρ hnex
        have hyes : L (fun p => a.satisfies ((ρ.pushNum r).toFull p)) := by
          refine (ihL cl (ρ.pushNum r)).mp ?_
          rw [RegEnv.toModel_pushNum]
          exact h (num L r)
        exact (SSO.Limit.not.mp hr) hyes
      · intro h x
        obtain ⟨r, rfl⟩ := num_surjective L x
        rw [← RegEnv.toModel_pushNum]
        refine (ihL cl (ρ.pushNum r)).mpr ?_
        exact L.imp h fun p hp => by
          rw [RegEnv.toFull_pushNum]
          exact hp (val p r)
  | @existsE B F s a ih =>
    cases s with
    | set => cases ar.1
    | num =>
      have hdem : (Pool.basis Tag k).Generic (fun L =>
          ∀ ρ : RegEnv B F,
            L (fun p => ∃ n : Nat, a.satisfies ((ρ.toFull p).pushBound n)) →
              ∃ r : Nat, ρ.bound ≤ r ∧ L (fun p => a.satisfies ((ρ.pushNum r).toFull p))) :=
        SSO.Forcing.Generic.forall' fun ρ =>
          skolem_generic ρ (fun η => a.satisfies η)
      refine ((ih ar.2).both hdem).imp fun L ⟨ihL, hdemL⟩ cl ρ => ?_
      change (∃ x : Num L, a.satisfies (Env.pushBound (M := model E L cl) (sort := Item1StructuralExample.SortName.num) (ρ.toModel E L cl) x)) ↔
        L (fun p => ∃ n : Nat, a.satisfies ((ρ.toFull p).pushBound n))
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨r, rfl⟩ := num_surjective L x
        rw [← RegEnv.toModel_pushNum] at hx
        have hl : L (fun p => a.satisfies ((ρ.pushNum r).toFull p)) :=
          (ihL cl (ρ.pushNum r)).mp hx
        exact L.imp hl fun p hp => ⟨val p r, by rwa [RegEnv.toFull_pushNum] at hp⟩
      · intro h
        obtain ⟨r, _, hr⟩ := hdemL ρ h
        refine ⟨num L r, ?_⟩
        rw [← RegEnv.toModel_pushNum]
        exact (ihL cl (ρ.pushNum r)).mpr hr

/-- Generic comparison absoluteness between `model E L cl` and `fullModel` for any
arithmetical `FormulaR`. -/
theorem comparison_generic {Tag : Type} {k : Nat} (E : Eval Tag)
    (φ : Item1IntrinsicSevenChallenger.FormulaR)
    (ar : Item1IntrinsicArithmeticLeaves.Arithmetic φ) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Closed L, ∀ i j : Nat,
        φ.satisfies (Item1ArithmeticRoot.Order.endpoints (N := Item1StructuralExample.SortName.num) (model E L cl) (num L i) (num L j)) ↔
        L (fun p => Z2BM4.interprets φ (val p i) (val p j))) := by
  refine (arithmetic_generic (Tag := Tag) (k := k) E φ ar).imp fun L h cl i j => ?_
  let ρ : RegEnv [] [.num, .num] := (PUnit.unit, (i, (j, PUnit.unit)))
  have hm : ρ.toModel E L cl =
      Item1ArithmeticRoot.Order.endpoints (N := Item1StructuralExample.SortName.num) (model E L cl) (num L i) (num L j) := by
    apply Env.ext
    · intro _ v; cases v
    · intro _ v
      cases v with
      | here => rfl
      | there v =>
        cases v with
        | here => rfl
        | there v => cases v
  have hf : ∀ p : Pool Tag k, ρ.toFull p =
      Item1ArithmeticRoot.Order.endpoints fullModel (val p i) (val p j) := by
    intro p
    apply Env.ext
    · intro _ v; cases v
    · intro _ v
      cases v with
      | here => rfl
      | there v =>
        cases v with
        | here => rfl
        | there v => cases v
  have hspec := h cl ρ
  rw [hm] at hspec
  refine hspec.trans (SSO.Limit.congr (SSO.Limit.all fun p => ?_))
  rw [hf p]
  rfl

/-- Generic absoluteness for any closed arithmetical sentence: `model E L cl` and
`fullModel` agree on its truth value. -/
theorem sentence_generic {Tag : Type} {k : Nat} (E : Eval Tag)
    (φ : Sentence sig)
    (ar : Item1IntrinsicArithmeticLeaves.Arithmetic φ) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Closed L, φ.TrueIn (model E L cl) ↔ φ.TrueIn fullModel) := by
  refine (arithmetic_generic (Tag := Tag) (k := k) E φ ar).imp fun L h cl => ?_
  let ρ : RegEnv [] [] := (PUnit.unit, PUnit.unit)
  have hm : ρ.toModel E L cl = Env.empty (M := model E L cl) := by
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; cases v
  have hf : ∀ p : Pool Tag k, ρ.toFull p = Env.empty (M := fullModel) := by
    intro p
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; cases v
  have hspec := h cl ρ
  rw [hm] at hspec
  have hconst : L (fun p => φ.satisfies (ρ.toFull p)) ↔
      L (fun _ => φ.satisfies (Env.empty (M := fullModel))) :=
    SSO.Limit.congr (SSO.Limit.all fun p => by rw [hf p])
  exact (hspec.trans hconst).trans
    ⟨fun hl => let ⟨_, ht⟩ := L.some hl; ht, fun ht => L.all fun _ => ht⟩

end TR0.Upper.Universe
