import TR0.Theory.Scheme
import Fragment

/-!
# Transfinite recursion theory $\mathrm{TR}_n$ and standard-model validity

Defines the hierarchy of theories `TR0.theory n` extending the base
arithmetic/comprehension fragment `BMSBounds.theory 0` by the literal
transfinite recursion scheme `scheme a` for all operators `a` with prefix
`BMSBounds.Prefix true n a`.

Also proves monotonicity for `n ≤ m`, the full model-theoretic
characterization `models_iff`, existence of recursion solutions for arbitrary
semantic operators along any internal well-order in `fullModel`, and
standard-model validity `full_models`.
-/

namespace TR0

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real member pair column)

/-- The transfinite recursion theory `TR_n`: the base theory
`BMSBounds.theory 0` together with the literal transfinite recursion scheme for
every operator `a` of prefix complexity `BMSBounds.Prefix true n a`. -/
inductive theory (n : Nat) : Theory sig where
  | base {s} : BMSBounds.theory 0 s → theory n s
  | recursion {F} (a : Operator F) (ok : BMSBounds.Prefix true n a) :
      theory n (scheme a)

/-- Prefix complexity is monotone in the bound, via iterated `Prefix.weaken`. -/
theorem prefix_mono {u : Bool} {n m : Nat} {B F : SortContext sig}
    {a : Formula sig B F} (hnm : n ≤ m) (ok : BMSBounds.Prefix u n a) :
    BMSBounds.Prefix u m a := by
  induction hnm with
  | refl => exact ok
  | step _ ih => exact .weaken ih

/-- Inclusion of recursion theories for `n ≤ m` via `BMSBounds.Prefix.weaken`. -/
theorem theory_mono {n m : Nat} (hnm : n ≤ m) {s : Sentence sig}
    (h : theory n s) : theory m s := by
  cases h with
  | base hb => exact .base hb
  | recursion a ok => exact .recursion a (prefix_mono hnm ok)

/-- Full semantic characterization of `theory n` in an arbitrary
`sig`-structure `M`: the base theory holds and every `Π¹ₙ`-prefixed operator
has a solution along every internal strict well-order under every parameter
environment. No external well-foundedness assumption is imposed outside the
standard model. -/
theorem models_iff {M : Structure.{0, 0, 0, 0} sig} (n : Nat) :
    Theory.Models M (theory n) ↔
      Theory.Models M (BMSBounds.theory 0) ∧
      ∀ {F : SortContext sig} (a : Operator F), BMSBounds.Prefix true n a →
        ∀ (η : Env M [] F) (D R : Real M), InternalWO D R →
          ∃ H : Real M, Solution D R (evalOp a η) H := by
  constructor
  · intro h
    refine ⟨fun s hs => h s (.base hs), ?_⟩
    intro F a ok
    exact (scheme_iff a).mp (h (scheme a) (.recursion a ok))
  · rintro ⟨hbase, hrec⟩ s hs
    cases hs with
    | base hb => exact hbase _ hb
    | recursion a ok => exact (scheme_iff a).mpr (hrec a ok)

private theorem restricted_wellFounded {D R : Real fullModel}
    (hwo : InternalWO D R) :
    WellFounded (fun j i : Num fullModel =>
      member j D ∧ member i D ∧ column R j i) := by
  let e : Num fullModel → Num fullModel → Prop :=
    fun j i => member j D ∧ member i D ∧ column R j i
  have pred_of_not_acc : ∀ i, ¬ Acc e i → ∃ j, e j i ∧ ¬ Acc e j := by
    intro i hna
    by_contra hno
    apply hna
    refine Acc.intro i fun j hji => ?_
    by_contra hjna
    exact hno ⟨j, hji, hjna⟩
  have mem_of_not_acc : ∀ i, ¬ Acc e i → member i D := by
    intro i hna
    obtain ⟨j, hji, _⟩ := pred_of_not_acc i hna
    exact hji.2.1
  refine ⟨fun x => ?_⟩
  by_contra hxna
  have hxD : member x D := mem_of_not_acc x hxna
  let U : Real fullModel := fun i => member i D ∧ ¬ Acc e i
  obtain ⟨i, hiU, hiD, hleast⟩ := hwo.2.2.2 U ⟨x, ⟨hxD, hxna⟩, hxD⟩
  obtain ⟨j, hji, hjna⟩ := pred_of_not_acc i hiU.2
  exact hleast j ⟨hji.1, hjna⟩ hji.1 hji.2.2

/-- In the standard model `fullModel`, every internal strict well-order
supports a recursion solution for an arbitrary semantic operator `op`. -/
theorem exists_solution_fullModel (D R : Real fullModel)
    (op : Num fullModel → Num fullModel → Real fullModel → Prop)
    (hwo : InternalWO D R) :
    ∃ H : Real fullModel, Solution D R op H := by
  let e : Num fullModel → Num fullModel → Prop :=
    fun j i => member j D ∧ member i D ∧ column R j i
  have hwf : WellFounded e := restricted_wellFounded hwo
  let step : ∀ i : Num fullModel, (∀ j, e j i → Nat → Prop) → Nat → Prop :=
    fun i rec =>
      let V : Real fullModel := fun c =>
        ∃ j, ∃ t, ∃ h : e j i, c = pair j t ∧ rec j h t
      fun t => op i t V
  let stage : Num fullModel → Nat → Prop := hwf.fix step
  let prior : Num fullModel → Real fullModel := fun i c =>
    ∃ j t, e j i ∧ c = pair j t ∧ stage j t
  have stage_eq : ∀ i, stage i = fun t => op i t (prior i) := by
    intro i
    change hwf.fix step i = fun t => op i t (prior i)
    rw [WellFounded.fix_eq]
    have hV :
        (fun c => ∃ j, ∃ t, ∃ _ : e j i, c = pair j t ∧ stage j t) = prior i := by
      funext c
      apply propext
      constructor
      · rintro ⟨j, t, h, hc, hst⟩
        exact ⟨j, t, h, hc, hst⟩
      · rintro ⟨j, t, h, hc, hst⟩
        exact ⟨j, t, h, hc, hst⟩
    exact congrArg (fun V => fun t => op i t V) hV
  let H : Real fullModel := fun c =>
    ∃ i t, member i D ∧ c = pair i t ∧ stage i t
  have col_iff : ∀ {j t}, member j D → (column H j t ↔ stage j t) := by
    intro j t hjD
    constructor
    · rintro ⟨i, t', _, heq, hst⟩
      obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective fullModel_models heq
      exact hst
    · intro hst
      exact ⟨j, t, hjD, rfl, hst⟩
  have prev_iff : ∀ {i}, member i D → Previous D R H i (prior i) := by
    intro i hiD c
    constructor
    · rintro ⟨j, t, ⟨hjD, _, hRji⟩, hc, hst⟩
      exact ⟨j, t, hjD, hRji, hc, (col_iff hjD).mpr hst⟩
    · rintro ⟨j, t, hjD, hRji, hc, hHjt⟩
      exact ⟨j, t, ⟨hjD, hiD, hRji⟩, hc, (col_iff hjD).mp hHjt⟩
  refine ⟨H, ?_, ?_⟩
  · rintro c ⟨i, t, hiD, hc, _⟩
    exact ⟨i, t, hiD, hc⟩
  · intro i hiD
    refine ⟨prior i, prev_iff hiD, fun t => ?_⟩
    exact (col_iff hiD).trans (Iff.of_eq (congrFun (stage_eq i) t))

/-- Every theory `TR_n` holds in the standard full model `fullModel`. -/
theorem full_models (n : Nat) : Theory.Models fullModel (theory n) := by
  rw [models_iff]
  refine ⟨fun s hs => fullModel_models s (BMSBounds.theory_sub_z2 0 hs), ?_⟩
  intro F a _ η D R hwo
  exact exists_solution_fullModel D R (evalOp a η) hwo

end TR0
