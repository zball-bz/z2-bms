import TR0.Lower.Forest
import TR0.Lower.Transfer
import Forest.Pullback

/-!
# Conditional pullback reduction from `TR0.Lower` to an arithmetical forest action

This module is purely **conditional**: it introduces an explicit arithmetical
model-relative step relation `Action` agreeing with `SharpStep 0` on encoded
numeric forests in `fullModel`, defines the set-level closure property
`ClosedAt A M root`, and reduces `TR0.Lower k` to true arithmetical guards
implying `ClosedAt A M` at the encoded forest rendering of each
`TR0.Five.series k m` in every model of `TR0.theory (k + 1)`.

No unconditional `Action`, `ClosedAt`, `GuardedStops`, or `TR0.Lower` theorem
is asserted here; all `Guard` witnesses are built solely from proven true
arithmetical implications.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open YesMetaZFC.BMS StabilityFrame ConstructibleBridge
open ArithmeticPresentation (code_l decode_l decode_code_l)
open Z2BM4 Z2BMS.Matrix
open DiagramColumns (Num Real member zero)
open DiagramFormula (N S NT)
open CertifiedPresentation (Rel Holds)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open BMSBounds BMSBounds.Forest

/-- A uniformly arithmetical relation on numerals across all `sig`-structures
that agrees with `SharpStep 0` on encoded `Word.Text` values in `fullModel`. -/
structure Action where
  step : ∀ M : Structure.{0, 0, 0, 0} sig, Num M → Num M → Prop
  arith : ∀ {C : Uniform.Scene} {x y}, C.Val x → C.Val y →
    C.Ar (fun M s => step M (x M s) (y M s))
  standard : ∀ (v w : Word.Text),
    step fullModel (Encodable.encode v) (Encodable.encode w) ↔ SharpStep 0 v w

/-- Every `A.step`-closed real in `M` contains `root`. -/
def ClosedAt (A : Action) (M : Structure.{0, 0, 0, 0} sig) (root : Num M) : Prop :=
  ∀ X : Real M, (∀ x, (∀ y, A.step M x y → member y X) → member x X) → member root X

private theorem arith_before_subst {B F B' F' : SortContext sig}
    (a : Formula sig B F) (s : Substitution sig B F B' F')
    (h : Arithmetic (a.substitute s)) : Arithmetic a := by
  cases s with
  | id => exact h
  | map b f =>
    change Arithmetic (Formula.substituteMapped b f a) at h
    induction a generalizing B' F' with
    | truth | falsum | rel | equal => exact h
    | neg _ ih => exact ih _ _ h
    | imp _ _ l r | iff _ _ l r | disj _ _ l r | conj _ _ l r =>
      exact ⟨l _ _ h.1, r _ _ h.2⟩
    | forallE _ _ ih | existsE _ _ ih => exact ⟨h.1, ih _ _ h.2⟩

private theorem rowStep_arithmetic (h : Nat) : Arithmetic (BMSBounds.rowStep h) := by
  have hpath := (CertifiedPresentation.Raw.arithmetic h).2.2.2.2
  have hsteps := hpath.2.2.2.2.2.2
  have hat := hsteps.2.2.2.2.2.2
  exact arith_before_subst _ _ hat

private theorem simGuard (k : Nat) (A : Action) (b : Uniform.Chart (k + 2)) :
    Uniform.Guard (fun M => ∀ x y : Num M,
      Rel (BMSBounds.rowStep (k + 3)) y x → A.step M (b.op M x) (b.op M y)) := by
  apply Uniform.Guard.ofAr
  · apply Uniform.Scene.Ar.all
    apply Uniform.Scene.Ar.all
    apply Uniform.Scene.Ar.imp
    · exact (Uniform.last _).pairTest (Uniform.last _).wk
        (fun _ => Rel (BMSBounds.rowStep (k + 3)))
        (Uniform.Scene.Tm.rel (rowStep_arithmetic (k + 3)))
    · exact A.arith (b.val (Uniform.last _).wk) (b.val (Uniform.last _))
  · intro x y edge
    have hraw := ((CertifiedPresentation.guardedStep_read _ _ _ _ _).mp edge).1
    obtain ⟨hact, hstep⟩ := (CertifiedPresentation.Raw.rawStep_standard _ y x).mp hraw
    have hsharp := simulate (h := k + 2) (decode_l x).property hact.2 hstep
    have hbx : b.op fullModel x =
        Encodable.encode (Picture.render (k + 2) (decode_l x).val.raw) := b.std x
    have hby : b.op fullModel y =
        Encodable.encode (Picture.render (k + 2) (decode_l y).val.raw) := b.std y
    rw [hbx, hby]
    exact (A.standard _ _).mpr hsharp

private theorem rootGuard (k m : Nat) (b : Uniform.Chart (k + 2)) :
    Uniform.Guard (fun M =>
      b.op M (FormalEndpoint.number M (code_l (child (Five.cut k) m))) =
        FormalEndpoint.number M
          (Encodable.encode (Picture.render (k + 2) (Five.series k m)))) := by
  apply Uniform.Guard.ofAr
  · exact (b.val (Uniform.numeral _ _)).eq (Uniform.numeral _ _)
  · simp only [Picture.number_std]
    have hb : b.op fullModel (code_l (child (Five.cut k) m)) =
        Picture.image (k + 2) (code_l (child (Five.cut k) m)) := b.std _
    rw [hb, Picture.image, decode_code_l, Five.child_raw]

private theorem avoids_present {n h : Nat} {M : Structure.{0, 0, 0, 0} sig}
    (hm : Theory.Models M (BMSBounds.theory n)) (b : Uniform.Chart h) (Q : Real M) :
    ColumnDescent.Present (fun f : Num M => ∀ u : Num M, b.op M u = f → ¬ColumnDescent.bits Q u) := by
  obtain ⟨C, ⟨u⟩, _, _⟩ := ColumnDescent.Context.parameters Q Q (zero M) (zero M) (zero M) (zero M)
  have v : C.V (fun _ f => ∀ u : Num M, b.op M u = f → ¬ColumnDescent.bits Q u) := by
    unfold ColumnDescent.Context.V
    repeat' with_reducible (first
      | apply Uniform.FunctionCode.localize b
      | col_atom)
  exact v.realize hm u

/-- Pullback of `ClosedAt` along an encoded forest chart to `BMSBounds.StopsAt`. -/
theorem stopsAt_of_closed {k m : Nat} {A : Action} {M : Structure.{0, 0, 0, 0} sig}
    (hm : Theory.Models M (TR0.theory (k + 1))) (b : Uniform.Chart (k + 2))
    (hsim : ∀ x y : Num M,
      Rel (BMSBounds.rowStep (k + 3)) y x → A.step M (b.op M x) (b.op M y))
    (hroot : b.op M (FormalEndpoint.number M (code_l (child (Five.cut k) m))) =
      FormalEndpoint.number M
        (Encodable.encode (Picture.render (k + 2) (Five.series k m))))
    (hclosed : ClosedAt A M (FormalEndpoint.number M
      (Encodable.encode (Picture.render (k + 2) (Five.series k m))))) :
    BMSBounds.StopsAt (BMSBounds.rowStep (k + 3))
      (FormalEndpoint.number M (code_l (child (Five.cut k) m))) := by
  intro Q rootQ
  by_contra fail
  have down (u : Num M) (hu : member u Q) :
      ∃ z : Num M, Rel (BMSBounds.rowStep (k + 3)) z u ∧ member z Q := by
    by_contra no
    exact fail ⟨u, hu, fun z zu hz => no ⟨z, zu, hz⟩⟩
  obtain ⟨X, hX⟩ := avoids_present (TR0.models_ca hm) b Q
  have memX (f : Num M) : member f X ↔ ∀ u : Num M, b.op M u = f → ¬member u Q :=
    iff_of_eq (congrFun hX f)
  have closed : ∀ f : Num M, (∀ g : Num M, A.step M f g → member g X) → member f X := by
    intro f hf
    exact (memX f).mpr fun u hu uQ => by
      obtain ⟨z, zu, zQ⟩ := down u uQ
      have step : A.step M f (b.op M z) := hu ▸ hsim u z zu
      exact (memX (b.op M z)).mp (hf (b.op M z) step) z rfl zQ
  have atRoot : member (FormalEndpoint.number M
      (Encodable.encode (Picture.render (k + 2) (Five.series k m)))) X := hclosed X closed
  rw [← hroot] at atRoot
  exact (memX _).mp atRoot _ rfl rootQ

/-- Per-child guarded stopping certificate from guarded `ClosedAt` hypotheses for
any arithmetical forest action `A`. -/
theorem guarded_stops_of_closed (k : Nat) (A : Action)
    (h : ∀ m, Uniform.Guard (fun M => Theory.Models M (TR0.theory (k + 1)) →
      ClosedAt A M (FormalEndpoint.number M
        (Encodable.encode (Picture.render (k + 2) (TR0.Five.series k m)))))) :
    ∃ g : Nat → Sentence sig,
      (∀ m, Arithmetic (g m)) ∧
      (∀ m, (g m).TrueIn fullModel) ∧
      ∀ m, GuardedStops (k + 1) (k + 3) (child (Five.cut k) m) (g m) := by
  obtain ⟨b⟩ := Uniform.functionCode (Picture.image_pr (k + 2))
  have sim := simGuard k A b
  have combined (m : Nat) : Uniform.Guard (fun M =>
      Theory.Models M (TR0.theory (k + 1)) →
      Holds (BMSBounds.rowActive (k + 3))
        (FormalEndpoint.number M (code_l (child (Five.cut k) m))) →
      BMSBounds.StopsAt (BMSBounds.rowStep (k + 3))
        (FormalEndpoint.number M (code_l (child (Five.cut k) m)))) := by
    have all := (h m).both (sim.both (rootGuard k m b))
    refine (Uniform.Guard.ofTrue ?_).apply all
    intro M ⟨hclosed, hsim, hroot⟩ hm _
    exact stopsAt_of_closed hm b hsim hroot (hclosed hm)
  choose g ag hg hstop using combined
  exact ⟨g, ag, hg, fun m M hm gm => hstop m M gm hm⟩

/-- Conditional reduction of `TR0.Lower k` to guarded `ClosedAt` hypotheses for
any arithmetical forest action `A`. -/
theorem lower_of_closed (k : Nat) (A : Action)
    (h : ∀ m, Uniform.Guard (fun M => Theory.Models M (TR0.theory (k + 1)) →
      ClosedAt A M (FormalEndpoint.number M
        (Encodable.encode (Picture.render (k + 2) (TR0.Five.series k m)))))) :
    TR0.Lower k := by
  obtain ⟨g, ag, hg, hstop⟩ := guarded_stops_of_closed k A h
  exact lower_of_guarded_stops k g ag hg hstop

end TR0.LowerBound
