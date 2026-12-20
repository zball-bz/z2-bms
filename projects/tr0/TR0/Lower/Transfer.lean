import TR0.Calibration
import Primitive

/-!
# Conditional lower-bound transfer from pointed stopping to `TR0.Lower`

This module is purely **conditional**: it does not prove `Stops`, `GuardedStops`,
or `TR0.Lower k` unconditionally. It isolates the transfer step showing that if,
in every model of `TR0.theory n`, the guarded BM4 edge relation
`BMSBounds.rowStep h` stops at the numeral code `code_l a` whenever that code is
`BMSBounds.rowActive h`, then the unguarded arithmetic cut presentation
`BMSBounds.cutFormula (fixedHeightPresentation h).formula (code_l a)` yields a
primitive-recursive `Z2BMS.Logic.Presentation (TR0.theory n)` whose order type
strictly exceeds `Z2BMS.Matrix.rank a`.

Main results:
- `Stops n h a`: the unguarded pointed stopping condition in models of `TR0.theory n`.
- `exists_primitive_of_stops`: from `height_l a.val ≤ h` and `Stops n h a`, produces
  `p : Z2BMS.Logic.Presentation (TR0.theory n)` with `PrimrecRel p.lt` and
  `rank a < p.type (TR0.full_models n)`, via `BMSBounds.cutMinimumOfStops`,
  `TR0.models_ca`, and `Z2BMS.Logic.derive`.
- `lower_of_stops`: applies this at `n = k + 1` and `h = k + 3` to every child
  `child (Five.cut k) m` to obtain `TR0.Lower k`.
- `GuardedStops`, `exists_primitive_of_guarded_stops`, `lower_of_guarded_stops`:
  analogous conditional variant allowing a true arithmetical sentence guard
  (possibly depending on `m`), while keeping the unguarded entry point primary.
-/

namespace TR0.LowerBound

open YesMetaZFC.BMS StabilityFrame
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BMS.Matrix
open ConstructibleBridge.ArithmeticPresentation (code_l decode_code_l norm_code_l)
open CertifiedPresentation (Holds)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (sentence)

attribute [local instance] Z2BMS.Matrix.wo

/-- Conditional pointed stopping hypothesis at a generated matrix `a`: in every
model of `TR0.theory n`, if the numeral code of `a` is active at row ceiling `h`,
then the guarded step relation `BMSBounds.rowStep h` stops at it. -/
def Stops (n h : Nat) (a : GeneratedArray) : Prop :=
  ∀ M : Structure.{0, 0, 0, 0} sig, Theory.Models M (TR0.theory n) →
    Holds (BMSBounds.rowActive h) (FormalEndpoint.number M (code_l a)) →
    BMSBounds.StopsAt (BMSBounds.rowStep h) (FormalEndpoint.number M (code_l a))

/-- Conditional guarded variant of `Stops`, requiring stopping only in models of
`TR0.theory n` that also satisfy a chosen sentence `g`. -/
def GuardedStops (n h : Nat) (a : GeneratedArray) (g : Sentence sig) : Prop :=
  ∀ M : Structure.{0, 0, 0, 0} sig, Theory.Models M (TR0.theory n) → g.TrueIn M →
    Holds (BMSBounds.rowActive h) (FormalEndpoint.number M (code_l a)) →
    BMSBounds.StopsAt (BMSBounds.rowStep h) (FormalEndpoint.number M (code_l a))

private theorem cut_trans (p : Z2BM4.Presentation) (c : Nat) {x y z : Nat} :
    BMSBounds.CutLT p.lt c x y → BMSBounds.CutLT p.lt c y z →
      BMSBounds.CutLT p.lt c x z := by
  intro xy yz
  by_cases hx : p.lt x c <;> by_cases hy : p.lt y c <;> by_cases hz : p.lt z c <;>
    simp [BMSBounds.CutLT, hx, hy, hz] at xy yz ⊢
  · exact p.transitive xy yz
  · exact xy.trans yz

private theorem cut_total (p : Z2BM4.Presentation) (c x y : Nat) :
    x = y ∨ BMSBounds.CutLT p.lt c x y ∨ BMSBounds.CutLT p.lt c y x := by
  by_cases hx : p.lt x c <;> by_cases hy : p.lt y c <;> simp [BMSBounds.CutLT, hx, hy]
  · exact p.comparable x y
  · omega

private theorem sourceCodeLess {h : Nat} {a b : GeneratedArray}
    (ha : HeightDescent.height_l a.val ≤ h) (hb : HeightDescent.height_l b.val ≤ h)
    (ab : GeneratedStrictDescent a b) :
    (fixedHeightPresentation h).lt (code_l a) (code_l b) := by
  apply (CertifiedPresentation.Raw.standard _ _ _).mpr
  apply Or.inr; apply Or.inr
  simpa only [Comparison.Active, decode_code_l, norm_code_l, true_and, eq_self] using
    And.intro ha (And.intro hb ab)

private theorem rank_lt_of_cutLT {n h : Nat} {a : GeneratedArray}
    (ha : HeightDescent.height_l a.val ≤ h)
    (p : Z2BMS.Logic.Presentation (TR0.theory n))
    (read : ∀ y x, p.lt y x ↔
      BMSBounds.CutLT (fixedHeightPresentation h).lt (code_l a) y x) :
    rank a < p.type (TR0.full_models n) := by
  letI := p.isWellOrder (TR0.full_models n)
  let base := fixedHeightPresentation h
  let c := code_l a
  have notc : ¬ base.lt c c := base.wellFounded.irrefl.irrefl _
  have hbound : rank a ≤ Ordinal.typein p.lt c := by
    unfold rank
    rw [← Ordinal.type_subrel, ← Ordinal.type_subrel]
    apply Ordinal.type_le_iff'.mpr
    let A := {b : GeneratedArray // GeneratedStrictDescent b a}
    have hb (b : A) : HeightDescent.height_l b.val.val ≤ h :=
      (BMSBounds.height_le_of_descent b.property).trans ha
    have mem (b : A) : base.lt (code_l b.val) c :=
      sourceCodeLess (hb b) ha b.property
    let f (b : A) : {i : Nat // p.lt i c} :=
      ⟨code_l b.val, (read _ _).mpr (.inr (.inl ⟨mem b, notc⟩))⟩
    refine ⟨RelEmbedding.ofMonotone f (fun x y xy => ?_)⟩
    exact (read _ _).mpr (.inl ⟨mem x, mem y, sourceCodeLess (hb x) (hb y) xy⟩)
  exact hbound.trans_lt (Ordinal.typein_lt_type p.lt c)

/-- Derive the minimum principle for the unguarded arithmetic cut at `code_l a`
in `TR0.theory n` from the conditional stopping hypothesis `Stops n h a`. -/
noncomputable def cutDerivationOfStops {n h : Nat} {a : GeneratedArray}
    (hs : Stops n h a) :
    HilbertDerivation (TR0.theory n) []
      (sentence (BMSBounds.cutFormula (fixedHeightPresentation h).formula (code_l a))) :=
  Z2BMS.Logic.derive fun M hm =>
    BMSBounds.cutMinimumOfStops (TR0.models_ca hm)
      (BMSBounds.rowActive h) (BMSBounds.rowStep h) (code_l a)
      (CertifiedPresentation.Raw.arithmetic h) (hs M hm)

/-- The unguarded `TR0.theory n` presentation built from `Stops n h a`. -/
noncomputable def cutPresentationOfStops {n h : Nat} {a : GeneratedArray}
    (hs : Stops n h a) :
    Z2BMS.Logic.Presentation (TR0.theory n) where
  formula := BMSBounds.cutFormula (fixedHeightPresentation h).formula (code_l a)
  arithmetic := BMSBounds.cutFormula_arithmetic _ _ (fixedHeightPresentation h).arithmetic
  recursive :=
    (BMSBounds.cutLT_computable _ (fixedHeightPresentation h).recursive (code_l a)).of_eq
      fun _ => (BMSBounds.cutFormula_read _ _ _ _).symm
  transitive := fun ab bc =>
    (BMSBounds.cutFormula_read _ _ _ _).mpr
      (cut_trans (fixedHeightPresentation h) (code_l a)
        ((BMSBounds.cutFormula_read _ _ _ _).mp ab)
        ((BMSBounds.cutFormula_read _ _ _ _).mp bc))
  comparable := fun x y =>
    (cut_total (fixedHeightPresentation h) (code_l a) x y).imp_right
      (Or.imp (BMSBounds.cutFormula_read _ _ _ _).mpr
        (BMSBounds.cutFormula_read _ _ _ _).mpr)
  derivation := cutDerivationOfStops hs

/-- Conditional transfer theorem: if `height_l a.val ≤ h` and `Stops n h a`, then
the unguarded cut presentation at `code_l a` is primitive recursive and has order
type strictly greater than `rank a`. -/
theorem exists_primitive_of_stops {n h : Nat} {a : GeneratedArray}
    (ha : HeightDescent.height_l a.val ≤ h) (hs : Stops n h a) :
    ∃ p : Z2BMS.Logic.Presentation (TR0.theory n),
      PrimrecRel p.lt ∧ rank a < p.type (TR0.full_models n) := by
  let p := cutPresentationOfStops hs
  have hpr : PrimrecRel p.lt :=
    (BMSBounds.Primitive.cut_pr (BMSBounds.Primitive.fixed_pr h) (code_l a)).of_eq
      fun y x => (BMSBounds.cutFormula_read (fixedHeightPresentation h).formula (code_l a) y x).symm
  exact ⟨p, hpr, rank_lt_of_cutLT ha p (BMSBounds.cutFormula_read _ _)⟩

private theorem height_cut (k : Nat) :
    HeightDescent.height_l (Five.cut k).val = k + 3 := by
  unfold HeightDescent.height_l
  rw [Five.cut_raw k]
  have hu : UniformHeight (k + 3) (Five.target k) := by
    intro col hcol
    simp only [Five.target, Five.group, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hcol
    rcases hcol with rfl | rfl | rfl | rfl | rfl <;> simp [List.length_replicate]
  apply le_antisymm (trimHeight_le_of_uniform hu)
  have hmem : List.replicate (k + 3) 1 ∈ Five.target k := by
    simp [Five.target, Five.group]
  calc
    k + 3 = supportHeight (List.replicate (k + 3) 1) := by
      simp [supportHeight_replicate_one]
    _ ≤ trimHeight (Five.target k) := supportHeight_le_trimHeight_of_mem hmem

private theorem height_child_cut (k m : Nat) :
    HeightDescent.height_l (child (Five.cut k) m).val ≤ k + 3 := by
  have hne : (Five.cut k).val.raw ≠ [] := by
    rw [Five.cut_raw k]
    simp [Five.target, Five.group]
  exact (BMSBounds.height_le_of_descent (child_strictDescent hne m)).trans_eq (height_cut k)

/-- Conditional reduction of `TR0.Lower k` to the unguarded stopping principle at
height ceiling `k + 3` for every child of `TR0.Five.cut k`. -/
theorem lower_of_stops (k : Nat)
    (h : ∀ m, Stops (k + 1) (k + 3) (child (Five.cut k) m)) :
    TR0.Lower k := by
  intro m
  obtain ⟨p, _, hp⟩ := exists_primitive_of_stops (height_child_cut k m) (h m)
  exact ⟨p, hp⟩

/-- Derive the minimum principle for the guarded arithmetic cut at `code_l a`
in `TR0.theory n` from `GuardedStops n h a g`. -/
noncomputable def guardedCutDerivationOfStops {n h : Nat} {a : GeneratedArray}
    (g : Sentence sig) (hs : GuardedStops n h a g) :
    HilbertDerivation (TR0.theory n) []
      (sentence (BMSBounds.guardFormula g
        (BMSBounds.cutFormula (fixedHeightPresentation h).formula (code_l a)))) :=
  Z2BMS.Logic.derive fun M hm => by
    apply (Item1CounterexampleSource.satisfies_iff_minimumSentence language.toMembership _ M).mp
    apply (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mpr
    intro P occupied
    by_cases hgm : g.TrueIn M
    · have min :=
        (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership _ M).mp
          ((Item1CounterexampleSource.satisfies_iff_minimumSentence
              language.toMembership _ M).mpr
            (BMSBounds.cutMinimumOfStops (TR0.models_ca hm)
              (BMSBounds.rowActive h) (BMSBounds.rowStep h) (code_l a)
              (CertifiedPresentation.Raw.arithmetic h) (hs M hm hgm)))
      obtain ⟨i, hi, least⟩ := min P occupied
      exact ⟨i, hi, fun j ji => least j ((BMSBounds.guard_read _ _ j i).mp ji).2⟩
    · obtain ⟨i, hi⟩ := occupied
      exact ⟨i, hi, fun j ji _ => hgm ((BMSBounds.guard_read _ _ j i).mp ji).1⟩

/-- The guarded `TR0.theory n` presentation built from a true arithmetical guard
`g` and `GuardedStops n h a g`. -/
noncomputable def guardedCutPresentationOfStops {n h : Nat} {a : GeneratedArray}
    (g : Sentence sig) (ag : Arithmetic g) (hg : g.TrueIn fullModel)
    (hs : GuardedStops n h a g) :
    Z2BMS.Logic.Presentation (TR0.theory n) where
  formula := BMSBounds.guardFormula g
    (BMSBounds.cutFormula (fixedHeightPresentation h).formula (code_l a))
  arithmetic :=
    ⟨BMSBounds.arithmetic_subst _ _ ag,
      BMSBounds.cutFormula_arithmetic _ _ (fixedHeightPresentation h).arithmetic⟩
  recursive :=
    (BMSBounds.cutLT_computable _ (fixedHeightPresentation h).recursive (code_l a)).of_eq
      fun _ => (BMSBounds.guardedCut_standard _ _ _ hg _ _).symm
  transitive := fun ab bc =>
    (BMSBounds.guardedCut_standard _ _ _ hg _ _).mpr
      (cut_trans (fixedHeightPresentation h) (code_l a)
        ((BMSBounds.guardedCut_standard _ _ _ hg _ _).mp ab)
        ((BMSBounds.guardedCut_standard _ _ _ hg _ _).mp bc))
  comparable := fun x y =>
    (cut_total (fixedHeightPresentation h) (code_l a) x y).imp_right
      (Or.imp (BMSBounds.guardedCut_standard _ _ _ hg _ _).mpr
        (BMSBounds.guardedCut_standard _ _ _ hg _ _).mpr)
  derivation := guardedCutDerivationOfStops g hs

/-- Conditional guarded transfer theorem: given a true arithmetical guard `g`,
`height_l a.val ≤ h`, and `GuardedStops n h a g`, yields a primitive-recursive
`Z2BMS.Logic.Presentation (TR0.theory n)` strictly above `rank a`. -/
theorem exists_primitive_of_guarded_stops {n h : Nat} {a : GeneratedArray}
    (ha : HeightDescent.height_l a.val ≤ h)
    (g : Sentence sig) (ag : Arithmetic g) (hg : g.TrueIn fullModel)
    (hs : GuardedStops n h a g) :
    ∃ p : Z2BMS.Logic.Presentation (TR0.theory n),
      PrimrecRel p.lt ∧ rank a < p.type (TR0.full_models n) := by
  let p := guardedCutPresentationOfStops g ag hg hs
  have hpr : PrimrecRel p.lt :=
    (BMSBounds.Primitive.cut_pr (BMSBounds.Primitive.fixed_pr h) (code_l a)).of_eq
      fun y x => (BMSBounds.guardedCut_standard (fixedHeightPresentation h) (code_l a) g hg y x).symm
  exact ⟨p, hpr, rank_lt_of_cutLT ha p (BMSBounds.guardedCut_standard _ _ _ hg)⟩

/-- Conditional reduction of `TR0.Lower k` to guarded stopping hypotheses with
chosen true arithmetical guards `g m`. -/
theorem lower_of_guarded_stops (k : Nat)
    (g : Nat → Sentence sig)
    (ag : ∀ m, Arithmetic (g m))
    (hg : ∀ m, (g m).TrueIn fullModel)
    (h : ∀ m, GuardedStops (k + 1) (k + 3) (child (Five.cut k) m) (g m)) :
    TR0.Lower k := by
  intro m
  obtain ⟨p, _, hp⟩ :=
    exists_primitive_of_guarded_stops (height_child_cut k m) (g m) (ag m) (hg m) (h m)
  exact ⟨p, hp⟩

end TR0.LowerBound
