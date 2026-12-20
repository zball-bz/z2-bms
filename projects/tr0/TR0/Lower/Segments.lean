import TR0.Lower.Endpoint
import MatrixCut

/-!
# Guarded provability of generated initial segments below `TR0.Five.cut k`

From `Supplied (k + 1)`, every generated BM4 matrix `a` with
`rank a < rank (TR0.Five.cut k)` has every arithmetic presentation of its
initial segment proved in `TR0.theory (k + 1)` under a true arithmetic guard,
and admits a primitive-recursive arithmetic presentation proved directly in
`TR0.theory (k + 1)`.
-/

set_option autoImplicit false

namespace TR0.LowerBound

open YesMetaZFC.BMS StabilityFrame
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Z2BMS.Matrix
open ConstructibleBridge.ArithmeticPresentation (code_l)
open CertifiedPresentation (Binary)
open BMSBounds.MatrixCut (Presents formula inclusion)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (sentence)

/-- From `Supplied (k + 1)`, any arithmetic presentation of the initial segment
below a matrix `a` with `rank a < rank (TR0.Five.cut k)` has its minimum
principle proved in `TR0.theory (k + 1)` after conjoining a true arithmetic
guard. -/
theorem segment_of_supply (k : Nat) (sp : Supplied (k + 1)) {a : GeneratedArray}
    (ha : rank a < rank (TR0.Five.cut k)) {r : Binary}
    (ar : Arithmetic r) (pres : Presents a r) :
    ∃ g : Sentence sig, Arithmetic g ∧ g.TrueIn fullModel ∧
      Nonempty (HilbertDerivation (TR0.theory (k + 1)) []
        (sentence (BMSBounds.guardFormula g r))) := by
  have hex : ∃ m, rank a < rank (child (Five.cut k) m) := by
    by_contra hnone
    push Not at hnone
    have hle : rank (Five.cut k) ≤ rank a := by
      rw [Five.exact_sup k]
      exact Ordinal.iSup_le hnone
    exact ha.not_ge hle
  obtain ⟨m, hm⟩ := hex
  let c := child (Five.cut k) m
  have hac : GeneratedStrictDescent a c := rank_lt.mp hm
  have hc : HeightDescent.height_l c.val ≤ k + 3 := height_child_cut k m
  obtain ⟨gm, agm, hgm, hstop⟩ := stops_of_supply k sp
  let p := guardedCutPresentationOfStops (gm m) (agm m) (hgm m) (hstop m)
  have hsub : ∀ y x : Nat, interprets r y x → interprets p.formula y x := by
    intro y x hr
    obtain ⟨u, v, rfl, rfl, huv, hva⟩ := (pres y x).mp hr
    have hvc : GeneratedStrictDescent v c := hva.trans hac
    have huc : GeneratedStrictDescent u c := huv.trans hvc
    have hv : HeightDescent.height_l v.val ≤ k + 3 :=
      (BMSBounds.height_le_of_descent hvc).trans hc
    have hu : HeightDescent.height_l u.val ≤ k + 3 :=
      (BMSBounds.height_le_of_descent huc).trans hc
    exact (BMSBounds.guardedCut_standard
        (fixedHeightPresentation (k + 3)) (code_l c) (gm m) (hgm m) _ _).mpr
      (.inl ⟨sourceCodeLess hu hc huc, sourceCodeLess hv hc hvc,
        sourceCodeLess hu hv huv⟩)
  let g : Sentence sig := inclusion r p.formula
  have ag : Arithmetic g := BMSBounds.MatrixCut.inclusion_arithmetic ar p.arithmetic
  have hg : g.TrueIn fullModel := BMSBounds.MatrixCut.inclusion_read.mpr hsub
  refine ⟨g, ag, hg, ⟨Z2BMS.Logic.derive fun M hM => ?_⟩⟩
  refine (BMSBounds.Segment.minimum_iff _).mpr ?_
  refine BMSBounds.Segment.restrict
    ((BMSBounds.Segment.minimum_iff _).mp (p.derivation.sound hM Env.empty)) ?_
  intro y x hgr
  obtain ⟨hinc, hr⟩ := (BMSBounds.guard_read g r y x).mp hgr
  exact BMSBounds.MatrixCut.inclusion_read.mp hinc y x hr

/-- From `Supplied (k + 1)`, every matrix `a` with
`rank a < rank (TR0.Five.cut k)` admits a primitive-recursive arithmetic
presentation of its initial segment whose minimum principle is provable in
`TR0.theory (k + 1)`. -/
theorem presented_of_supply (k : Nat) (sp : Supplied (k + 1)) {a : GeneratedArray}
    (ha : rank a < rank (TR0.Five.cut k)) :
    ∃ r : Binary, Arithmetic r ∧ PrimrecRel (Z2BM4.interprets r) ∧ Presents a r ∧
      Nonempty (HilbertDerivation (TR0.theory (k + 1)) [] (sentence r)) := by
  let h := HeightDescent.height_l a.val
  have hp : Presents a (formula h a) := BMSBounds.MatrixCut.presents le_rfl
  have har : Arithmetic (formula h a) := BMSBounds.MatrixCut.arithmetic h a
  obtain ⟨g, ag, hg, hd⟩ := segment_of_supply k sp ha har hp
  refine ⟨BMSBounds.guardFormula g (formula h a),
    ⟨BMSBounds.arithmetic_subst _ _ ag, har⟩, ?_, hp.guard g hg, hd⟩
  exact (BMSBounds.MatrixCut.primitive h a).of_eq fun y x =>
    ((BMSBounds.guard_read (M := fullModel) _ _ y x).trans (and_iff_right hg)).symm

end TR0.LowerBound
