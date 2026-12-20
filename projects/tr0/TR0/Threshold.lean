import TR0.Equality
import TR0.Independence
import TR0.Lower.Segments

/-!
# Exact per-matrix provability and independence thresholds for `TR₀`

Combines the unconditional supply `TR0.Higher.supplied` (via
`TR0.LowerBound.presented_of_supply`) with the upper-bound independence lemma
`TR0.independent_of_above` to characterize the exact `TR₀` threshold of every
generated BM4 array `a : GeneratedArray` across all positive levels `k + 1`:

- `matrix_independent_iff`: universal statement over **every** arithmetic
  presentation `r` of the initial segment below `a`. Independence at level
  `k + 1` holds for all arithmetic presentations of `a` iff
  `rank (Five.cut k) ≤ rank a`.
- `matrix_provable_iff`: existential statement for a **fixed guarded**
  primitive-recursive arithmetic presentation `r` (constructed by
  `LowerBound.presented_of_supply` by conjoining a true arithmetic guard, as in
  `LowerBound.segment_of_supply`). Such a presentation is provable in
  `TR0.theory (k + 1)` iff `GeneratedStrictDescent a (Five.cut k)`. This does
  not claim provability of every arbitrary (unguarded) presentation of `a`.
- `matrix_threshold`: produces a **single fixed** guarded primitive-recursive
  arithmetic presentation `r` of `a` that works simultaneously at every
  positive level `k + 1`, being provable in `TR0.theory (k + 1)` iff
  `GeneratedStrictDescent a (Five.cut k)` and independent of
  `TR0.theory (k + 1)` iff `¬ GeneratedStrictDescent a (Five.cut k)`.
  The lower-bound proof is obtained once at the least `k₀` with
  `rank a < rank (Five.cut k₀)` and transported upward by `theory_mono`,
  while earlier levels follow from `independent_of_above` (which holds for
  every arithmetic presentation).

All results apply strictly to positive levels `k + 1 ≥ 1`; older corollaries
in `TR0.Equality`, `TR0.Independence`, and `TR0.Lower.Segments` remain
unchanged.
-/

set_option autoImplicit false

namespace TR0

open YesMetaZFC.BMS StabilityFrame
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BMS.Matrix
open Z2BM4.CertifiedPresentation (Binary)
open Item1IntrinsicSevenChallenger (sentence)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

/-- Universal independence characterization at positive level `k + 1`:
**every** arithmetic presentation `r` of the generated initial segment below
`a` has its minimum principle independent of `TR0.theory (k + 1)` iff
`rank (Five.cut k) ≤ rank a`.

The reverse direction applies to every arithmetic presentation via
`independent_of_above`; the forward direction refutes universality below
`Five.cut k` using the fixed guarded presentation supplied by
`LowerBound.presented_of_supply`. -/
theorem matrix_independent_iff (k : Nat) (a : GeneratedArray) :
    (∀ r : Binary, Arithmetic r → BMSBounds.MatrixCut.Presents a r →
      Independent (k + 1) (sentence r)) ↔
    rank (Five.cut k) ≤ rank a := by
  constructor
  · intro hall
    by_contra hnot
    obtain ⟨r, ar, _, pres, hprov⟩ :=
      LowerBound.presented_of_supply k (Higher.supplied k) (lt_of_not_ge hnot)
    exact (hall r ar pres).1 hprov
  · intro hle r ar pres
    exact independent_of_above hle ar pres le_rfl

/-- Existential provability characterization at positive level `k + 1`: there
exists a **fixed guarded** primitive-recursive arithmetic presentation `r` of
the generated initial segment below `a` whose minimum principle is provable in
`TR0.theory (k + 1)` iff `GeneratedStrictDescent a (Five.cut k)`.

Unlike `matrix_independent_iff`, this asserts provability for the guarded
presentation built by `LowerBound.presented_of_supply` (compare
`LowerBound.segment_of_supply`), not for every unguarded presentation of `a`. -/
theorem matrix_provable_iff (k : Nat) (a : GeneratedArray) :
    (∃ r : Binary, Arithmetic r ∧ PrimrecRel (Z2BM4.interprets r) ∧
      BMSBounds.MatrixCut.Presents a r ∧
      Nonempty (HilbertDerivation (TR0.theory (k + 1)) [] (sentence r))) ↔
    GeneratedStrictDescent a (Five.cut k) := by
  constructor
  · rintro ⟨r, ar, _, pres, hprov⟩
    by_contra hnot
    have hle : rank (Five.cut k) ≤ rank a :=
      not_lt.mp fun hlt => hnot (rank_lt.mp hlt)
    exact (independent_of_above hle ar pres le_rfl).1 hprov
  · intro hdesc
    exact LowerBound.presented_of_supply k (Higher.supplied k) (rank_lt.mpr hdesc)

/-- Exact uniform threshold for every generated BM4 array `a`: there exists a
**single fixed** guarded primitive-recursive arithmetic presentation `r` of
the initial segment below `a` whose minimum principle is provable in
`TR0.theory (k + 1)` iff `GeneratedStrictDescent a (Five.cut k)` and
independent of `TR0.theory (k + 1)` iff `¬ GeneratedStrictDescent a (Five.cut k)`.

The positive derivation is obtained once from `LowerBound.presented_of_supply`
at the least `k₀` with `rank a < rank (Five.cut k₀)` (using a true arithmetic
guard, distinct from quantifying over every unguarded presentation) and lifted
to all `k ≥ k₀` by `theory_mono`, soundness, and completeness. At all `k` with
`¬ GeneratedStrictDescent a (Five.cut k)`, independence holds for every
arithmetic presentation by `independent_of_above`. -/
theorem matrix_threshold (a : GeneratedArray) :
    ∃ r : Binary, Arithmetic r ∧ PrimrecRel (Z2BM4.interprets r) ∧
      BMSBounds.MatrixCut.Presents a r ∧
      (∀ k, Nonempty (HilbertDerivation (TR0.theory (k + 1)) [] (sentence r)) ↔
        GeneratedStrictDescent a (Five.cut k)) ∧
      ∀ k, Independent (k + 1) (sentence r) ↔
        ¬ GeneratedStrictDescent a (Five.cut k) := by
  have hex : ∃ k, rank a < rank (Five.cut k) := by
    by_contra hnone
    push Not at hnone
    have hle : Z2BM4.z2Ordinal ≤ rank a := by
      rw [← Five.cuts_cofinal]
      exact Ordinal.iSup_le hnone
    rw [Z2BM4.z2_eq_bm4] at hle
    letI : IsWellOrder GeneratedArray GeneratedStrictDescent := Z2BMS.Matrix.wo
    exact (Ordinal.typein_lt_type GeneratedStrictDescent a).not_ge hle
  classical
  let k0 := Nat.find hex
  have hk0 : rank a < rank (Five.cut k0) := Nat.find_spec hex
  obtain ⟨r, ar, prim, pres, ⟨d⟩⟩ :=
    LowerBound.presented_of_supply k0 (Higher.supplied k0) hk0
  have hprov : ∀ k,
      Nonempty (HilbertDerivation (TR0.theory (k + 1)) [] (sentence r)) ↔
        GeneratedStrictDescent a (Five.cut k) := by
    intro k
    constructor
    · intro hp
      by_contra hnot
      have hle : rank (Five.cut k) ≤ rank a :=
        not_lt.mp fun hlt => hnot (rank_lt.mp hlt)
      exact (independent_of_above hle ar pres le_rfl).1 hp
    · intro hdesc
      have hk0_le : k0 ≤ k := Nat.find_min' hex (rank_lt.mpr hdesc)
      exact ⟨Z2BMS.Logic.derive fun _ hm =>
        d.sound (fun _ hs => hm _ (theory_mono (Nat.succ_le_succ hk0_le) hs)) Env.empty⟩
  refine ⟨r, ar, prim, pres, hprov, fun k => ?_⟩
  constructor
  · intro hind hdesc
    exact hind.1 ((hprov k).mpr hdesc)
  · intro hnot
    have hle : rank (Five.cut k) ≤ rank a :=
      not_lt.mp fun hlt => hnot (rank_lt.mp hlt)
    exact independent_of_above hle ar pres le_rfl

end TR0
