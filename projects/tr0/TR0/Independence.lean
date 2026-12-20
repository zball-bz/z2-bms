import TR0.Consequences
import MatrixCut

/-!
# Independence and exact provability thresholds for `TR₀`

Transfers `BMSBounds.MatrixCut` comparisons into the `TR₀` hierarchy:
- `Independent n s`: neither `s` nor `¬s` has a finite Hilbert derivation from
  `TR0.theory n`.
- `independent_of_above`: every arithmetic formula presenting a generated BM4
  initial segment of rank at least `rank (Five.cut k)` yields a minimum-principle
  sentence independent of `TR0.theory n` for all `n ≤ k + 1`.
- `cut_threshold`: any generated BM4 array strictly between `rank (Five.cut k)`
  (inclusive) and `BMSBounds.pto (k + 2)` (exclusive) admits a single primitive
  recursive arithmetic presentation whose minimum principle is provable in
  `TR0.theory n` iff `k + 2 ≤ n` and independent of `TR0.theory n` iff
  `n ≤ k + 1`.
- `five_threshold`: specializes `cut_threshold` to `Five.cut k`.
-/

set_option autoImplicit false

namespace TR0

open YesMetaZFC.BMS StabilityFrame
open ConstructibleBridge.ArithmeticPresentation (code_l decode_l decode_code_l)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BMS.Matrix
open Z2BM4.CertifiedPresentation (Binary)
open Item1IntrinsicSevenChallenger (sentence)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

/-- Independence from `TR0.theory n` in terms of finite Hilbert derivations of
both polarities. -/
def Independent (n : Nat) (s : Sentence sig) : Prop :=
  (¬ Nonempty (HilbertDerivation (theory n) [] s)) ∧
    ¬ Nonempty (HilbertDerivation (theory n) [] (.neg s))

/-- Every arithmetic presentation of a generated BM4 initial segment at or above
`rank (Five.cut k)` has a minimum principle independent of `TR0.theory n` for all
`n ≤ k + 1`. -/
theorem independent_of_above {k : Nat} {a : GeneratedArray} {r : Binary}
    (ha : rank (Five.cut k) ≤ rank a)
    (ar : Arithmetic r)
    (pres : BMSBounds.MatrixCut.Presents a r)
    {n : Nat} (hn : n ≤ k + 1) :
    Independent n (sentence r) := by
  letI : IsWellOrder GeneratedArray GeneratedStrictDescent := Z2BMS.Matrix.wo
  let q : Nat → Ordinal.{0} := fun y =>
    open scoped Classical in
    if code_l (decode_l y) = y ∧ GeneratedStrictDescent (decode_l y) a then
      rank (decode_l y)
    else
      0
  have hcover : ∀ α, α < rank (Five.cut k) → ∃ y, q y = α := by
    intro α hα
    have hlt_a : α < rank a := lt_of_lt_of_le hα ha
    have hlt_type : α < Ordinal.type GeneratedStrictDescent :=
      lt_trans hlt_a (Ordinal.typein_lt_type GeneratedStrictDescent a)
    obtain ⟨u, hu⟩ := Ordinal.typein_surj GeneratedStrictDescent hlt_type
    have hrank_u : rank u = α := hu
    have hdesc_u : GeneratedStrictDescent u a := rank_lt.mp (hrank_u.symm ▸ hlt_a)
    refine ⟨code_l u, ?_⟩
    simp [q, decode_code_l, hdesc_u, hrank_u]
  have hedge : ∀ y x, 0 < q y → q y < q x → Z2BM4.interprets r y x := by
    intro y x hpos hlt
    have hy : code_l (decode_l y) = y ∧ GeneratedStrictDescent (decode_l y) a := by
      by_contra h
      simp [q, h] at hpos
    have hx : code_l (decode_l x) = x ∧ GeneratedStrictDescent (decode_l x) a := by
      by_contra h
      simp [q, h] at hlt
    have hqy : q y = rank (decode_l y) := by simp [q, hy]
    have hqx : q x = rank (decode_l x) := by simp [q, hx]
    rw [hqy, hqx] at hlt
    exact (pres y x).mpr ⟨decode_l y, decode_l x, hy.1, hx.1, rank_lt.mp hlt, hx.2⟩
  have href := Upper.refute_challenge (Tag := Upper.Tag) (k := k)
    (Upper.rules q).eval r ar q hcover hedge (Upper.rules_eval_seed q)
  have hall := (Upper.Universe.closed_generic (Tag := Upper.Tag) (k := k)).both
    ((Upper.models_generic (k := k) q).both href)
  obtain ⟨L, cl, hM, hno⟩ := hall.some
  have hMn : Theory.Models (Upper.Universe.model (Upper.rules q).eval L cl) (theory n) :=
    fun _ hs => hM cl _ (theory_mono hn hs)
  constructor
  · rintro ⟨d⟩
    exact hno cl (d.sound hMn Env.empty)
  · rintro ⟨d⟩
    exact d.sound (full_models n) Env.empty (pres.truth ar)

/-- Any generated BM4 array `a` with `rank (Five.cut k) ≤ rank a < BMSBounds.pto (k + 2)`
admits a single primitive recursive arithmetic presentation whose minimum principle
is provable from `TR0.theory n` iff `k + 2 ≤ n` and independent iff `n ≤ k + 1`. -/
theorem cut_threshold {k : Nat} {a : GeneratedArray}
    (lo : rank (Five.cut k) ≤ rank a)
    (hi : rank a < BMSBounds.pto (k + 2)) :
    ∃ r : Binary, Arithmetic r ∧ PrimrecRel (Z2BM4.interprets r) ∧
      BMSBounds.MatrixCut.Presents a r ∧
      (∀ n, Nonempty (HilbertDerivation (theory n) [] (sentence r)) ↔ k + 2 ≤ n) ∧
      ∀ n, Independent n (sentence r) ↔ n ≤ k + 1 := by
  have hi' : BMSBounds.matrixRank a < BMSBounds.pto (k + 2) := hi
  obtain ⟨r, ar, prim, pres, ⟨d⟩⟩ := (BMSBounds.MatrixCut.provable_iff (k + 2) a).mpr hi'
  have dTR : HilbertDerivation (theory (k + 2)) [] (sentence r) := caToTR d
  have hprov : ∀ n, Nonempty (HilbertDerivation (theory n) [] (sentence r)) ↔ k + 2 ≤ n := by
    intro n
    constructor
    · intro hp
      by_contra hnot
      exact (independent_of_above lo ar pres (by omega)).1 hp
    · intro hle
      exact ⟨Z2BMS.Logic.derive fun _ hm => dTR.sound (fun _ hs => hm _ (theory_mono hle hs)) Env.empty⟩
  refine ⟨r, ar, prim, pres, hprov, fun n => ?_⟩
  constructor
  · intro hind
    by_contra hnot
    exact hind.1 ((hprov n).mpr (by omega))
  · exact independent_of_above lo ar pres

/-- Exact `TR₀` provability and independence threshold for the five-column cut
`Five.cut k`. -/
theorem five_threshold (k : Nat) :
    ∃ r : Binary, Arithmetic r ∧ PrimrecRel (Z2BM4.interprets r) ∧
      BMSBounds.MatrixCut.Presents (Five.cut k) r ∧
      (∀ n, Nonempty (HilbertDerivation (theory n) [] (sentence r)) ↔ k + 2 ≤ n) ∧
      ∀ n, Independent n (sentence r) ↔ n ≤ k + 1 :=
  cut_threshold le_rfl (Five.between_ca k).2

end TR0
