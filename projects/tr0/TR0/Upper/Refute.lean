import TR0.Calibration
import TR0.Upper.Arithmetic

/-!
# Generic refutation of long arithmetic well-orders and conditional upper bound

Given a valuation `E : Eval Tag` whose `.seed` column encodes the rank-threshold
challenge for `r : Nat → Ordinal.{0}` covering all ordinals below
`rank (TR0.Five.cut k)` and an arithmetic formula `φ` whose interpretation contains
all strictly ascending pairs `(y, x)` with `0 < r y < r x`, this file proves
that generically over `Pool.basis Tag k` the minimum-principle sentence
`Item1IntrinsicSevenChallenger.sentence φ` fails in `Universe.model E L cl`.

`refute_generic` specializes `refute_challenge` to `Ordinal.typein R` for an
arithmetic well-order `R := Z2BM4.interprets φ` of order type at least
`rank (TR0.Five.cut k)`.

Combining this refutation with `Universe.closed_generic`, soundness, and a generic
model-construction hypothesis for `TR0.theory (k + 1)` strictly bounds every
presentation `p.type (TR0.full_models (k + 1)) < rank (TR0.Five.cut k)` and
derives `TR0.UpperBound k`.
-/

set_option autoImplicit false

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BMS.Matrix

namespace TR0.Upper

/-- If `r : Nat → Ordinal.{0}` covers every ordinal below `rank (TR0.Five.cut k)`,
`Z2BM4.interprets φ` contains every pair `(y, x)` with `0 < r y < r x`, and `E`'s
`.seed` column realizes `challenge r`, then generically over `Pool.basis Tag k` the
minimum-principle sentence for `φ` is false in `Universe.model E L cl`. -/
theorem refute_challenge {Tag : Type} {k : Nat} (E : Eval Tag)
    (φ : Item1IntrinsicSevenChallenger.FormulaR)
    (ar : Item1IntrinsicArithmeticLeaves.Arithmetic φ)
    (r : Nat → Ordinal.{0})
    (cover : ∀ α, α < rank (TR0.Five.cut k) → ∃ y, r y = α)
    (edge : ∀ y x, 0 < r y → r y < r x → Z2BM4.interprets φ y x)
    (hseed : ∀ s i, E s .seed i ↔ challenge r s i) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        ¬ (Item1IntrinsicSevenChallenger.sentence φ).TrueIn (Universe.model E L cl)) := by
  have hch := Pool.challenge_generic (Tag := Tag) (k := k) r cover
  have hcmp := Universe.comparison_generic (Tag := Tag) (k := k) E φ ar
  refine (SSO.Forcing.Generic.both hch hcmp).imp fun L ⟨⟨⟨a, haseed⟩, ⟨i0, hi0⟩, hdec⟩, hcmpL⟩ cl hsent => ?_
  have hmin := (Item1CounterexampleSource.satisfies_iff_minimal
    language.toMembership φ (Universe.model E L cl)).mp
    ((Item1CounterexampleSource.satisfies_iff_minimumSentence
      language.toMembership φ (Universe.model E L cl)).mpr hsent)
  have hmem : ∀ i : Nat,
      Item1CounterexampleSource.belongs language.toMembership (Universe.model E L cl)
        (Universe.num L i) (Universe.real E L a) ↔
      L (Pool.InChallenge r i) := by
    intro i
    change Z2BM4.DiagramColumns.member (M := Universe.model E L cl)
        (Universe.num L i) (Universe.real E L a) ↔
      L (Pool.InChallenge r i)
    rw [Universe.member_num_real]
    exact SSO.Limit.congr <| L.imp haseed fun p hp => by
      rw [hp]
      exact hseed p.F.s (Universe.val p i)
  have hinh : ∃ x,
      Item1CounterexampleSource.belongs language.toMembership (Universe.model E L cl)
        x (Universe.real E L a) :=
    ⟨Universe.num L i0, (hmem i0).mpr hi0⟩
  obtain ⟨x, hx, hleast⟩ := hmin (Universe.real E L a) hinh
  obtain ⟨i, rfl⟩ := Universe.num_surjective L x
  obtain ⟨j, hj, hRji⟩ := hdec i ((hmem i).mp hx)
  have hcmpji : L (fun p => Z2BM4.interprets φ (p.reg j).num (p.reg i).num) :=
    L.imp (L.both hj hRji) fun p ⟨hpj, hplt⟩ => by
      have hne : p.F.s.A.val.raw ≠ [] := fun hnil => by
        have hinside := p.F.s.inside
        simp [hnil] at hinside
      have hpos : 0 < rank p.F.s.A :=
        lt_of_le_of_lt zero_le (rank_lt.mpr (child_strictDescent hne 0))
      exact edge (p.reg j).num (p.reg i).num (lt_of_lt_of_le hpos hpj) hplt
  exact hleast (Universe.num L j) ((hcmpL cl j i).mpr hcmpji) ((hmem j).mpr hj)

/-- If `φ` defines an arithmetic well-order `R := Z2BM4.interprets φ` on `Nat` with
`rank (TR0.Five.cut k) ≤ Ordinal.type R` and `E`'s `.seed` column realizes
`challenge (Ordinal.typein R)`, then generically over `Pool.basis Tag k` the
minimum-principle sentence for `φ` is false in `Universe.model E L cl`. -/
theorem refute_generic {Tag : Type} {k : Nat} (E : Eval Tag)
    (φ : Item1IntrinsicSevenChallenger.FormulaR)
    (ar : Item1IntrinsicArithmeticLeaves.Arithmetic φ)
    [IsWellOrder Nat (Z2BM4.interprets φ)]
    (hR : rank (TR0.Five.cut k) ≤ Ordinal.type (Z2BM4.interprets φ))
    (hseed : ∀ s i, E s .seed i ↔ challenge (Ordinal.typein (Z2BM4.interprets φ)) s i) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        ¬ (Item1IntrinsicSevenChallenger.sentence φ).TrueIn (Universe.model E L cl)) :=
  refute_challenge E φ ar (Ordinal.typein (Z2BM4.interprets φ))
    (fun _ hα => Ordinal.typein_surj (Z2BM4.interprets φ) (lt_of_lt_of_le hα hR))
    (fun _ _ _ hlt => (Ordinal.typein_lt_typein (Z2BM4.interprets φ)).mp hlt)
    hseed

/-- Conditional strict upper bound on every `TR0.theory (k + 1)` presentation:
given a family of valuations `read` matching `challenge` on `.seed` and generic
models of `TR0.theory (k + 1)`, each presentation has order type strictly below
`rank (TR0.Five.cut k)`. -/
theorem presentation_lt_of_models {Tag : Type} (k : Nat)
    (read : (Nat → Ordinal.{0}) → Eval Tag)
    (hseed : ∀ r s i, read r s .seed i ↔ challenge r s i)
    (hmod : ∀ r, (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        Theory.Models (Universe.model (read r) L cl) (TR0.theory (k + 1))))
    (p : Z2BMS.Logic.Presentation (TR0.theory (k + 1))) :
    p.type (TR0.full_models (k + 1)) < rank (TR0.Five.cut k) := by
  by_contra hnot
  have hle : rank (TR0.Five.cut k) ≤ p.type (TR0.full_models (k + 1)) :=
    not_lt.mp hnot
  letI : IsWellOrder Nat (Z2BM4.interprets p.formula) :=
    p.isWellOrder (TR0.full_models (k + 1))
  let r : Nat → Ordinal.{0} := Ordinal.typein (Z2BM4.interprets p.formula)
  have hR : rank (TR0.Five.cut k) ≤ Ordinal.type (Z2BM4.interprets p.formula) := hle
  have href := refute_generic (Tag := Tag) (k := k) (read r) p.formula p.arithmetic hR (hseed r)
  have hall := (Universe.closed_generic (Tag := Tag) (k := k)).both ((hmod r).both href)
  obtain ⟨L, cl, hM, hno⟩ := hall.some
  exact hno cl (p.derivation.sound (hM cl) Env.empty)

/-- Conditional derivation of `TR0.UpperBound k` from a valuation family `read`
realizing `challenge` on `.seed` and generically yielding models of
`TR0.theory (k + 1)`. -/
theorem upper_of_models {Tag : Type} (k : Nat)
    (read : (Nat → Ordinal.{0}) → Eval Tag)
    (hseed : ∀ r s i, read r s .seed i ↔ challenge r s i)
    (hmod : ∀ r, (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        Theory.Models (Universe.model (read r) L cl) (TR0.theory (k + 1)))) :
    TR0.UpperBound k :=
  fun p => le_of_lt (presentation_lt_of_models k read hseed hmod p)

end TR0.Upper
