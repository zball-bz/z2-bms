import TR0.Lower.Trial
import TR0.Lower.Permit
import TR0.Lower.Kit

/-!
# Trial induction and empty-vector append for `CaseX`

Proves the unshifted `x`-case copy-count trial family `trial_x` by internal
induction (`trial_induct`), raising boundaries through fresh intermediate
worlds (`raise_context`), stitching the recursive `inner` branch as an
`Absolute` suffix (`stitch`), and transferring back to the ambient world
(`transfer_W`). Deduces `empty_x`, asserting that appending the empty barred
strip front `front D J d t.nil` preserves permissions.

Main results:
- `trial_x`: `∀ m, Trial D N L P A CaseX m` under a `World` owning fresh
  intermediate worlds for all owned codes.
- `empty_x`: `Appends D P A d p (front D J d t.nil)` under the same hypotheses.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits owns Language)
open BMSBounds.Forest
  (Calls Ops Stack System Fits Boundary W label ltNext)

variable {M : BMSBounds.Forest.Uniform.Model} {h : Nat}

/-- Copy-count permission statement for the unshifted `x`-case: nesting any
(possibly nonstandard) number `m` of copies of `(B, d, succ d, N.tall d f)`
under a fitting header `f` yields `W` at the tip label. -/
theorem trial_x {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {Ω : RelativeChains.Domain M} {A : Bits M}
    [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h) (wa : World L Ω A)
    (fresh : ∀ y, owns A y → ∃ b, World L Ω b ∧ owns A b ∧ owns b y) :
    ∀ m, Trial D N L P A CaseX m := by
  apply trial_induct (J := J) (t := t) (a := A) E wa.present wa.present (zero M) (Or.inl rfl)
  · rintro d p v f B U l s slice fit _ ok ⟨hU, rfl⟩ e r z rfl hr hz
    subst U
    let c : Boundary L A d p (label A (succ d) p d) v := ⟨s, rfl, slice⟩
    rw [← hz, ← hr, kit.recurs.zero]
    exact c.fill E wa.present fit ok
  · rintro m ih d p v f B U l s slice fit vb ok ⟨hU, rfl⟩ e r z rfl hr hz
    subst U
    let y := label A (succ d) p d
    let c : Boundary L A d p y v := ⟨s, rfl, slice⟩
    have ay : owns A y := c.inside E.model
    obtain ⟨b, wb, ab, by'⟩ := fresh y ay
    obtain ⟨q, r', cb, cr, along, tallFit, ok_b, movedOk⟩ :=
      raise_context E wa wb ab by' c fit ok kit.tip
    have hwA : W D L P A b (succ d) q (inner D N B d (succ d) f m) :=
      ih.use cr tallFit (E.laws.maps.valid along.1 vb) movedOk ⟨rfl, rfl⟩
    have hab : Absolute D L P b (succ d) q (inner D N B d (succ d) f m) :=
      (absolute_iff E.model E.ar wa.rich ab).mpr hwA
    have ok_join : P b d q (D.join B (inner D N B d (succ d) f m)) :=
      stitch E wb.present cb.big vb ok_b hab
    have fit_b : Fits D L y d v f b :=
      World.fits E.model wa wb (c.small E.model) by' fit
    rw [← hz, ← hr, kit.recurs.x B d f m vb fit.scoped]
    exact (transfer_W E.model E.ar wb.rich wa.rich by' ay).mp
      (cb.fill E wb.present fit_b ok_join)

/-- Appending the empty barred strip front `front D J d t.nil` preserves
permissions `P A d p` under the `trial_x` hypotheses. -/
theorem empty_x {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {Ω : RelativeChains.Domain M} {A : Bits M} {d p : Num M}
    [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h) (wa : World L Ω A)
    (fresh : ∀ y, owns A y → ∃ b, World L Ω b ∧ owns A b ∧ owns b y)
    (s : Stack L A (succ d) p) :
    Appends D P A d p (front D J d t.nil) := by
  rintro B vb ok _ rfl
  have vfront : D.valid (succ d) (front D J d t.nil) := by
    dsimp only [front]
    rw [kit.vec.strip_nil d]
    exact E.laws.hor.node (E.laws.hor.empty (succ (succ d)))
  have vjoin : D.valid (succ d) (D.join B (front D J d t.nil)) :=
    E.laws.hor.join vb vfront
  apply permit_of_moves E wa.present s vjoin
  rintro m q e y v f z c along fit mv
  rw [E.laws.maps.join along.1 vb vfront] at mv
  dsimp only [front] at mv
  rw [kit.vec.strip_nil d, kit.rst.bar d m e along.1 D.nil, E.laws.maps.nil along.1] at mv
  have vB' : D.valid (succ m) (D.move e B) := E.laws.maps.valid along.1 vb
  have htip := kit.tip.bar m f (D.move e B) (succ m) vB' (ltNext E.model m)
  rcases mv with st | ⟨i, _, g, b, hi, _, _, _, _, _, hole⟩
  · obtain ⟨k, rfl⟩ := htip.1 z st
    have ok' : P A m q (D.move e B) :=
      permit_weaken E wa.present wa.good along ok
    exact (trial_x E kit wa fresh k).use c fit vB' ok' ⟨rfl, rfl⟩
  · exact absurd hole (htip.2 i g b z hi)

end TR0.LowerBound
