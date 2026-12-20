import TR0.Lower.Trial
import TR0.Lower.Return
import TR0.Lower.Kit

/-!
# Trial induction and empty-extension append for `CaseZ`

Proves the boosted `z`-case copy-count trial family `trial_z` by internal
induction (`trial_induct`), raising boundaries through owned intermediate
worlds (`raise_context`), applying `tail_appends` to the recursive `inner`
branch behind the original layout front, and transferring back to the ambient
world (`transfer_W`). Deduces `empty_z`, asserting that appending a layout front
extended by an empty barred entry preserves permissions.

Main results:
- `trial_z`: `∀ m, Trial D N L P A (CaseZ D J L t a A w) m` under a `World`
  satisfying `Smaller D J L P t Ω a A w`.
- `empty_z`: `Appends D P A d p (front D J d (t.push u D.nil))` under the same
  hypotheses.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits owns Present Language)
open BMSBounds.Forest
  (Calls Ops Stack System Fits Boundary W label ltLift ltNext)

variable {M : BMSBounds.Forest.Uniform.Model} {h : Nat}

/-- Copy-count permission statement for the boosted `z`-case: nesting any
(possibly nonstandard) number `m` of copies of `(D.join B (front D J d u), d,
succ (succ d), N.tall d f)` under a fitting header `f` yields `W` at the tip
label. -/
theorem trial_z {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {Ω : RelativeChains.Domain M} {a A : Bits M} {w : Num M}
    [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h)
    (pa : Present a) (wa : World L Ω A)
    (sm : Smaller D J L P t Ω a A w) :
    ∀ m, Trial D N L P A (CaseZ D J L t a A w) m := by
  apply trial_induct E pa wa.present w (Or.inr rfl)
  · rintro d p v f B U l s slice fit vB ok ⟨rfl, u, F, hl, rfl, rfl⟩ e r z rfl hr hz
    let c : Boundary L A d p (label A (succ d) p d) v := ⟨s, rfl, slice⟩
    rw [← hz, ← hr, kit.recurs.zero]
    exact smaller_fill E wa sm c fit vB ok hl
  · rintro m ih d p v f B U l s slice fit vB ok ⟨rfl, u, F, hl, rfl, rfl⟩ e r z rfl hr hz
    let y := label A (succ d) p d
    let c : Boundary L A d p y v := ⟨s, rfl, slice⟩
    have ay : owns A y := c.inside E.model
    obtain ⟨b, wb, ab, by', base⟩ := sm y ay
    obtain ⟨q, rq, cb, cr, along, tallFit, ok_b, movedOK⟩ :=
      raise_context E wa wb ab by' c fit ok kit.tip
    obtain ⟨u', hl', hstrip⟩ := Layout.weaken E kit.vec kit.rst hl along
    have vf : D.valid (succ d) (front D J d u) :=
      Layout.front_valid E kit.vec kit.rst hl
    have vU : D.valid (succ d) (D.join B (front D J d u)) :=
      E.laws.hor.join vB vf
    have hU_move : D.move (N.ins d) (D.join B (front D J d u)) =
        D.join (D.move (N.ins d) B) (front D J (succ d) u') := by
      rw [E.laws.maps.join along.1 vB vf, front_move kit.rst along.1 hstrip]
    have vB' : D.valid (succ (succ d)) (D.move (N.ins d) B) :=
      E.laws.maps.valid along.1 vB
    have hwA : W D L P A b (succ d) q
        (inner D N (D.join B (front D J d u)) d (succ (succ d)) f m) :=
      ih.use cr tallFit vB' movedOK ⟨rfl, u', front D J (succ d) u', hl', rfl, hU_move.symm⟩
    have hab : Absolute D L P b (succ d) q
        (inner D N (D.join B (front D J d u)) d (succ (succ d)) f m) :=
      (absolute_iff E.model E.ar wa.rich ab).mpr hwA
    have hl_b : Layout D J L t a b d q w u :=
      Layout.rebase E hl fun i hi => (c.same E.model hi).trans (cb.same E.model hi).symm
    have app : Appends D P b d q
        (tailBox D J d u (inner D N (D.join B (front D J d u)) d (succ (succ d)) f m)) :=
      tail_appends E kit.vec kit.rst kit.col kit.bat kit.tip.ne kit.recurs.jne
        pa wb.present base cb.big hl_b hab
    have ok_join : P b d q
        (D.join B (tailBox D J d u (inner D N (D.join B (front D J d u)) d (succ (succ d)) f m))) :=
      app.use vB ok_b
    have htarget :
        N.run (D.join B (front D J d u)) d (succ (succ d)) (N.tall d f) (succ m) =
        D.join B (tailBox D J d u (inner D N (D.join B (front D J d u)) d (succ (succ d)) f m)) := by
      rw [kit.recurs.z _ d f m vU fit.scoped, kit.bat.assoc]
      dsimp only [front, tailBox, wrap]
      rw [kit.recurs.node_join]
    have fit_b : Fits D L y d v f b :=
      World.fits E.model wa wb (c.small E.model) by' fit
    rw [← hz, ← hr, htarget]
    exact (transfer_W E.model E.ar wa.rich wb.rich ay by').mpr
      (cb.fill E wb.present fit_b ok_join)

private theorem move_empty_bar {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    (E : System D L P) (kit : Kit D J N t h)
    {d m e : Num M} (he : D.emb (succ d) (succ m) e) :
    D.move e (D.node (succ (succ d)) (J.bar d) D.nil) =
      D.node (succ (succ m)) (J.bar m) D.nil := by
  obtain ⟨v, hlen, hat, hstrip⟩ := kit.vec.transport d m e (t.push t.nil D.nil) he
  have hv_ne : v ≠ t.nil := by
    intro hv
    rw [hv, kit.vec.empty, kit.vec.length, kit.vec.empty] at hlen
    exact E.model _ .nonzero _ hlen.symm
  obtain ⟨v0, g, rfl⟩ := kit.tr.pop v hv_ne
  have hv0_len : len t v0 = zero M := by
    rw [kit.vec.length, kit.vec.length, kit.vec.empty] at hlen
    exact E.model _ .injective _ _ hlen
  have hv0_nil : v0 = t.nil := by
    by_contra hne
    obtain ⟨p0, a0, rfl⟩ := kit.tr.pop v0 hne
    rw [kit.vec.length] at hv0_len
    exact E.model _ .nonzero _ hv0_len
  subst hv0_nil
  have hg : g = D.nil := by
    have h0 : below (len t t.nil) (len t (t.push t.nil D.nil)) := by
      rw [kit.vec.length, kit.vec.empty]
      exact ltNext E.model (zero M)
    have heq := hat (len t t.nil) h0
    rw [kit.vec.last t.nil g, kit.vec.last t.nil D.nil, E.laws.maps.nil he] at heq
    exact heq
  subst hg
  simp only [kit.vec.strip_push, kit.vec.strip_nil, kit.bat.unit] at hstrip
  exact hstrip.symm

/-- Appending a layout front extended by an empty barred entry preserves
permissions `P A d p` under the `trial_z` hypotheses. -/
theorem empty_z {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {Ω : RelativeChains.Domain M} {a A : Bits M} {w d p u : Num M}
    [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h)
    (pa : Present a) (wa : World L Ω A)
    (sm : Smaller D J L P t Ω a A w)
    (s : Stack L A (succ d) p) (hl : Layout D J L t a A d p w u) :
    Appends D P A d p (front D J d (t.push u D.nil)) := by
  rintro B vB ok _ rfl
  have vu : D.valid (succ (succ d)) (J.strip d u) :=
    Layout.valid E kit.vec kit.rst hl
  have vbar : D.valid (succ (succ d)) (D.node (succ (succ d)) (J.bar d) D.nil) :=
    E.laws.hor.node (E.laws.hor.empty (succ (succ (succ d))))
  have vfront : D.valid (succ d) (front D J d (t.push u D.nil)) := by
    dsimp only [front]
    rw [kit.vec.strip_push]
    exact E.laws.hor.node (E.laws.hor.join vu vbar)
  apply permit_of_moves E wa.present s (E.laws.hor.join vB vfront)
  rintro m q e y v f z c along fit mv
  obtain ⟨u', hl', hstrip⟩ := Layout.weaken E kit.vec kit.rst hl along
  have hbar_move := move_empty_bar E kit along.1
  have hstrip_push : D.move e (J.strip d (t.push u D.nil)) = J.strip m (t.push u' D.nil) := by
    rw [kit.vec.strip_push, kit.vec.strip_push,
      E.laws.maps.join (E.laws.maps.extend along.1) vu vbar, ← hstrip, hbar_move]
  have hfront_move : D.move e (front D J d (t.push u D.nil)) = front D J m (t.push u' D.nil) := by
    rw [front_move kit.rst along.1 hstrip_push.symm]
  rw [E.laws.maps.join along.1 vB vfront, hfront_move] at mv
  have hraw : D.join (D.move e B) (front D J m (t.push u' D.nil)) =
      D.join (D.join (D.move e B) (front D J m u'))
        (D.node (succ (succ m)) (J.bar m) D.nil) := by
    rw [kit.bat.assoc]
    dsimp only [front]
    rw [kit.vec.strip_push, kit.recurs.node_join]
  rw [hraw] at mv
  have vB' : D.valid (succ m) (D.move e B) := E.laws.maps.valid along.1 vB
  have vU' : D.valid (succ m) (D.join (D.move e B) (front D J m u')) :=
    E.laws.hor.join vB' (Layout.front_valid E kit.vec kit.rst hl')
  have htip := kit.tip.bar m f (D.join (D.move e B) (front D J m u'))
    (succ (succ m)) vU' (ltLift E.model (ltNext E.model m))
  rcases mv with st | ⟨i, _, g, b, hi, _, _, _, _, _, hole⟩
  · obtain ⟨k, rfl⟩ := htip.1 z st
    have ok' : P A m q (D.move e B) :=
      permit_weaken E wa.present wa.good along ok
    exact (trial_z E kit pa wa sm k).use c fit vB' ok'
      ⟨rfl, u', front D J m u', hl', rfl, rfl⟩
  · exact absurd hole (htip.2 i g b z hi)

end TR0.LowerBound
