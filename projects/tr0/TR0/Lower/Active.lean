import TR0.Lower.Front
import TR0.Lower.Batch
import TR0.Lower.Project

/-!
# Active-tail move step for boosted support layouts

Advances a `Move` on `front D J d (t.push u g)` back to a `TR0.Order.Cascade`
step on `t.push w x` over `route D L P a`, preserving `Layout` and the
`front` representation.

Note: `active_move` takes `jne : ∀ f g, g ≠ D.nil → D.join f g ≠ D.nil` in
addition to `ne : ∀ d f g, D.node d f g ≠ D.nil` because `E.laws.ver.hole`
requires `J.strip d (t.push u g) = D.join (J.strip d u) (D.node (succ (succ d))
(J.bar d) g) ≠ D.nil`, which is not implied by the remaining hypotheses alone.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Present Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {h : Nat}

private theorem times_single {t : TR0.Order.Tape M} (tr : TR0.Order.Tree t)
    (p x : Num M) : TR0.Order.Times t p x (t.push p x) := by
  refine ⟨tr.up p x, fun q b u hpq hpush huv => ?_⟩
  rcases tr.short (hpush ▸ huv) with heq | hup
  · exact (tr.inj heq).2
  · exact (tr.strict q b (tr.trans hup hpq)).elim

/-- A forest move on `front D J d (t.push u g)` with nonempty active entry `g`
induces a `TR0.Order.Cascade` step on `t.push w x` along `route D L P a`,
yielding a new `Layout` whose `front` equals the resulting forest `z`. -/
theorem active_move {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {d p w u x g z : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (col : Collar D J h) (bat : Batch D J t) (tr : TR0.Order.Tree t)
    (ne : ∀ d f g, D.node d f g ≠ D.nil)
    (jne : ∀ f g, g ≠ D.nil → D.join f g ≠ D.nil)
    (pA : Present A) (s : Stack L A (succ d) p)
    (pre : Layout D J L t a A d p w u)
    (sup : Support D J L a A d p x g)
    (ng : g ≠ D.nil)
    (mv : Move D L P A (succ d) p (front D J d (t.push u g)) z) :
    ∃ w' u', TR0.Order.Cascade t (route D L P a) (t.push w x) w' ∧
      Layout D J L t a A d p w' u' ∧ z = front D J d u' := by
  obtain ⟨b, v, f, i, e, r, wi, hx, _, hvf, hi, htip, hsl, hsw, hal, hr, hg⟩ :=
    sup.unpack E.model E.laws.maps pA s
  have vr : D.valid i r := hr ▸ E.laws.maps.valid hal.1 hvf
  have nr : r ≠ D.nil := by
    intro hnil
    apply ng
    rw [← hg, hnil, rst.zero]
  have vg : D.valid (succ (succ (succ d))) g :=
    Support.valid E.model E.laws.maps rst sup
  have hT : D.valid (succ (succ d)) (J.strip d u) :=
    Layout.valid E vec rst pre
  have hi2 : below i (succ (succ d)) := ltLift E.model hi
  have hi3 : below i (succ (succ (succ d))) := ltLift E.model hi2
  have nlast : D.node (succ (succ d)) (J.bar d) g ≠ D.nil :=
    ne (succ (succ d)) (J.bar d) g
  have front_eq : front D J d (t.push u g) =
      D.node (succ d) (J.bar d)
        (D.join (J.strip d u) (D.node (succ (succ d)) (J.bar d) g)) := by
    simp only [front, vec.strip_push]
  rcases mv with st | ⟨k, w0, e0, b0, hk, sw, sc, fit, yes, good, plug⟩
  · rw [front_eq, ← hg] at st
    obtain ⟨Y, stY, hz⟩ := col.skip i (succ d) (J.bar d) (J.bar d) (J.strip d u) r z
      hi2 hT vr nr st
    have stW : D.step (succ (succ d))
        (wrap D J i (succ (succ d)) (J.bar d) D.nil r) Y := by
      simpa only [wrap, bat.unit] using stY
    obtain ⟨y, sy, hy⟩ := col.step i (succ (succ d)) (J.bar d) D.nil r Y
      hi3 (E.laws.hor.empty _) vr nr stW
    have mv_i : Move D L P a i wi (D.move e f) y := Or.inl (hr.symm ▸ sy)
    obtain ⟨hroute, hsup'⟩ := support_update E s hi htip hsl hsw hal hvf mv_i
    rw [← hx] at hroute
    simp only [wrap, bat.unit] at hy
    rcases hy with rfl | hcop
    · refine ⟨t.push w (arg i wi y), t.push u (J.boost i (succ (succ (succ d))) y),
        ⟨w, x, rfl, Or.inr ⟨arg i wi y, hroute, times_single tr w (arg i wi y)⟩⟩,
        Packet.push E.model vec pre hsup', ?_⟩
      simpa only [front, vec.strip_push] using hz
    · obtain ⟨w', u', htimes, hlay', hstrip'⟩ := Packet.replicate bat pre hsup' hcop
      refine ⟨w', u', ⟨w, x, rfl, Or.inr ⟨arg i wi y, hroute, htimes⟩⟩, hlay', ?_⟩
      rw [hz, front, hstrip']
  · rw [front_eq] at plug
    have vlast : D.valid (succ (succ d)) (D.node (succ (succ d)) (J.bar d) g) :=
      E.laws.hor.node vg
    have njoin : D.join (J.strip d u) (D.node (succ (succ d)) (J.bar d) g) ≠ D.nil :=
      jne _ _ nlast
    obtain ⟨y1, h1, _, hz⟩ := E.laws.ver.hole (E.laws.hor.join hT vlast) njoin plug
    obtain ⟨y2, h2, _, hy1⟩ := E.laws.hor.hole hT vlast nlast (ltLift E.model hk) h1
    obtain ⟨y3, h3, _, hy2⟩ := E.laws.ver.hole vg ng h2
    rw [← hg] at h3
    obtain ⟨hki, y, hplug, hy3⟩ := col.hole i (succ (succ (succ d))) k e0 b0 r y3
      hi3 vr (ltLift E.model (ltLift E.model hk)) sc h3
    have mv_i : Move D L P a i wi (D.move e f) y :=
      hr.symm ▸ project_call E s hi htip hsl hki sw sc fit yes good hplug
    obtain ⟨hroute, hsup'⟩ := support_update E s hi htip hsl hsw hal hvf mv_i
    rw [← hx] at hroute
    refine ⟨t.push w (arg i wi y), t.push u y3,
      ⟨w, x, rfl, Or.inr ⟨arg i wi y, hroute, times_single tr w (arg i wi y)⟩⟩,
      Packet.push E.model vec pre (hy3 ▸ hsup'), ?_⟩
    rw [hz, hy1, hy2, front, vec.strip_push]

end TR0.LowerBound
