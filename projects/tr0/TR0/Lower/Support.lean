import TR0.Lower.Restrict
import TR0.Lower.Packet
import Forest.Boundary

/-!
# Boosted support records over host stacks

Defines `Support D J L a A d p x g`, witnessing that an actual forest `g` at
depth `d + 3` is obtained from a source call argument `x = arg b v f` over a
stack `Stack L a b v` by embedding `b` into a position `i < d + 1` carrying `a`
on the host stack `(A, d + 1, p)` and boosting to `d + 3`.

Proves validity (`Support.valid`), initialization on a `Boundary`
(`Support.initial`), label-wise rebasing (`Support.rebase`), weakening along
`Along` (`Support.weaken`), and unpacking against a full host stack prefix
(`Support.unpack`).
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below succ)
open BMSBounds.ColumnDescent (Bits bits Present Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {n h : Nat}

/-- Source argument `x` supports the actual forest `g` over the host stack
`label A (succ d) p` when `g` is obtained by embedding `x`'s source frame into
an entry `i < succ d` labelled `a` and boosting to depth `succ (succ (succ d))`. -/
def Support {X : Real M} (D : Ops M) (J : Gear M) (L : Language (bits X) h)
    (a A : Bits M) (d p x g : Num M) : Prop :=
  ∃ b v f i e r, x = arg b v f ∧ Stack L a b v ∧ D.valid b f ∧
    below i (succ d) ∧ label A (succ d) p i = a ∧ D.emb b i e ∧
    (∀ j, below j b → ∀ l, D.idx e j = l → label a b v j = label A (succ d) p l) ∧
    D.move e f = r ∧ J.boost i (succ (succ (succ d))) r = g

/-- A supported forest is valid at depth `d + 3`. -/
theorem Support.valid {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {a A : Bits M} {d p x g : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (maps : Maps D h)
    (rst : Restrict D J) (hs : Support D J L a A d p x g) :
    D.valid (succ (succ (succ d))) g := by
  obtain ⟨b, v, f, i, e, r, _, _, hvf, hi, _, he, _, rfl, rfl⟩ := hs
  exact rst.valid i (succ (succ (succ d))) (D.move e f)
    (ltLift hm (ltLift hm hi)) (maps.valid he hvf)

/-- A valid forest over the small side of a `Boundary` is initially supported
at position `d` via the identity embedding. -/
theorem Support.initial {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {a A : Bits M} {d p v f : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (maps : Maps D h)
    (c : Boundary L A d p a v) (hf : D.valid d f) :
    Support D J L a A d p (arg d v f) (J.boost d (succ (succ (succ d))) f) := by
  obtain ⟨e, he, hidx, hmv⟩ := maps.ident d
  refine ⟨d, v, f, d, e, f, rfl, c.small hm, hf, ltNext hm d, c.tip, he, ?_, hmv f, rfl⟩
  intro j hj l hl
  rw [← hl, hidx j]
  exact (c.same hm (ltLift hm hj)).symm

/-- Support transfers across host stacks agreeing on all labels below `d + 1`. -/
theorem Support.rebase {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {a A B : Bits M} {d p q x g : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (maps : Maps D h)
    (hs : Support D J L a A d p x g)
    (heq : ∀ i, below i (succ d) → label A (succ d) p i = label B (succ d) q i) :
    Support D J L a B d q x g := by
  obtain ⟨b, v, f, i, e, r, hx, hst, hvf, hi, htip, he, hagree, hmv, hbst⟩ := hs
  refine ⟨b, v, f, i, e, r, hx, hst, hvf, hi, (heq i hi).symm.trans htip, he, ?_, hmv, hbst⟩
  intro j hj l hl
  have hld : below l (succ d) :=
    BMSBounds.FragmentPairing.below_trans hm (hl ▸ maps.before he j hj) hi
  exact (hagree j hj l hl).trans (heq l hld)

/-- Support weakens along an embedding `Along D A (succ d) p (succ m) q t`. -/
theorem Support.weaken {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {a A : Bits M} {d p m q t x g : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (maps : Maps D h)
    (rst : Restrict D J) (hs : Support D J L a A d p x g)
    (ha : Along D A (succ d) p (succ m) q t) :
    Support D J L a A m q x (D.move t g) := by
  obtain ⟨b, v, f, i, e, r, hx, hst, hvf, hi, htip, he, hagree, rfl, rfl⟩ := hs
  obtain ⟨e0, he0, he0idx, he0mv⟩ := rst.project
    (succ (succ (succ d))) (succ (succ (succ m))) t i
    (maps.extend (maps.extend ha.1)) (ltLift hm (ltLift hm hi))
  obtain ⟨e', he', he'idx, he'mv⟩ := maps.comp he he0
  refine ⟨b, v, f, D.idx t i, e', D.move e' f, hx, hst, hvf,
    maps.before ha.1 i hi, (ha.2 i hi _ rfl).symm.trans htip, he', ?_, rfl, ?_⟩
  · intro j hj l hl
    have hji : below (D.idx e j) i := maps.before he j hj
    have hjd : below (D.idx e j) (succ d) := BMSBounds.FragmentPairing.below_trans hm hji hi
    have htl : D.idx t (D.idx e j) = l :=
      (he0idx _ hji).symm.trans ((he'idx j).symm.trans hl)
    exact (hagree j hj _ rfl).trans (ha.2 _ hjd l htl)
  · rw [he'mv f, he0mv (D.move e f)]

/-- Over a present host stack, a support record unpacks to a full host prefix
slice and an `Along` witness from the source frame to that slice. -/
theorem Support.unpack {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {a A : Bits M} {d p x g : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (maps : Maps D h)
    (hs : Support D J L a A d p x g) (pA : Present A)
    (hp : Stack L A (succ d) p) :
    ∃ b v f i e r w, x = arg b v f ∧ Stack L a b v ∧ D.valid b f ∧
      below i (succ d) ∧ label A (succ d) p i = a ∧
      Slice A (succ d) p i w ∧ Stack L a i w ∧
      Along D a b v i w e ∧ D.move e f = r ∧
      J.boost i (succ (succ (succ d))) r = g := by
  obtain ⟨b, v, f, i, e, r, hx, hst, hvf, hi, htip, he, hagree, hmv, hbst⟩ := hs
  have hi' : below i (succ (succ d)) := ltLift hm hi
  obtain ⟨w, hsl⟩ := hp.hasSlice hm pA hi'
  have hsw : Stack L a i w := htip ▸ hp.slice hm hi' hsl
  have hal : Along D a b v i w e := by
    refine ⟨he, fun j hj l hl => ?_⟩
    have hli : below l i := hl ▸ maps.before he j hj
    have h2 : label a i w l = label A (succ d) p l :=
      htip ▸ hsl.agree hm (ltLift hm hli)
    exact (hagree j hj l hl).trans h2.symm
  exact ⟨b, v, f, i, e, r, w, hx, hst, hvf, hi, htip, hsl, hsw, hal, hmv, hbst⟩

end TR0.LowerBound
