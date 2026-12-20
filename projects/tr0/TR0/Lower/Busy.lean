import TR0.Lower.Active
import TR0.Lower.Tail
import TR0.Lower.Kit

/-!
# Base-case step for an active boosted support entry

Proves `busy`: whenever `pre` lays out prefix `w` as `u` and `sup` supports a
nonempty active entry `g` for `x`, the front `front D J d (t.push u g)`
satisfies `Appends` assuming `BaseCase` holds on every `TR0.Order.Cascade`
successor of `t.push w x` along `route D L P a`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Present Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {h : Nat}

/-- Appending-preservation for the front of a layout whose active tail entry
`g` is nonempty, given `BaseCase` on all `TR0.Order.Cascade` successors of
`t.push w x` along `route D L P a`. -/
theorem busy {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {d p w u x g : Num M}
    (E : System D L P) [Forest.Readable D] (kit : Kit D J N t h)
    (pA : Present A) (s : Stack L A (succ d) p)
    (pre : Layout D J L t a A d p w u)
    (sup : Support D J L a A d p x g)
    (ng : g ≠ D.nil)
    (ih : ∀ w', TR0.Order.Cascade t (route D L P a) (t.push w x) w' →
      BaseCase D J L P t a A w') :
    Appends D P A d p (front D J d (t.push u g)) := by
  have lay : Layout D J L t a A d p (t.push w x) (t.push u g) :=
    Packet.push E.model kit.vec pre sup
  have vz : D.valid (succ d) (front D J d (t.push u g)) :=
    Layout.front_valid E kit.vec kit.rst lay
  have ne : front D J d (t.push u g) ≠ D.nil :=
    kit.tip.ne (succ d) _ _
  refine appends_of_moves E pA s vz ne ?_
  intro m q e sq al Y mv
  obtain ⟨v', hlen, hat, hstrip⟩ := kit.vec.transport d m e (t.push u g) al.1
  have hlv' : Layout D J L t a A m q (t.push w x) v' :=
    ⟨lay.1.trans hlen.symm, fun i hi => by
      rw [hat i (lay.1 ▸ hi)]
      exact Support.weaken E.model E.laws.maps kit.rst (lay.2 i hi) al⟩
  obtain ⟨v, G, hv', hpre', hsup'⟩ := Packet.pop E.model kit.vec kit.tr hlv'
  have hG : G = D.move e g := by
    have hi : below (len t u) (len t (t.push u g)) := by
      rw [kit.vec.length, FiniteLabels.below_succ E.model]
      exact Or.inr rfl
    have heq := hat (len t u) hi
    have hvu : len t v = len t u := hpre'.1.symm.trans pre.1
    rw [hv', ← hvu, kit.vec.last v G, hvu, kit.vec.last u g] at heq
    exact heq
  have vg : D.valid (succ (succ (succ d))) g :=
    Support.valid E.model E.laws.maps kit.rst sup
  have ng' : D.move e g ≠ D.nil :=
    E.laws.maps.nonempty (E.laws.maps.extend (E.laws.maps.extend al.1)) vg ng
  rw [front_move kit.rst al.1 hstrip, hv', hG] at mv
  obtain ⟨w', u', hcas, hlay', hY⟩ :=
    active_move E kit.vec kit.rst kit.col kit.bat kit.tr kit.tip.ne kit.recurs.jne
      pA sq hpre' (hG ▸ hsup') ng' mv
  exact ih w' hcas m q u' sq hlay' Y hY.symm

end TR0.LowerBound
