import TR0.Lower.EmptyX
import TR0.Lower.EmptyZ
import TR0.Lower.Busy

/-!
# Transfinite descent to `BaseCase` along a world tower

Combines `empty_x`, `empty_z`, and `busy` via internal Kleene-Brouwer
induction (`TR0.Order.history_wo` and `WO.induct`) over a `Tower` for
`TR0.Order.Cascade t (route D L P a)` to establish `BaseCase` at every live
run and active state (`descent`), and specializes to the root run
(`descent_root`).

Main results:
- `descent`: `∀ i, Run … i → ∀ w, At t s i w → BaseCase D J L P t a (part V i) w`.
- `descent_root`: `BaseCase D J L P t a (part V t.nil) s`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part Present Language)
open BMSBounds.Forest (Calls Ops System)

variable {M : BMSBounds.Forest.Uniform.Model} {h : Nat}

/-- Internal Kleene-Brouwer descent along a coded `Tower` for
`TR0.Order.Cascade t (route D L P a)`, yielding `BaseCase` at every live run
`i` and active state `w`. -/
theorem descent {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {Ω : RelativeChains.Domain M} {a V : Bits M} {s : Num M}
    [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h) (pa : Present a)
    (hc : TR0.Order.Coded (TR0.Order.Cascade t (route D L P a)))
    (hr : TR0.Order.Reached (TR0.Order.Cascade t (route D L P a)) s)
    (tw : Tower L Ω a t (TR0.Order.Cascade t (route D L P a)) s V) :
    ∀ i, TR0.Order.Run t (TR0.Order.Cascade t (route D L P a)) s i →
      ∀ w, TR0.Order.At t s i w → BaseCase D J L P t a (part V i) w := by
  apply (TR0.Order.history_wo E.model kit.tr hc hr).induct E.model (base_present E pa tw.real s)
  intro i hi ih w hw
  have wa : World L Ω (part V i) := tw.world hi hw
  rintro d p u st hl _ rfl
  by_cases hnil : w = t.nil
  · subst w
    rw [Packet.nil_right E.model kit.vec kit.tr hl]
    exact empty_x E kit wa (fun y hy => tw.fresh hi hw hy) st
  · obtain ⟨pre, x, rfl⟩ := kit.tr.pop w hnil
    obtain ⟨v, g, rfl, hpre, hsup⟩ := Packet.pop E.model kit.vec kit.tr hl
    by_cases hg : g = D.nil
    · subst g
      have hcas : TR0.Order.Cascade t (route D L P a) (t.push pre x) pre :=
        ⟨pre, x, rfl, Or.inl rfl⟩
      exact empty_z E kit pa wa (tw.smaller hi hw hcas ih) st hpre
    · refine busy E kit wa.present st hpre hsup hg ?_
      intro w' hcas
      exact base_of_smaller E kit.vec kit.rst wa (tw.smaller hi hw hcas ih)

/-- Specialization of `descent` to the root run `t.nil` and start state `s`. -/
theorem descent_root {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {Ω : RelativeChains.Domain M} {a V : Bits M} {s : Num M}
    [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h) (pa : Present a)
    (hc : TR0.Order.Coded (TR0.Order.Cascade t (route D L P a)))
    (hr : TR0.Order.Reached (TR0.Order.Cascade t (route D L P a)) s)
    (tw : Tower L Ω a t (TR0.Order.Cascade t (route D L P a)) s V) :
    BaseCase D J L P t a (part V t.nil) s :=
  descent E kit pa hc hr tw t.nil (TR0.Order.run_nil kit.tr) s TR0.Order.at_nil

end TR0.LowerBound
