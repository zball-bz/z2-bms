import TR0.Order.Tree
import TR0.Order.Internal

/-!
# Cascade relation and transfinite induction on finite-word stacks

Defines internal reachability `Reached`, constant-letter stack extensions `Times`,
and the one-step stack cascade relation `Cascade`. Proves that `Cascade t E` is
coded whenever `E` is coded and `t` is readable (`cascade_coded`), that any
present predicate propagates along `Times` extensions (`times_induct`), and
that reachability transfers from `E` to `Cascade t E` (`reached_cascade`).
-/

namespace TR0.Order

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num zero below)
open BMSBounds.ColumnDescent (Bits bits Present Context)
open BMSBounds.RelativeChains (Graph)

variable {M : Structure.{0, 0, 0, 0} sig}

/-- Internal accessibility (reachability) for a binary relation `E` at `s`,
quantifying over all present `E`-progressive predicates. -/
def Reached (E : Graph M) (s : Num M) : Prop :=
  ∀ P : Bits M, Present P → (∀ x, (∀ y, E x y → P y) → P x) → P s

/-- `z` extends `p` in the tape `t` using only the letter `x`. -/
def Times (t : Tape M) (p x z : Num M) : Prop :=
  t.pref p z ∧ ∀ q b u, t.pref p q → t.push q b = u → t.pref u z → b = x

/-- One-step cascade relation induced by a graph `E` on tape stacks:
from `w = t.push p x`, one may step down to `p` or to any `x`-to-`y`
constant-letter extension `z` of `p` with `E x y`. -/
def Cascade (t : Tape M) (E : Graph M) (w z : Num M) : Prop :=
  ∃ p x, t.push p x = w ∧ (z = p ∨ ∃ y, E x y ∧ Times t p y z)

private theorem times_ar {t : Tape M} [Readable t] {C : Context M}
    {fp fx fz : C.D → Num M} (hp : C.Tm fp) (hx : C.Tm fx) (hz : C.Tm fz) :
    C.Ar (fun v => Times t (fp v) (fx v) (fz v)) := by
  unfold Times
  apply Context.Ar.and (Readable.pref hp hz)
  apply Context.Ar.all
  apply Context.Ar.all
  apply Context.Ar.all
  apply Context.Ar.imp (Readable.pref hp.wk.wk.wk (Context.Tm.last C).wk.wk)
  apply Context.Ar.imp
    (Readable.push (Context.Tm.last C).wk.wk (Context.Tm.last C.more).wk (Context.Tm.last C.more.more))
  apply Context.Ar.imp (Readable.pref (Context.Tm.last C.more.more) hz.wk.wk.wk)
  exact Context.Ar.eq (Context.Tm.last C.more).wk hx.wk.wk.wk

/-- The cascade of a coded graph along a readable tape is coded. -/
theorem cascade_coded {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    (t : Tape M) [Readable t] {E : Graph M} (c : Coded E) : Coded (Cascade t E) := by
  obtain ⟨U, ⟨u, rfl⟩, hU⟩ := c
  obtain ⟨C, ⟨d⟩, hu, _⟩ := Context.parameters u u (zero M) (zero M) (zero M) (zero M)
  refine coded_of_ar hm d (Cascade t E) ?_
  unfold Cascade
  -- Inside C.more.more.more: v.1.2 is w, v.2 is z.
  apply Context.Ar.ex
  apply Context.Ar.ex
  -- Inside C.more.more.more.more.more:
  -- v.1.1.1.2 = w, v.1.1.2 = z, v.1.2 = p, v.2 = x.
  let C1 := C.more
  let C2 := C1.more
  let C3 := C2.more
  let C4 := C3.more
  have tw : C4.more.Tm (fun v => v.1.1.1.2) := (Context.Tm.last C1).wk.wk.wk
  have tz : C4.more.Tm (fun v => v.1.1.2) := (Context.Tm.last C2).wk.wk
  have tp : C4.more.Tm (fun v => v.1.2) := (Context.Tm.last C3).wk
  have tx : C4.more.Tm (fun v => v.2) := Context.Tm.last C4
  have hu' : C4.more.more.V (fun _ => bits u) := hu.wk.wk.wk.wk.wk.wk
  apply Context.Ar.and (Readable.push tp tx tw)
  apply Context.Ar.or (Context.Ar.eq tz tp)
  apply Context.Ar.ex
  have ty : C4.more.more.Tm (fun v => v.2) := Context.Tm.last C4.more
  have hE : C4.more.more.Ar (fun v => E v.1.2 v.2) :=
    (hu'.read (tx.wk.pair ty)).congr fun v => hU v.1.2 v.2
  exact Context.Ar.and hE (times_ar tp.wk ty tz.wk)

/-- Present predicates propagate along constant-letter tape extensions whenever
they are closed under appending that letter. -/
theorem times_induct {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} [Readable t] (tr : Tree t) {P : Bits M} (hp : Present P)
    {p x z : Num M} (yes : P p) (step : ∀ q, P q → P (t.push q x))
    (h : Times t p x z) : P z := by
  by_contra hnz
  obtain ⟨R, hR⟩ := hp
  obtain ⟨C, ⟨d⟩, hRV, _, hpT, _, hzT, _⟩ :=
    Context.parameters R R p x z (zero M)
  let G : Bits M := fun g => ∃ q, t.pref p q ∧ t.pref q z ∧ P q ∧ t.gap q z = g
  have hGar : C.more.Ar (fun v => G v.2) := by
    apply Context.Ar.ex
    have tq : C.more.more.Tm (fun v => v.2) := Context.Tm.last C.more
    have tg : C.more.more.Tm (fun v => v.1.2) := (Context.Tm.last C).wk
    have hPq : C.more.more.Ar (fun v => P v.2) :=
      (hRV.wk.wk.read tq).congr fun v => by rw [hR]
    apply Context.Ar.and (Readable.pref hpT.wk.wk tq)
    apply Context.Ar.and (Readable.pref tq hzT.wk.wk)
    apply Context.Ar.and hPq
    exact Readable.gap tq hzT.wk.wk tg
  obtain ⟨Q, hQ⟩ := Context.line hm d G hGar
  have hGP : Present G := ⟨Q, funext fun g => propext (hQ g)⟩
  obtain ⟨g, _, ⟨q, hpq, hqz, hPq, hgap⟩, hmin⟩ :=
    (natWO hm).least hGP ⟨t.gap p z, trivial, p, tr.refl p, h.1, yes, rfl⟩
  by_cases hqe : q = z
  · exact hnz (hqe ▸ hPq)
  · obtain ⟨b, hpush⟩ := tr.next hqz hqe
    have hbx : b = x := h.2 q b (t.push q b) hpq rfl hpush
    subst b
    let q' := t.push q x
    have hqq' : q ≠ q' := fun heq => tr.strict q x (by change t.pref q' q; rw [← heq]; exact tr.refl q)
    have hlt : below (t.gap q' z) g := hgap ▸ tr.gap (tr.up q x) hqq' hpush
    exact hmin (t.gap q' z) trivial hlt ⟨q', tr.trans hpq (tr.up q x), hpush, step q hPq, rfl⟩

/-- Reachability for `E` at `s` implies reachability for `Cascade t E` at the
singleton stack `t.push t.nil s`. -/
theorem reached_cascade {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} [Readable t] (tr : Tree t) {E : Graph M} {s : Num M}
    (r : Reached E s) : Reached (Cascade t E) (t.push t.nil s) := by
  intro P hP hprog
  have hPnil : P t.nil := by
    apply hprog
    rintro z ⟨p, x, hpx, _⟩
    exact (tr.strict p x (hpx ▸ tr.nil p)).elim
  obtain ⟨R, hR⟩ := hP
  obtain ⟨C, ⟨d⟩, hRV, _⟩ := Context.parameters R R (zero M) (zero M) (zero M) (zero M)
  let Q : Bits M := fun x => ∀ p w, t.push p x = w → P p → P w
  have hQar : C.more.Ar (fun v => Q v.2) := by
    apply Context.Ar.all
    apply Context.Ar.all
    have tx : C.more.more.more.Tm (fun v => v.1.1.2) := (Context.Tm.last C).wk.wk
    have tp : C.more.more.more.Tm (fun v => v.1.2) := (Context.Tm.last C.more).wk
    have tw : C.more.more.more.Tm (fun v => v.2) := Context.Tm.last C.more.more
    have hPp : C.more.more.more.Ar (fun v => P v.1.2) :=
      (hRV.wk.wk.wk.read tp).congr fun v => by rw [hR]
    have hPw : C.more.more.more.Ar (fun v => P v.2) :=
      (hRV.wk.wk.wk.read tw).congr fun v => by rw [hR]
    exact Context.Ar.imp (Readable.push tp tx tw) (Context.Ar.imp hPp hPw)
  obtain ⟨Q0, hQ0⟩ := Context.line hm d Q hQar
  have hQP : Present Q := ⟨Q0, funext fun x => propext (hQ0 x)⟩
  have hQprog : ∀ x, (∀ y, E x y → Q y) → Q x := by
    intro x ih p w hpw hPp
    apply hprog w
    rintro z ⟨p', x', hpw', hrest⟩
    obtain ⟨rfl, rfl⟩ := tr.inj (hpw'.trans hpw.symm)
    rcases hrest with rfl | ⟨y, hxy, htimes⟩
    · exact hPp
    · exact times_induct hm tr ⟨R, hR⟩ hPp (fun q hPq => ih y hxy q (t.push q y) rfl hPq) htimes
  exact r Q hQP hQprog t.nil (t.push t.nil s) rfl hPnil

end TR0.Order
