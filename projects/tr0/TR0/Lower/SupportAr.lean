import TR0.Lower.Support
import TR0.Order.Internal

/-!
# Arithmetic readability and coding of boosted support records

Proves fixed-context arithmetic readability (`support_ar`) and internal coding
(`support_coded`) for `Support D J L a A d p`, defines the packet shorthand
`Layout`, and establishes fixed-context arithmetic readability
(`packet_support_ar`) for packets of support records over a readable tape.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Present Context Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {n h : Nat}

/-- A packet of boosted support records over host stack `(A, d + 1, p)`
linking source-task list `w` to actual body list `u`. -/
def Layout {X : Real M} (D : Ops M) (J : Gear M) (L : Language (bits X) h)
    (t : TR0.Order.Tape M) (a A : Bits M) (d p w u : Num M) : Prop :=
  Packet D t (Support D J L a A d p) w u

/-- Fixed-context arithmetic readability of `Support` when `D` and `J` are
readable. -/
theorem support_ar {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} [Forest.Readable D] [Gear.Readable J]
    {C : Context M} {a A : C.D → Bits M} {d p x g : C.D → Num M}
    (xx : C.V (fun _ => bits X)) (ha : C.V a) (hA : C.V A)
    (hd : C.Tm d) (hp : C.Tm p) (hx : C.Tm x) (hg : C.Tm g) :
    C.Ar (fun z => Support D J L (a z) (A z) (d z) (p z) (x z) (g z)) := by
  unfold Support
  let C0 := C.more
  let C1 := C0.more
  let C2 := C1.more
  let C3 := C2.more
  let C4 := C3.more
  let C5 := C4.more
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  have xx' : C5.V (fun _ => bits X) := xx.wk.wk.wk.wk.wk.wk
  have ha' : C5.V (fun z => a z.1.1.1.1.1.1) := ha.wk.wk.wk.wk.wk.wk
  have hA' : C5.V (fun z => A z.1.1.1.1.1.1) := hA.wk.wk.wk.wk.wk.wk
  have hd' : C5.Tm (fun z => d z.1.1.1.1.1.1) := hd.wk.wk.wk.wk.wk.wk
  have hp' : C5.Tm (fun z => p z.1.1.1.1.1.1) := hp.wk.wk.wk.wk.wk.wk
  have hx' : C5.Tm (fun z => x z.1.1.1.1.1.1) := hx.wk.wk.wk.wk.wk.wk
  have hg' : C5.Tm (fun z => g z.1.1.1.1.1.1) := hg.wk.wk.wk.wk.wk.wk
  have tb : C5.Tm (fun z => z.1.1.1.1.1.2) := (Context.Tm.last C).wk.wk.wk.wk.wk
  have tv : C5.Tm (fun z => z.1.1.1.1.2) := (Context.Tm.last C0).wk.wk.wk.wk
  have tf : C5.Tm (fun z => z.1.1.1.2) := (Context.Tm.last C1).wk.wk.wk
  have ti : C5.Tm (fun z => z.1.1.2) := (Context.Tm.last C2).wk.wk
  have te : C5.Tm (fun z => z.1.2) := (Context.Tm.last C3).wk
  have tr : C5.Tm (fun z => z.2) := Context.Tm.last C4
  have hsd : C5.Tm (fun z => succ (d z.1.1.1.1.1.1)) := hd'.succ
  have hagree : C5.Ar (fun z =>
      ∀ j, below j (z.1.1.1.1.1.2) → ∀ l, D.idx (z.1.2) j = l →
        label (a z.1.1.1.1.1.1) (z.1.1.1.1.1.2) (z.1.1.1.1.2) j =
          label (A z.1.1.1.1.1.1) (succ (d z.1.1.1.1.1.1)) (p z.1.1.1.1.1.1) l) := by
    apply Context.Ar.all
    refine Context.Ar.imp (Context.Ar.below (Context.Tm.last C5) tb.wk) ?_
    apply Context.Ar.all
    have tj : C5.more.more.Tm (fun z => z.1.2) := (Context.Tm.last C5).wk
    have tl : C5.more.more.Tm (fun z => z.2) := Context.Tm.last C5.more
    refine Context.Ar.imp (Forest.Readable.idx te.wk.wk tj tl) ?_
    exact Context.V.eq
      (labelAr ha'.wk.wk tb.wk.wk tv.wk.wk tj)
      (labelAr hA'.wk.wk hsd.wk.wk hp'.wk.wk tl)
  refine Context.Ar.and (Context.Ar.eq hx' (argAr tb tv tf)) ?_
  refine Context.Ar.and (stackAr xx' ha' tb tv) ?_
  refine Context.Ar.and (Forest.Readable.valid tb tf) ?_
  refine Context.Ar.and (Context.Ar.below ti hsd) ?_
  refine Context.Ar.and (Context.V.eq (labelAr hA' hsd hp' ti) ha') ?_
  refine Context.Ar.and (Forest.Readable.emb tb ti te) ?_
  refine Context.Ar.and hagree ?_
  refine Context.Ar.and (Forest.Readable.move te tf tr) ?_
  exact Gear.Readable.boost ti hsd.succ.succ tr hg'

/-- The support relation `Support D J L a A d p` is internally coded in `M`
when `D` and `J` are readable and `a`, `A` are present. -/
theorem support_coded {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} [Forest.Readable D] [Gear.Readable J]
    {a A : Bits M} (hm : Theory.Models M (BMSBounds.theory n))
    (pa : Present a) (pA : Present A) (d p : Num M) :
    TR0.Order.Coded (Support D J L a A d p) := by
  obtain ⟨C, ⟨w⟩, hX, ha, hA, _, hd, hp, _⟩ :=
    BMSBounds.Ramified.room (X0 := bits X) (X1 := a) (X2 := A) (X3 := a) d p p
      ⟨X, rfl⟩ pa pA pa
  refine TR0.Order.coded_of_ar hm w (Support D J L a A d p) ?_
  exact support_ar hX.wk.wk.wk ha.wk.wk.wk hA.wk.wk.wk hd.wk.wk.wk hp.wk.wk.wk
    (Context.Tm.last C.more).wk (Context.Tm.last C.more.more)

/-- Fixed-context arithmetic readability of `Packet` instantiated directly with
`Support D J L` for readable `D`, `J`, and `t`. -/
theorem packet_support_ar {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {t : TR0.Order.Tape M}
    [Forest.Readable D] [Gear.Readable J] [TR0.Order.Readable t]
    {C : Context M} {a A : C.D → Bits M} {d p w u : C.D → Num M}
    (xx : C.V (fun _ => bits X)) (ha : C.V a) (hA : C.V A)
    (hd : C.Tm d) (hp : C.Tm p) (hw : C.Tm w) (hu : C.Tm u) :
    C.Ar (fun z => Packet D t (Support D J L (a z) (A z) (d z) (p z)) (w z) (u z)) := by
  apply Context.Ar.congr
    (p := fun z => ∃ e l, t.nil = e ∧ t.gap e (w z) = l ∧ t.gap e (u z) = l ∧
      ∀ i, below i l → ∃ x y, D.atTime (w z) i = x ∧ D.atTime (u z) i = y ∧
        Support D J L (a z) (A z) (d z) (p z) x y)
  · apply Context.Ar.ex
    apply Context.Ar.ex
    have te : C.more.more.Tm (fun v => v.1.2) := (Context.Tm.last C).wk
    have tl : C.more.more.Tm (fun v => v.2) := Context.Tm.last C.more
    have tw : C.more.more.Tm (fun v => w v.1.1) := hw.wk.wk
    have tu : C.more.more.Tm (fun v => u v.1.1) := hu.wk.wk
    refine Context.Ar.and (TR0.Order.Readable.nil te) ?_
    refine Context.Ar.and (TR0.Order.Readable.gap te tw tl) ?_
    refine Context.Ar.and (TR0.Order.Readable.gap te tu tl) ?_
    apply Context.Ar.all
    have ti : C.more.more.more.Tm (fun v => v.2) := Context.Tm.last C.more.more
    refine Context.Ar.imp (Context.Ar.below ti tl.wk) ?_
    apply Context.Ar.ex
    apply Context.Ar.ex
    have tw5 : C.more.more.more.more.more.Tm (fun v => w v.1.1.1.1.1) := tw.wk.wk.wk
    have tu5 : C.more.more.more.more.more.Tm (fun v => u v.1.1.1.1.1) := tu.wk.wk.wk
    have ti5 : C.more.more.more.more.more.Tm (fun v => v.1.1.2) := ti.wk.wk
    have tx : C.more.more.more.more.more.Tm (fun v => v.1.2) :=
      (Context.Tm.last C.more.more.more).wk
    have ty : C.more.more.more.more.more.Tm (fun v => v.2) :=
      Context.Tm.last C.more.more.more.more
    have xx5 : C.more.more.more.more.more.V (fun _ => bits X) :=
      xx.wk.wk.wk.wk.wk
    have ha5 : C.more.more.more.more.more.V (fun v => a v.1.1.1.1.1) :=
      ha.wk.wk.wk.wk.wk
    have hA5 : C.more.more.more.more.more.V (fun v => A v.1.1.1.1.1) :=
      hA.wk.wk.wk.wk.wk
    have hd5 : C.more.more.more.more.more.Tm (fun v => d v.1.1.1.1.1) :=
      hd.wk.wk.wk.wk.wk
    have hp5 : C.more.more.more.more.more.Tm (fun v => p v.1.1.1.1.1) :=
      hp.wk.wk.wk.wk.wk
    refine Context.Ar.and (Forest.Readable.atTime tw5 ti5 tx) ?_
    refine Context.Ar.and (Forest.Readable.atTime tu5 ti5 ty) ?_
    exact support_ar xx5 ha5 hA5 hd5 hp5 tx ty
  · intro z
    constructor
    · rintro ⟨e, l, rfl, hlw, hlu, hall⟩
      refine ⟨hlw.trans hlu.symm, fun i hi => ?_⟩
      obtain ⟨x, y, hx, hy, hxy⟩ := hall i (hlw.symm ▸ hi)
      simpa only [hx, hy] using hxy
    · rintro ⟨hlen, hall⟩
      refine ⟨t.nil, len t (w z), rfl, rfl, hlen.symm, fun i hi => ?_⟩
      exact ⟨D.atTime (w z) i, D.atTime (u z) i, rfl, rfl, hall i hi⟩

end TR0.LowerBound
