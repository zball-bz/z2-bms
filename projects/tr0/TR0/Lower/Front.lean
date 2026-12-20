import TR0.Lower.SupportAr
import TR0.Lower.Collar

/-!
# Fronts and tail boxes for boosted support layouts

Defines the barred strip front `front` and the collared tail wrapper `tailBox`
over a forest algebra `D` and gear `J`. Proves the empty-tail reduction
(`tailBox_nil`), depth validity (`Layout.valid`, `Layout.front_valid`,
`Layout.tail_valid`), weakening and rebasing (`Layout.weaken`, `Layout.rebase`),
transport along embeddings (`front_move`, `tailBox_move`), and fixed-context
arithmetic graph readability (`front_ar`, `tailBox_ar`).
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Context Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {h : Nat}

/-- Barred strip front built from the depth-`d` bar header and the strip of `u`. -/
def front (D : Ops M) (J : Gear M) (d u : Num M) : Num M :=
  D.node (succ d) (J.bar d) (J.strip d u)

/-- Tail box wrapping a suffix `H` behind the barred strip front of `u`. -/
def tailBox (D : Ops M) (J : Gear M) (d u H : Num M) : Num M :=
  wrap D J (succ d) (succ d) (J.bar d) (J.strip d u) H

/-- A tail box with empty suffix reduces to its front. -/
theorem tailBox_nil {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M}
    (E : System D L P) (rst : Restrict D J) (d u : Num M) :
    tailBox D J d u D.nil = front D J d u := by
  simp only [tailBox, wrap, front, rst.zero, E.laws.hor.right]

/-- The strip underlying a support layout is valid at depth `d + 2`. -/
theorem Layout.valid {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {d p w u : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (hl : Layout D J L t a A d p w u) :
    D.valid (succ (succ d)) (J.strip d u) :=
  Packet.strip_valid vec hl fun _ _ hs => Support.valid E.model E.laws.maps rst hs

/-- The front of a support layout is valid at depth `d + 1`. -/
theorem Layout.front_valid {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {d p w u : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (hl : Layout D J L t a A d p w u) :
    D.valid (succ d) (front D J d u) :=
  E.laws.hor.node (Layout.valid E vec rst hl)

/-- The tail box of a support layout with a valid suffix `H` is valid at depth `d + 1`. -/
theorem Layout.tail_valid {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {d p w u H : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (hl : Layout D J L t a A d p w u) (hH : D.valid (succ d) H) :
    D.valid (succ d) (tailBox D J d u H) :=
  E.laws.hor.node <| E.laws.hor.join
    (Layout.valid E vec rst hl)
    (rst.valid (succ d) (succ (succ d)) H (ltNext E.model (succ d)) hH)

/-- Weakens a support layout along an embedding `Along D A (succ d) p (succ m) q e`,
commuting its strip with `D.move e`. -/
theorem Layout.weaken {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {d p m q e w u : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (hl : Layout D J L t a A d p w u)
    (ha : Along D A (succ d) p (succ m) q e) :
    ∃ v, Layout D J L t a A m q w v ∧ J.strip m v = D.move e (J.strip d u) :=
  Packet.transport vec hl ha.1 fun _ _ hs => Support.weaken E.model E.laws.maps rst hs ha

/-- Transfers a support layout across host stacks agreeing on all labels below `d + 1`. -/
theorem Layout.rebase {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A B : Bits M} {d p q w u : Num M}
    (E : System D L P) (hl : Layout D J L t a A d p w u)
    (heq : ∀ i, below i (succ d) → label A (succ d) p i = label B (succ d) q i) :
    Layout D J L t a B d q w u :=
  ⟨hl.1, fun i hi => Support.rebase E.model E.laws.maps (hl.2 i hi) heq⟩

/-- Moving a front along an embedding `D.emb (succ d) (succ m) e` preserves its shape
whenever the strip transports along `e`. -/
theorem front_move {D : Ops M} {J : Gear M} {d m e u v : Num M}
    (rst : Restrict D J) (he : D.emb (succ d) (succ m) e)
    (hmove : J.strip m v = D.move e (J.strip d u)) :
    D.move e (front D J d u) = front D J m v := by
  simp only [front, rst.bar d m e he, ← hmove]

/-- Moving a tail box along an embedding `D.emb (succ d) (succ m) e` commutes with
transporting both its strip and its suffix `H`. -/
theorem tailBox_move {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {d m e u v H : Num M}
    (E : System D L P) (rst : Restrict D J)
    (he : D.emb (succ d) (succ m) e)
    (hu : D.valid (succ (succ d)) (J.strip d u))
    (hH : D.valid (succ d) H)
    (hmove : J.strip m v = D.move e (J.strip d u)) :
    D.move e (tailBox D J d u H) = tailBox D J m v (D.move e H) := by
  have hb : D.valid (succ (succ d)) (J.boost (succ d) (succ (succ d)) H) :=
    rst.valid (succ d) (succ (succ d)) H (ltNext E.model (succ d)) hH
  simp only [tailBox, wrap, rst.bar d m e he,
    E.laws.maps.join (E.laws.maps.extend he) hu hb,
    rst.natural (succ d) (succ m) e he H, ← hmove]

/-- Fixed-context arithmetic readability of the graph of `front`. -/
theorem front_ar {D : Ops M} {J : Gear M} [Forest.Readable D] [Gear.Readable J]
    {C : Context M} {d u z : C.D → Num M}
    (hd : C.Tm d) (hu : C.Tm u) (hz : C.Tm z) :
    C.Ar (fun x => front D J (d x) (u x) = z x) := by
  apply Context.Ar.congr
    (p := fun x => ∃ e g, J.bar (d x) = e ∧ J.strip (d x) (u x) = g ∧
      D.node (succ (d x)) e g = z x)
  · apply Context.Ar.ex
    apply Context.Ar.ex
    have td : C.more.more.Tm (fun x => d x.1.1) := hd.wk.wk
    have tu : C.more.more.Tm (fun x => u x.1.1) := hu.wk.wk
    have tz : C.more.more.Tm (fun x => z x.1.1) := hz.wk.wk
    have te : C.more.more.Tm (fun x => x.1.2) := (Context.Tm.last C).wk
    have tg : C.more.more.Tm (fun x => x.2) := Context.Tm.last C.more
    exact Context.Ar.and (Gear.Readable.bar td te)
      (Context.Ar.and (Gear.Readable.strip td tu tg)
        (Forest.Readable.node td.succ te tg tz))
  · intro x
    constructor
    · rintro ⟨e, g, rfl, rfl, hnode⟩
      exact hnode
    · intro hfront
      exact ⟨J.bar (d x), J.strip (d x) (u x), rfl, rfl, hfront⟩

/-- Fixed-context arithmetic readability of the graph of `tailBox`. -/
theorem tailBox_ar {D : Ops M} {J : Gear M} [Forest.Readable D] [Gear.Readable J]
    {C : Context M} {d u H z : C.D → Num M}
    (hd : C.Tm d) (hu : C.Tm u) (hH : C.Tm H) (hz : C.Tm z) :
    C.Ar (fun x => tailBox D J (d x) (u x) (H x) = z x) := by
  apply Context.Ar.congr
    (p := fun x => ∃ e g b q,
      J.bar (d x) = e ∧
      J.strip (d x) (u x) = g ∧
      J.boost (succ (d x)) (succ (succ (d x))) (H x) = b ∧
      D.join g b = q ∧
      D.node (succ (d x)) e q = z x)
  · let C0 := C.more
    let C1 := C0.more
    let C2 := C1.more
    apply Context.Ar.ex
    apply Context.Ar.ex
    apply Context.Ar.ex
    apply Context.Ar.ex
    have td : C2.more.Tm (fun x => d x.1.1.1.1) := hd.wk.wk.wk.wk
    have tu : C2.more.Tm (fun x => u x.1.1.1.1) := hu.wk.wk.wk.wk
    have tH : C2.more.Tm (fun x => H x.1.1.1.1) := hH.wk.wk.wk.wk
    have tz : C2.more.Tm (fun x => z x.1.1.1.1) := hz.wk.wk.wk.wk
    have te : C2.more.Tm (fun x => x.1.1.1.2) := (Context.Tm.last C).wk.wk.wk
    have tg : C2.more.Tm (fun x => x.1.1.2) := (Context.Tm.last C0).wk.wk
    have tb : C2.more.Tm (fun x => x.1.2) := (Context.Tm.last C1).wk
    have tq : C2.more.Tm (fun x => x.2) := Context.Tm.last C2
    refine Context.Ar.and (Gear.Readable.bar td te) ?_
    refine Context.Ar.and (Gear.Readable.strip td tu tg) ?_
    refine Context.Ar.and (Gear.Readable.boost td.succ td.succ.succ tH tb) ?_
    refine Context.Ar.and (Forest.Readable.join tg tb tq) ?_
    exact Forest.Readable.node td.succ te tq tz
  · intro x
    constructor
    · rintro ⟨e, g, b, q, rfl, rfl, rfl, rfl, hnode⟩
      exact hnode
    · intro htail
      exact ⟨J.bar (d x), J.strip (d x) (u x),
        J.boost (succ (d x)) (succ (succ (d x))) (H x),
        D.join (J.strip (d x) (u x)) (J.boost (succ (d x)) (succ (succ (d x))) (H x)),
        rfl, rfl, rfl, rfl, htail⟩

end TR0.LowerBound
