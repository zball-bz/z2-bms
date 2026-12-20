import TR0.Lower.Vectors
import TR0.Order.Cascade

/-!
# Pointwise graph packets over finite-word tape vectors

Defines `Packet D t F w u`, relating a source-task list `w` and an actual body
list `u` of equal tape length pointwise along `D.atTime` via `F`. Proves the
constructors/destructors `Packet.nil`, `Packet.push`, `Packet.pop`, and
`Packet.nil_right`, strip preservation lemmas `Packet.strip_valid` and
`Packet.transport`, and arithmetic readability `packet_ar`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits Context)
open BMSBounds.Forest

variable {M : Uniform.Model} {n : Nat}

/-- Pointwise relation `F` between a source-task list `w` and an actual body
list `u` of equal length along the tape `t` and forest accessor `D.atTime`. -/
def Packet (D : Ops M) (t : TR0.Order.Tape M) (F : RelativeChains.Graph M)
    (w u : Num M) : Prop :=
  len t w = len t u ∧ ∀ i, below i (len t w) → F (D.atTime w i) (D.atTime u i)

/-- The empty source and body lists form a packet for any relation `F`. -/
theorem Packet.nil {D : Ops M} {J : Gear M} {t : TR0.Order.Tape M}
    {F : RelativeChains.Graph M} (hm : Theory.Models M (BMSBounds.theory n))
    (vec : Vectors D J t) : Packet D t F t.nil t.nil := by
  refine ⟨rfl, fun i hi => ?_⟩
  rw [vec.empty] at hi
  exact (FiniteLabels.below_zero hm i hi).elim

/-- Appending an `F`-related pair preserves `Packet`. -/
theorem Packet.push {D : Ops M} {J : Gear M} {t : TR0.Order.Tape M}
    {F : RelativeChains.Graph M} {w u x g : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (vec : Vectors D J t)
    (hw : Packet D t F w u) (hfg : F x g) :
    Packet D t F (t.push w x) (t.push u g) := by
  refine ⟨by rw [vec.length, vec.length, hw.1], fun i hi => ?_⟩
  rw [vec.length, FiniteLabels.below_succ hm] at hi
  rcases hi with hi | rfl
  · rw [vec.prior w x i hi, vec.prior u g i (hw.1 ▸ hi)]
    exact hw.2 i hi
  · rw [vec.last w x, hw.1, vec.last u g]
    exact hfg

/-- A packet with an empty source list must have an empty body list. -/
theorem Packet.nil_right {D : Ops M} {J : Gear M} {t : TR0.Order.Tape M}
    {F : RelativeChains.Graph M} {u : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (vec : Vectors D J t)
    (tr : TR0.Order.Tree t) (hw : Packet D t F t.nil u) : u = t.nil := by
  by_contra hne
  obtain ⟨v, g, rfl⟩ := tr.pop u hne
  have hlen := hw.1
  rw [vec.empty, vec.length] at hlen
  exact hm _ .nonzero _ hlen.symm

/-- Inverting a packet whose source list ends with `t.push p x`. -/
theorem Packet.pop {D : Ops M} {J : Gear M} {t : TR0.Order.Tape M}
    {F : RelativeChains.Graph M} {p x u : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (vec : Vectors D J t)
    (tr : TR0.Order.Tree t) (hw : Packet D t F (t.push p x) u) :
    ∃ v g, u = t.push v g ∧ Packet D t F p v ∧ F x g := by
  have hne : u ≠ t.nil := by
    intro h
    have hlen := hw.1
    rw [h, vec.length, vec.empty] at hlen
    exact hm _ .nonzero _ hlen
  obtain ⟨v, g, rfl⟩ := tr.pop u hne
  have hlen : len t p = len t v := by
    have h := hw.1
    rw [vec.length, vec.length] at h
    exact hm _ .injective _ _ h
  refine ⟨v, g, rfl, ⟨hlen, fun i hi => ?_⟩, ?_⟩
  · have hi' : below i (len t (t.push p x)) := by
      rw [vec.length, FiniteLabels.below_succ hm]
      exact Or.inl hi
    have hf := hw.2 i hi'
    rw [vec.prior p x i hi, vec.prior v g i (hlen ▸ hi)] at hf
    exact hf
  · have hi' : below (len t p) (len t (t.push p x)) := by
      rw [vec.length, FiniteLabels.below_succ hm]
      exact Or.inr rfl
    have hf := hw.2 (len t p) hi'
    rw [vec.last p x, hlen, vec.last v g] at hf
    exact hf

/-- Pointwise depth validity of the body entries implies validity of the strip. -/
theorem Packet.strip_valid {D : Ops M} {J : Gear M} {t : TR0.Order.Tape M}
    {F : RelativeChains.Graph M} {d w u : Num M}
    (vec : Vectors D J t) (hw : Packet D t F w u)
    (hv : ∀ x g, F x g → D.valid (succ (succ (succ d))) g) :
    D.valid (succ (succ d)) (J.strip d u) :=
  vec.strip_valid d u fun i hi => hv _ _ (hw.2 i (hw.1.symm ▸ hi))

/-- Transporting a packet along an embedding `e` commutes with `J.strip`. -/
theorem Packet.transport {D : Ops M} {J : Gear M} {t : TR0.Order.Tape M}
    {F F' : RelativeChains.Graph M} {d m e w u : Num M}
    (vec : Vectors D J t) (hw : Packet D t F w u)
    (he : D.emb (succ d) (succ m) e)
    (hf : ∀ x g, F x g → F' x (D.move e g)) :
    ∃ v, Packet D t F' w v ∧ J.strip m v = D.move e (J.strip d u) := by
  obtain ⟨v, hlen, hat, hstrip⟩ := vec.transport d m e u he
  refine ⟨v, ⟨hw.1.trans hlen.symm, fun i hi => ?_⟩, hstrip⟩
  rw [hat i (hw.1 ▸ hi)]
  exact hf _ _ (hw.2 i hi)

/-- Fixed-context arithmetic readability of `Packet` for a readable forest
and tape and a contextualized graph `RelativeChains.graph (f z)`. -/
theorem packet_ar {D : Ops M} {t : TR0.Order.Tape M}
    [BMSBounds.Forest.Readable D] [TR0.Order.Readable t]
    (C : Context M) {f : C.D → Bits M} {w u : C.D → Num M}
    (vf : C.V f) (wT : C.Tm w) (uT : C.Tm u) :
    C.Ar (fun z => Packet D t (RelativeChains.graph (f z)) (w z) (u z)) := by
  apply Context.Ar.congr
    (p := fun z => ∃ e l, t.nil = e ∧ t.gap e (w z) = l ∧ t.gap e (u z) = l ∧
      ∀ i, below i l → ∃ x y, D.atTime (w z) i = x ∧ D.atTime (u z) i = y ∧
        RelativeChains.graph (f z) x y)
  · apply Context.Ar.ex
    apply Context.Ar.ex
    have te : C.more.more.Tm (fun v => v.1.2) := (Context.Tm.last C).wk
    have tl : C.more.more.Tm (fun v => v.2) := Context.Tm.last C.more
    have tw : C.more.more.Tm (fun v => w v.1.1) := wT.wk.wk
    have tu : C.more.more.Tm (fun v => u v.1.1) := uT.wk.wk
    refine Context.Ar.and (TR0.Order.Readable.nil te) ?_
    refine Context.Ar.and (TR0.Order.Readable.gap te tw tl) ?_
    refine Context.Ar.and (TR0.Order.Readable.gap te tu tl) ?_
    apply Context.Ar.all
    have ti : C.more.more.more.Tm (fun v => v.2) := Context.Tm.last C.more.more
    refine Context.Ar.imp (by frame_arith) ?_
    apply Context.Ar.ex
    apply Context.Ar.ex
    have tw5 : C.more.more.more.more.more.Tm (fun v => w v.1.1.1.1.1) := tw.wk.wk.wk
    have tu5 : C.more.more.more.more.more.Tm (fun v => u v.1.1.1.1.1) := tu.wk.wk.wk
    have ti5 : C.more.more.more.more.more.Tm (fun v => v.1.1.2) := ti.wk.wk
    have tx : C.more.more.more.more.more.Tm (fun v => v.1.2) :=
      (Context.Tm.last C.more.more.more).wk
    have ty : C.more.more.more.more.more.Tm (fun v => v.2) :=
      Context.Tm.last C.more.more.more.more
    have vf5 : C.more.more.more.more.more.V (fun v => f v.1.1.1.1.1) :=
      vf.wk.wk.wk.wk.wk
    refine Context.Ar.and (BMSBounds.Forest.Readable.atTime tw5 ti5 tx) ?_
    refine Context.Ar.and (BMSBounds.Forest.Readable.atTime tu5 ti5 ty) ?_
    exact RelativeChains.graphAr vf5 tx ty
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
