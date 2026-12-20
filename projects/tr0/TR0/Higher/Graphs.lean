import TR0.Higher.Maps
import TR0.Lower.Graph

/-!
# Coded graphs inside `Rich` domains

Defines `CodeIn A E` for binary graphs coded inside a `RelativeChains.Domain`,
shows `CodeIn` implies `TR0.Order.Coded` under `Rich X A`, provides the generic
builder `codeIn_of_ar` via `AMap.mem` and pairing injectivity, and instantiates
it for `TR0.LowerBound.route` (`route_ar`, `route_in`) and `TR0.Order.Cascade`
(`cascade_in`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num Real pair zero)
open BMSBounds.ColumnDescent (Bits bits Language Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (Domain Graph graph graphAr)
open BMSBounds.Forest (Calls CallsAr Ops Readable argAr moveAr stackAr alongAr)

variable {M : Structure.{0,0,0,0} sig} {n h : Nat}

/-- A binary graph `E` is coded by a real `r` belonging to the domain `A`. -/
def CodeIn (A : RelativeChains.Domain M) (E : Graph M) : Prop :=
  ∃ r : Bits M, A r ∧ ∀ i j, graph r i j ↔ E i j

/-- Any graph coded in a `Rich X A` domain is coded in `M`. -/
theorem CodeIn.coded {X : Bits M} {A : Domain M} {E : Graph M}
    (ra : Rich X A) (he : CodeIn A E) : TR0.Order.Coded E := by
  obtain ⟨r, ar, hr⟩ := he
  exact ⟨r, ra.real ar, hr⟩

/-- Build a `CodeIn A (f b u)` witness from an arithmetic family of graphs
`f : Num M → Bits M → Graph M` via `AMap.mem` and pairing injectivity. -/
theorem codeIn_of_ar (hm : Theory.Models M (BMSBounds.theory n))
    {X u : Bits M} {A : Domain M}
    (ra : Rich X A) (au : A u) (b : Num M)
    (f : Num M → Bits M → Graph M)
    (hf : ∀ {C : Context M} {k p i j},
      C.V (fun _ => X) → C.Tm k → C.V p → C.Tm i → C.Tm j →
        C.Ar (fun z => f (k z) (p z) (i z) (j z))) :
    CodeIn A (f b u) := by
  let g : Num M → Bits M → Bits M := fun k p z => ∃ i j, z = pair i j ∧ f k p i j
  have hg : AMap X g := by
    intro C k p hX hk hp
    change C.more.Ar (fun w => ∃ i j, w.2 = pair i j ∧ f (k w.1) (p w.1) i j)
    refine Ar.ex (Ar.ex ((Ar.eq (Tm.last C).wk.wk ((Tm.last C.more).wk.pair (Tm.last C.more.more))).and ?_))
    exact hf hX.wk.wk.wk hk.wk.wk.wk hp.wk.wk.wk (Tm.last C.more).wk (Tm.last C.more.more)
  refine ⟨g b u, hg.mem hm ra au b, fun i j => ?_⟩
  constructor
  · rintro ⟨i', j', heq, hrel⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq
    exact hrel
  · intro hrel
    exact ⟨i, j, rfl, hrel⟩

/-- Arithmeticity of `TR0.LowerBound.route` with varying stack parameter `a`. -/
theorem route_ar {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    [Readable D] (pc : CallsAr (bits X) P)
    {C : Context M} {a : C.D → Bits M} {x y : C.D → Num M}
    (hX : C.V (fun _ => bits X)) (ha : C.V a) (hx : C.Tm x) (hy : C.Tm y) :
    C.Ar (fun z => TR0.LowerBound.route D L P (a z) (x z) (y z)) := by
  unfold TR0.LowerBound.route
  let C1 := C.more
  let C2 := C1.more
  let C3 := C2.more
  let C4 := C3.more
  let C5 := C4.more
  let C6 := C5.more
  let C7 := C6.more
  apply Ar.ex
  apply Ar.ex
  apply Ar.ex
  apply Ar.ex
  apply Ar.ex
  apply Ar.ex
  apply Ar.ex
  apply Ar.ex
  have td : C7.more.Tm (fun v => v.1.1.1.1.1.1.1.2) :=
    (Tm.last C).wk.wk.wk.wk.wk.wk.wk
  have tp : C7.more.Tm (fun v => v.1.1.1.1.1.1.2) :=
    (Tm.last C1).wk.wk.wk.wk.wk.wk
  have tf : C7.more.Tm (fun v => v.1.1.1.1.1.2) :=
    (Tm.last C2).wk.wk.wk.wk.wk
  have tm : C7.more.Tm (fun v => v.1.1.1.1.2) :=
    (Tm.last C3).wk.wk.wk.wk
  have tq : C7.more.Tm (fun v => v.1.1.1.2) :=
    (Tm.last C4).wk.wk.wk
  have tt : C7.more.Tm (fun v => v.1.1.2) :=
    (Tm.last C5).wk.wk
  have tg : C7.more.Tm (fun v => v.1.2) :=
    (Tm.last C6).wk
  have tz : C7.more.Tm (fun v => v.2) :=
    Tm.last C7
  have hX' : C7.more.V (fun _ => bits X) := hX.wk.wk.wk.wk.wk.wk.wk.wk
  have ha' : C7.more.V (fun v => a v.1.1.1.1.1.1.1.1) := ha.wk.wk.wk.wk.wk.wk.wk.wk
  have hx' : C7.more.Tm (fun v => x v.1.1.1.1.1.1.1.1) := hx.wk.wk.wk.wk.wk.wk.wk.wk
  have hy' : C7.more.Tm (fun v => y v.1.1.1.1.1.1.1.1) := hy.wk.wk.wk.wk.wk.wk.wk.wk
  exact
    Ar.and (Ar.eq hx' (argAr td tp tf))
      (Ar.and (Ar.eq hy' (argAr tm tq tz))
        (Ar.and (stackAr hX' ha' tm tq)
          (Ar.and (alongAr ha' td tp tm tq tt)
            (Ar.and (Readable.move tt tf tg)
              (moveAr (D := D) (L := L) (B := fun _ _ => P)
                (BMSBounds.Forest.CallsAr.openAr (P := P) pc)
                hX' (Tm.zero _) hX' ha' tm tq tg tz)))))

/-- The routing graph `TR0.LowerBound.route D L P a` is coded in any
`Rich (bits X) A` domain containing `a`. -/
theorem route_in {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {A : Domain M} {a : Bits M} [Readable D]
    (hm : Theory.Models M (BMSBounds.theory n))
    (ra : Rich (bits X) A) (aa : A a) (pc : CallsAr (bits X) P) :
    CodeIn A (TR0.LowerBound.route D L P a) :=
  codeIn_of_ar hm ra aa (zero M) (fun _ p => TR0.LowerBound.route D L P p)
    (fun hX _ hp hi hj => route_ar pc hX hp hi hj)

private theorem times_ar {t : TR0.Order.Tape M} [TR0.Order.Readable t] {C : Context M}
    {fp fx fz : C.D → Num M} (hp : C.Tm fp) (hx : C.Tm fx) (hz : C.Tm fz) :
    C.Ar (fun v => TR0.Order.Times t (fp v) (fx v) (fz v)) := by
  unfold TR0.Order.Times
  apply Ar.and (TR0.Order.Readable.pref hp hz)
  apply Ar.all
  apply Ar.all
  apply Ar.all
  apply Ar.imp (TR0.Order.Readable.pref hp.wk.wk.wk (Tm.last C).wk.wk)
  apply Ar.imp
    (TR0.Order.Readable.push (Tm.last C).wk.wk (Tm.last C.more).wk (Tm.last C.more.more))
  apply Ar.imp (TR0.Order.Readable.pref (Tm.last C.more.more) hz.wk.wk.wk)
  exact Ar.eq (Tm.last C.more).wk hx.wk.wk.wk

/-- The cascade of a graph coded in a `Rich X A` domain along a readable tape
is coded in `A`. -/
theorem cascade_in {X : Bits M} {A : Domain M} {t : TR0.Order.Tape M} {E : Graph M}
    [TR0.Order.Readable t]
    (hm : Theory.Models M (BMSBounds.theory n))
    (ra : Rich X A) (he : CodeIn A E) :
    CodeIn A (TR0.Order.Cascade t E) := by
  obtain ⟨r, ar, hr⟩ := he
  have heq : TR0.Order.Cascade t (graph r) = TR0.Order.Cascade t E := by
    funext w z
    exact propext <| exists_congr fun p => exists_congr fun x =>
      and_congr_right fun _ => or_congr_right <|
        exists_congr fun y => and_congr_left fun _ => hr x y
  rw [← heq]
  refine codeIn_of_ar hm ra ar (zero M) (fun _ u => TR0.Order.Cascade t (graph u)) ?_
  intro C _ u w z _ _ hu hw hz
  unfold TR0.Order.Cascade
  apply Ar.ex
  apply Ar.ex
  let C1 := C.more
  have tw : C1.more.Tm (fun v => w v.1.1) := hw.wk.wk
  have tz : C1.more.Tm (fun v => z v.1.1) := hz.wk.wk
  have tp : C1.more.Tm (fun v => v.1.2) := (Tm.last C).wk
  have tx : C1.more.Tm (fun v => v.2) := Tm.last C1
  apply Ar.and (TR0.Order.Readable.push tp tx tw)
  apply Ar.or (Ar.eq tz tp)
  apply Ar.ex
  have ty : C1.more.more.Tm (fun v => v.2) := Tm.last C1.more
  exact Ar.and (graphAr hu.wk.wk.wk tx.wk ty) (times_ar tp.wk ty tz.wk)

end TR0.Higher
