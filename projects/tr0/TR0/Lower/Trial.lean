import TR0.Lower.TailAr
import TR0.Lower.Recurrence

/-!
# Parametric copy-count induction for trial families

Defines `TrialPred`, the copy-count permission statement `Trial`, and the two
trial predicates `CaseX` and `CaseZ`. Proves fixed-context arithmetic
readability (`caseX_ar`, `caseZ_ar`), number induction over possibly
nonstandard copy counts (`trial_induct`), and boundary application
(`Trial.use`).
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Present Context Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {h : Nat}

/-- Predicate selecting `(d, p, B, U, l)` parameters for a trial run. -/
abbrev TrialPred (M : Uniform.Model) :=
  Num M → Num M → Num M → Num M → Num M → Prop

/-- Copy-count permission statement: for every frame and `Q`-admissible run
parameters, nesting `m` copies of `(U, d, l, N.tall d f)` under a fitting
header `f` yields `W` at the tip label. -/
def Trial (D : Ops M) (N : Nest M) {X : Real M} (L : Language (bits X) h)
    (P : Calls M) (A : Bits M) (Q : TrialPred M) (m : Num M) : Prop :=
  ∀ d p v f B U l, Stack L A (succ d) p → Slice A (succ d) p d v →
    Fits D L (label A (succ d) p d) d v f A → D.valid (succ d) B →
    P A d p B → Q d p B U l →
    ∀ e r z, N.tall d f = e → N.run U d l e m = r → D.node d f r = z →
      W D L P A (label A (succ d) p d) d v z

/-- Trial predicate for the unshifted `x`-case: `U = B` and `l = succ d`. -/
def CaseX : TrialPred M :=
  fun d _ B U l => U = B ∧ l = succ d

/-- Trial predicate for the boosted `z`-case: `l = succ (succ d)` and `U`
joins `B` with the front of a layout for `(a, A, d, p, w)`. -/
def CaseZ (D : Ops M) (J : Gear M) {X : Real M} (L : Language (bits X) h)
    (t : TR0.Order.Tape M) (a A : Bits M) (w : Num M) : TrialPred M :=
  fun d p B U l => l = succ (succ d) ∧
    ∃ u F, Layout D J L t a A d p w u ∧ front D J d u = F ∧ D.join B F = U

/-- Fixed-context arithmetic readability of `CaseX`. -/
theorem caseX_ar {C : Context M} {d p B U l : C.D → Num M}
    (hd : C.Tm d) (hB : C.Tm B) (hU : C.Tm U) (hl : C.Tm l) :
    C.Ar (fun z => CaseX (d z) (p z) (B z) (U z) (l z)) :=
  Context.Ar.and (Context.Ar.eq hU hB) (Context.Ar.eq hl hd.succ)

/-- Fixed-context arithmetic readability of `CaseZ`. -/
theorem caseZ_ar {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {t : TR0.Order.Tape M}
    [Forest.Readable D] [Gear.Readable J] [TR0.Order.Readable t]
    {C : Context M} {a A : C.D → Bits M} {w d p B U l : C.D → Num M}
    (xx : C.V (fun _ => bits X)) (ha : C.V a) (hA : C.V A)
    (hw : C.Tm w) (hd : C.Tm d) (hp : C.Tm p)
    (hB : C.Tm B) (hU : C.Tm U) (hl : C.Tm l) :
    C.Ar (fun z => CaseZ D J L t (a z) (A z) (w z) (d z) (p z) (B z) (U z) (l z)) := by
  dsimp only [CaseZ, Layout]
  let C0 := C.more
  let C1 := C0.more
  refine Context.Ar.and (Context.Ar.eq hl hd.succ.succ) ?_
  apply Context.Ar.ex
  apply Context.Ar.ex
  have tu : C1.Tm (fun z => z.1.2) := (Context.Tm.last C).wk
  have tF : C1.Tm (fun z => z.2) := Context.Tm.last C0
  refine Context.Ar.and
    (packet_support_ar xx.wk.wk ha.wk.wk hA.wk.wk hd.wk.wk hp.wk.wk hw.wk.wk tu) ?_
  exact Context.Ar.and (front_ar hd.wk.wk tu tF)
    (Forest.Readable.join hB.wk.wk tF hU.wk.wk)

/-- Number induction over possibly nonstandard copy counts for `Trial` at
`CaseX` or `CaseZ`. -/
theorem trial_induct {X : Real M} {D : Ops M} {J : Gear M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {Q : TrialPred M}
    [Forest.Readable D] [Nest.Readable N] [Gear.Readable J] [TR0.Order.Readable t]
    (E : System D L P) (pa : Present a) (pA : Present A) (w : Num M)
    (hxz : Q = CaseX ∨ Q = CaseZ D J L t a A w)
    (h0 : Trial D N L P A Q (zero M))
    (hs : ∀ m, Trial D N L P A Q m → Trial D N L P A Q (succ m)) :
    ∀ m, Trial D N L P A Q m := by
  obtain ⟨C, ⟨c⟩, hX, ha, hA, _, hw, _⟩ :=
    BMSBounds.Ramified.room (X0 := bits X) (X1 := a) (X2 := A) (X3 := a)
      w (zero M) (zero M) ⟨X, rfl⟩ pa pA pa
  have hAr : C.more.Ar (fun x => Trial D N L P A Q x.2) := by
    dsimp only [Trial]
    let C0 := C.more
    let C1 := C0.more
    let C2 := C1.more
    let C3 := C2.more
    let C4 := C3.more
    let C5 := C4.more
    let C6 := C5.more
    let C7 := C6.more
    let C8 := C7.more
    let C9 := C8.more
    let C10 := C9.more
    apply Context.Ar.all
    apply Context.Ar.all
    apply Context.Ar.all
    apply Context.Ar.all
    apply Context.Ar.all
    apply Context.Ar.all
    apply Context.Ar.all
    have tm7 : C7.Tm (fun x => x.1.1.1.1.1.1.1.2) :=
      (Context.Tm.last C).wk.wk.wk.wk.wk.wk.wk
    have td : C7.Tm (fun x => x.1.1.1.1.1.1.2) :=
      (Context.Tm.last C0).wk.wk.wk.wk.wk.wk
    have tp : C7.Tm (fun x => x.1.1.1.1.1.2) :=
      (Context.Tm.last C1).wk.wk.wk.wk.wk
    have tv : C7.Tm (fun x => x.1.1.1.1.2) :=
      (Context.Tm.last C2).wk.wk.wk.wk
    have tf : C7.Tm (fun x => x.1.1.1.2) :=
      (Context.Tm.last C3).wk.wk.wk
    have tB : C7.Tm (fun x => x.1.1.2) :=
      (Context.Tm.last C4).wk.wk
    have tU : C7.Tm (fun x => x.1.2) :=
      (Context.Tm.last C5).wk
    have tl : C7.Tm (fun x => x.2) :=
      Context.Tm.last C6
    have xx7 : C7.V (fun _ => bits X) := hX.wk.wk.wk.wk.wk.wk.wk.wk
    have ha7 : C7.V (fun _ => a) := ha.wk.wk.wk.wk.wk.wk.wk.wk
    have hA7 : C7.V (fun _ => A) := hA.wk.wk.wk.wk.wk.wk.wk.wk
    have hw7 : C7.Tm (fun _ => w) := hw.wk.wk.wk.wk.wk.wk.wk.wk
    have hQ : C7.Ar (fun x => Q (x.1.1.1.1.1.1.2) (x.1.1.1.1.1.2)
        (x.1.1.2) (x.1.2) x.2) := by
      rcases hxz with rfl | rfl
      · exact caseX_ar td tB tU tl
      · exact caseZ_ar xx7 ha7 hA7 hw7 td tp tB tU tl
    refine Context.Ar.imp (stackAr xx7 hA7 td.succ tp) ?_
    refine Context.Ar.imp (sliceAr hA7 td.succ tp td tv) ?_
    refine Context.Ar.imp (fitsAr xx7 (labelAr hA7 td.succ tp td) td tv tf hA7) ?_
    refine Context.Ar.imp (Forest.Readable.valid td.succ tB) ?_
    refine Context.Ar.imp (E.ar xx7 hA7 td tp tB) ?_
    refine Context.Ar.imp hQ ?_
    apply Context.Ar.all
    apply Context.Ar.all
    apply Context.Ar.all
    have te : C10.Tm (fun x => x.1.1.2) := (Context.Tm.last C7).wk.wk
    have tr : C10.Tm (fun x => x.1.2) := (Context.Tm.last C8).wk
    have tz : C10.Tm (fun x => x.2) := Context.Tm.last C9
    have td10 : C10.Tm (fun x => x.1.1.1.1.1.1.1.1.1.2) := td.wk.wk.wk
    have tp10 : C10.Tm (fun x => x.1.1.1.1.1.1.1.1.2) := tp.wk.wk.wk
    have tv10 : C10.Tm (fun x => x.1.1.1.1.1.1.1.2) := tv.wk.wk.wk
    have tf10 : C10.Tm (fun x => x.1.1.1.1.1.1.2) := tf.wk.wk.wk
    have tU10 : C10.Tm (fun x => x.1.1.1.1.2) := tU.wk.wk.wk
    have tl10 : C10.Tm (fun x => x.1.1.1.2) := tl.wk.wk.wk
    have tm10 : C10.Tm (fun x => x.1.1.1.1.1.1.1.1.1.1.2) := tm7.wk.wk.wk
    have xx10 : C10.V (fun _ => bits X) := xx7.wk.wk.wk
    have hA10 : C10.V (fun _ => A) := hA7.wk.wk.wk
    refine Context.Ar.imp (Nest.Readable.tall td10 tf10 te) ?_
    refine Context.Ar.imp (Nest.Readable.run tU10 td10 tl10 te tm10 tr) ?_
    refine Context.Ar.imp (Forest.Readable.node td10 tf10 tr tz) ?_
    exact wAr E.ar xx10 hA10 (labelAr hA10 td10.succ tp10 td10) td10 tv10 tz
  exact Context.ind E.model c (fun m => Trial D N L P A Q m) hAr h0 hs

/-- Applies `Trial` at a boundary `c` via `c.tip`. -/
theorem Trial.use {X : Real M} {D : Ops M} {N : Nest M}
    {L : Language (bits X) h} {P : Calls M} {A y : Bits M} {Q : TrialPred M}
    {d p v f B U l m : Num M}
    (ht : Trial D N L P A Q m)
    (c : Boundary L A d p y v)
    (fit : Fits D L y d v f A)
    (vb : D.valid (succ d) B)
    (ok : P A d p B)
    (cq : Q d p B U l) :
    W D L P A y d v (D.node d f (N.run U d l (N.tall d f) m)) := by
  have h := ht d p v f B U l c.big c.cut (c.tip.symm ▸ fit) vb ok cq
    (N.tall d f) (N.run U d l (N.tall d f) m)
    (D.node d f (N.run U d l (N.tall d f) m)) rfl rfl rfl
  rwa [c.tip] at h

#print axioms trial_induct
#print axioms Trial.use

end TR0.LowerBound
