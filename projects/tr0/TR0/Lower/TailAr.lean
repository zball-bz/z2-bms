import TR0.Lower.Tail
import TR0.Order.History

/-!
# Arithmetic readability and application of tail-box induction

Proves fixed-context arithmetic readability for `BaseCase` (`base_ar`) and
`TailCase` (`tail_ar`), combines `tail_inductive` with `Absolute.test` to
obtain `Appends` for any tail box behind an `Absolute` suffix (`tail_appends`),
and derives `Present` for the run-indexed base-case predicate (`base_present`).
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part Present Context Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {h : Nat}

/-- Fixed-context arithmetic readability of `BaseCase` over varying
`a`, `A`, and `w`. -/
theorem base_ar {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    [Forest.Readable D] [Gear.Readable J] [TR0.Order.Readable t]
    (E : System D L P)
    {C : Context M} {a A : C.D → Bits M} {w : C.D → Num M}
    (xx : C.V (fun _ => bits X)) (ha : C.V a) (hA : C.V A) (hw : C.Tm w) :
    C.Ar (fun z => BaseCase D J L P t (a z) (A z) (w z)) := by
  dsimp only [BaseCase, Layout]
  let C0 := C.more
  let C1 := C0.more
  let C2 := C1.more
  apply Context.Ar.all
  apply Context.Ar.all
  apply Context.Ar.all
  have xx3 : C2.V (fun _ => bits X) := xx.wk.wk.wk
  have ha3 : C2.V (fun z => a z.1.1.1) := ha.wk.wk.wk
  have hA3 : C2.V (fun z => A z.1.1.1) := hA.wk.wk.wk
  have hw3 : C2.Tm (fun z => w z.1.1.1) := hw.wk.wk.wk
  have td : C2.Tm (fun z => z.1.1.2) := (Context.Tm.last C).wk.wk
  have tp : C2.Tm (fun z => z.1.2) := (Context.Tm.last C0).wk
  have tu : C2.Tm (fun z => z.2) := Context.Tm.last C1
  refine Context.Ar.imp (stackAr xx3 hA3 td.succ tp) ?_
  refine Context.Ar.imp (packet_support_ar xx3 ha3 hA3 td tp hw3 tu) ?_
  apply Context.Ar.all
  have tZ : C2.more.Tm (fun z => z.2) := Context.Tm.last C2
  exact Context.Ar.imp (front_ar td.wk tu.wk tZ)
    (appends_ar E.ar xx3.wk hA3.wk td.wk tp.wk tZ)

/-- Fixed-context arithmetic readability of `TailCase` over varying
`a`, `A`, `w`, `j`, `p`, and `H`. -/
theorem tail_ar {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    [Forest.Readable D] [Gear.Readable J] [TR0.Order.Readable t]
    (E : System D L P)
    {C : Context M} {a A : C.D → Bits M} {w j p H : C.D → Num M}
    (xx : C.V (fun _ => bits X)) (ha : C.V a) (hA : C.V A) (hw : C.Tm w)
    (hj : C.Tm j) (hp : C.Tm p) (hH : C.Tm H) :
    C.Ar (fun z => TailCase D J L P t (a z) (A z) (w z) (j z) (p z) (H z)) := by
  dsimp only [TailCase, Layout]
  let C0 := C.more
  let C1 := C0.more
  apply Context.Ar.all
  have td : C0.Tm (fun z => z.2) := Context.Tm.last C
  refine Context.Ar.imp (Context.Ar.eq hj.wk td.succ) ?_
  apply Context.Ar.all
  have td2 : C1.Tm (fun z => z.1.2) := td.wk
  have tu : C1.Tm (fun z => z.2) := Context.Tm.last C0
  refine Context.Ar.imp
    (packet_support_ar xx.wk.wk ha.wk.wk hA.wk.wk td2 hp.wk.wk hw.wk.wk tu) ?_
  apply Context.Ar.all
  have tZ : C1.more.Tm (fun z => z.2) := Context.Tm.last C1
  exact Context.Ar.imp (tailBox_ar td2.wk tu.wk hH.wk.wk.wk tZ)
    (appends_ar E.ar xx.wk.wk.wk hA.wk.wk.wk td2.wk hp.wk.wk.wk tZ)

/-- Any `Absolute` suffix `H` behind a layout front satisfies `Appends`
whenever `BaseCase` holds. -/
theorem tail_appends {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    [Forest.Readable D] [Gear.Readable J] [TR0.Order.Readable t]
    {a A : Bits M} {d p w u H : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (col : Collar D J h) (bat : Batch D J t)
    (ne : ∀ d f g, D.node d f g ≠ D.nil)
    (jne : ∀ f g, g ≠ D.nil → D.join f g ≠ D.nil)
    (pa : Present a) (pA : Present A)
    (base : BaseCase D J L P t a A w)
    (s : Stack L A (succ d) p)
    (hl : Layout D J L t a A d p w u)
    (hab : Absolute D L P A (succ d) p H) :
    Appends D P A d p (tailBox D J d u H) := by
  have hclosed0 :=
    tail_inductive E vec rst col bat ne (fun _ f g _ _ hg => jne f g hg) pA base
  obtain ⟨C, ⟨c⟩, hX, ha, hA, _, hw, _⟩ :=
    BMSBounds.Ramified.room (X0 := bits X) (X1 := a) (X2 := A) (X3 := a)
      w (zero M) (zero M) ⟨X, rfl⟩ pa pA pa
  let K : Bits M := fun z =>
    ∃ j q G, z = pair (arg j q G) (zero M) ∧ TailCase D J L P t a A w j q G
  have hKar : C.more.Ar (fun x => K x.2) := by
    dsimp only [K]
    let C0 := C.more
    let C1 := C0.more
    let C2 := C1.more
    let C3 := C2.more
    apply Context.Ar.ex
    apply Context.Ar.ex
    apply Context.Ar.ex
    have tz : C3.Tm (fun x => x.1.1.1.2) := (Context.Tm.last C).wk.wk.wk
    have tj : C3.Tm (fun x => x.1.1.2) := (Context.Tm.last C0).wk.wk
    have tq : C3.Tm (fun x => x.1.2) := (Context.Tm.last C1).wk
    have tG : C3.Tm (fun x => x.2) := Context.Tm.last C2
    refine Context.Ar.and
      (Context.Ar.eq tz ((argAr tj tq tG).pair (Context.Tm.zero _))) ?_
    exact tail_ar E hX.wk.wk.wk.wk ha.wk.wk.wk.wk hA.wk.wk.wk.wk
      hw.wk.wk.wk.wk tj tq tG
  obtain ⟨K0, hK0⟩ := Context.line E.model c K hKar
  have pK : Present K := ⟨K0, funext fun z => propext (hK0 z)⟩
  have hread : read K = TailCase D J L P t a A w := by
    funext j q G
    apply propext
    constructor
    · rintro ⟨j', q', G', heq, ht⟩
      obtain ⟨heq', _⟩ := FragmentPairing.injective E.model heq
      obtain ⟨rfl, rfl, rfl⟩ := arg_inj E.model heq'
      exact ht
    · intro ht
      exact ⟨j, q, G, rfl, ht⟩
  have hclosed : InductiveOn D L P A (read K) := by
    rwa [hread]
  have htc := Absolute.test E.laws.maps s hab pK hclosed
  rw [hread] at htc
  exact htc d rfl u hl _ rfl

/-- The run-indexed predicate asserting `BaseCase` at every active state of `r`
over slice `part V r` is `Present`. -/
theorem base_present {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    [Forest.Readable D] [Gear.Readable J] [TR0.Order.Readable t]
    {a V : Bits M} (E : System D L P) (pa : Present a) (pv : Present V)
    (s : Num M) :
    Present (fun r => ∀ w, TR0.Order.At t s r w → BaseCase D J L P t a (part V r) w) := by
  obtain ⟨U, ⟨RU, rfl⟩, hU⟩ := TR0.Order.at_coded E.model t s
  obtain ⟨C, ⟨c⟩, hX, ha, hV, hU_v, _⟩ :=
    BMSBounds.Ramified.room (X0 := bits X) (X1 := a) (X2 := V) (X3 := bits RU)
      (zero M) (zero M) (zero M) ⟨X, rfl⟩ pa pv ⟨RU, rfl⟩
  let Q : Bits M := fun r =>
    ∀ w, TR0.Order.At t s r w → BaseCase D J L P t a (part V r) w
  have hQar : C.more.Ar (fun x => Q x.2) := by
    dsimp only [Q]
    apply Context.Ar.all
    have tr : C.more.more.Tm (fun x => x.1.2) := (Context.Tm.last C).wk
    have tw : C.more.more.Tm (fun x => x.2) := Context.Tm.last C.more
    have hAt : C.more.more.Ar (fun x => TR0.Order.At t s x.1.2 x.2) :=
      (BMSBounds.RelativeChains.graphAr hU_v.wk.wk tr tw).congr fun x => hU x.1.2 x.2
    have hBase : C.more.more.Ar (fun x => BaseCase D J L P t a (part V x.1.2) x.2) :=
      base_ar E hX.wk.wk ha.wk.wk (hV.wk.wk.part tr) tw
    exact Context.Ar.imp hAt hBase
  obtain ⟨Q0, hQ0⟩ := Context.line E.model c Q hQar
  exact ⟨Q0, funext fun r => propext (hQ0 r)⟩

end TR0.LowerBound
