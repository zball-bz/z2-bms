import TR0.Lower.Absolute
import TR0.Order.Cascade

/-!
# One-step routing graph for `Absolute` and its stack cascade

Turns the weakening-and-move step relation of `Absolute` into an arithmetic
binary graph `route`, proves it is coded in `M`, derives internal reachability
from `Absolute` by arithmetic comprehension, and combines with `TR0.Order.Cascade`
to expose both codedness and internal reachability on finite-word stacks.

Main results:
- `route`: one-step weakening-and-move relation on packed `(d, p, f)` arguments.
- `route_coded`: `route D L P a` is coded whenever `D` is readable, `P` is
  arithmetic, and `a` is present.
- `reached_of_absolute`: `Absolute D L P a d p f` implies internal reachability
  of `arg d p f` along `route D L P a`.
- `route_cascade`: codedness and internal reachability for
  `TR0.Order.Cascade t (route D L P a)` at seed `t.push t.nil (arg d p f)`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair zero)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Present Language Context)
open BMSBounds.Forest
  (Calls CallsAr Ops Readable Stack Along Maps Move InductiveOn read arg argAr arg_inj
    moveAr stackAr alongAr)
open BMSBounds.RelativeChains (Graph)

variable {M : Structure.{0, 0, 0, 0} sig} {n h : Nat}

/-- One-step weakening-and-move relation on packed forest arguments `arg d p f`. -/
def route {X : Real M} (D : Ops M) (L : Language (bits X) h) (P : Calls M) (a : Bits M)
    (x y : Num M) : Prop :=
  ∃ d p f m q t g z,
    x = arg d p f ∧ y = arg m q z ∧ Stack L a m q ∧ Along D a d p m q t ∧
    D.move t f = g ∧ Move D L P a m q g z

/-- The routing graph `route D L P a` is coded in `M` when `D` is readable,
`P` is arithmetic over `bits X`, and `a` is present. -/
theorem route_coded {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {a : Bits M} [Readable D]
    (hm : Theory.Models M (BMSBounds.theory n))
    (pc : CallsAr (bits X) P)
    (pa : Present a) :
    TR0.Order.Coded (route D L P a) := by
  obtain ⟨A, rfl⟩ := pa
  obtain ⟨C, ⟨w⟩, hX, hA, _⟩ := Context.parameters X A (zero M) (zero M) (zero M) (zero M)
  refine TR0.Order.coded_of_ar hm w (route D L P (bits A)) ?_
  unfold route
  let C0 := C.more.more.more
  let C1 := C0.more
  let C2 := C1.more
  let C3 := C2.more
  let C4 := C3.more
  let C5 := C4.more
  let C6 := C5.more
  let C7 := C6.more
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  apply Context.Ar.ex
  have tx : C7.more.Tm (fun v => v.1.1.1.1.1.1.1.1.1.2) :=
    (Context.Tm.last C.more).wk.wk.wk.wk.wk.wk.wk.wk.wk
  have ty : C7.more.Tm (fun v => v.1.1.1.1.1.1.1.1.2) :=
    (Context.Tm.last C.more.more).wk.wk.wk.wk.wk.wk.wk.wk
  have td : C7.more.Tm (fun v => v.1.1.1.1.1.1.1.2) :=
    (Context.Tm.last C0).wk.wk.wk.wk.wk.wk.wk
  have tp : C7.more.Tm (fun v => v.1.1.1.1.1.1.2) :=
    (Context.Tm.last C1).wk.wk.wk.wk.wk.wk
  have tf : C7.more.Tm (fun v => v.1.1.1.1.1.2) :=
    (Context.Tm.last C2).wk.wk.wk.wk.wk
  have tm : C7.more.Tm (fun v => v.1.1.1.1.2) :=
    (Context.Tm.last C3).wk.wk.wk.wk
  have tq : C7.more.Tm (fun v => v.1.1.1.2) :=
    (Context.Tm.last C4).wk.wk.wk
  have tt : C7.more.Tm (fun v => v.1.1.2) :=
    (Context.Tm.last C5).wk.wk
  have tg : C7.more.Tm (fun v => v.1.2) :=
    (Context.Tm.last C6).wk
  have tz : C7.more.Tm (fun v => v.2) :=
    Context.Tm.last C7
  have hX' : C7.more.V (fun _ => bits X) := hX.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk
  have hA' : C7.more.V (fun _ => bits A) := hA.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk.wk
  exact
    Context.Ar.and (Context.Ar.eq tx (argAr td tp tf))
      (Context.Ar.and (Context.Ar.eq ty (argAr tm tq tz))
        (Context.Ar.and (stackAr hX' hA' tm tq)
          (Context.Ar.and (alongAr hA' td tp tm tq tt)
            (Context.Ar.and (Readable.move tt tf tg)
              (moveAr (D := D) (L := L) (B := fun _ _ => P) (BMSBounds.Forest.CallsAr.openAr (P := P) pc) hX' (Context.Tm.zero _) hX' hA' tm tq tg tz)))))

/-- `Absolute` yields internal reachability along `route` by realizing the
pulled-back family `read K d p f ↔ S (arg d p f)` via arithmetic comprehension. -/
theorem reached_of_absolute {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {a : Bits M} {d p f : Num M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (maps : Maps D h)
    (sa : Stack L a d p)
    (abs : Absolute D L P a d p f) :
    TR0.Order.Reached (route D L P a) (arg d p f) := by
  intro S hS hprog
  obtain ⟨R, hR⟩ := hS
  obtain ⟨C, ⟨w⟩, hRV, _⟩ := Context.parameters R R (zero M) (zero M) (zero M) (zero M)
  let K : Bits M := fun z => ∃ x, z = pair x (zero M) ∧ S x
  have hKar : C.more.Ar (fun v => K v.2) := by
    apply Context.Ar.ex
    have tz : C.more.more.Tm (fun v => v.1.2) := (Context.Tm.last C).wk
    have tx : C.more.more.Tm (fun v => v.2) := Context.Tm.last C.more
    have hSx : C.more.more.Ar (fun v => S v.2) :=
      (hRV.wk.wk.read tx).congr fun v => by rw [hR]
    exact Context.Ar.and (Context.Ar.eq tz (tx.pair (Context.Tm.zero _))) hSx
  obtain ⟨K0, hK0⟩ := Context.line hm w K hKar
  have hKP : Present K := ⟨K0, funext fun z => propext (hK0 z)⟩
  have hread : ∀ d' p' f', read K d' p' f' ↔ S (arg d' p' f') := by
    intro d' p' f'
    constructor
    · rintro ⟨x, heq, hSx⟩
      obtain ⟨rfl, _⟩ := FragmentPairing.injective hm heq
      exact hSx
    · intro hSa
      exact ⟨arg d' p' f', rfl, hSa⟩
  have hclosed : InductiveOn D L P a (read K) := by
    intro d' p' f' _ _ hready
    refine (hread d' p' f').mpr (hprog (arg d' p' f') ?_)
    rintro y ⟨d₀, p₀, f₀, m, q, t, g, z, hx, rfl, sm, along, hmv, hstep⟩
    obtain ⟨rfl, rfl, rfl⟩ := arg_inj hm hx
    exact (hread m q z).mp (hready m q t g sm along hmv z hstep)
  exact (hread d p f).mp (Absolute.test maps sa abs hKP hclosed)

/-- The stack cascade over `route D L P a` is coded and internally reaches the
singleton seed `t.push t.nil (arg d p f)` whenever `Absolute D L P a d p f` holds. -/
theorem route_cascade {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {a : Bits M} {d p f : Num M} {t : TR0.Order.Tape M}
    [Readable D] [TR0.Order.Readable t]
    (hm : Theory.Models M (BMSBounds.theory n))
    (pc : CallsAr (bits X) P)
    (pa : Present a)
    (tr : TR0.Order.Tree t)
    (maps : Maps D h)
    (sa : Stack L a d p)
    (abs : Absolute D L P a d p f) :
    TR0.Order.Coded (TR0.Order.Cascade t (route D L P a)) ∧
      TR0.Order.Reached (TR0.Order.Cascade t (route D L P a)) (t.push t.nil (arg d p f)) :=
  ⟨TR0.Order.cascade_coded hm t (route_coded hm pc pa),
   TR0.Order.reached_cascade hm tr (reached_of_absolute hm maps sa abs)⟩

end TR0.LowerBound
