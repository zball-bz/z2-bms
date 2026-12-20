import TR0.Lower.Absolute
import Forest.Root

/-!
# Stitching an `Absolute` forest after a permitted prefix

Proves that prepending a valid forest `B` accepted by `P a d p` to an
`Absolute` suffix `H` at depth `succ d` yields `P a d p (D.join B H)`.
The proof reuses `Forest.belowRoot_inductive` and `Forest.Move.right`
directly via the inductive family `Stitch`, with no new diagonal argument.

Main results:
- `permit_weaken`: weakening of `P a d p B` along `Along D a (succ d) p (succ m) q t`.
- `Stitch`: family of suffixes that preserve `P` when joined after any valid permitted prefix.
- `stitch_inductive`: `InductiveOn D L P a (Stitch D P a)`.
- `stitch`: `P a d p (D.join B H)` from `P a d p B` and `Absolute D L P a (succ d) p H`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Present Language Context)
open BMSBounds.Forest
  (Calls CallsAr Ops Readable Stack Along InductiveOn System Move
    read arg argAr arg_inj belowRoot_inductive)

variable {M : Structure.{0, 0, 0, 0} sig} {h : Nat}

/-- A permission `P a d p B` weakens along any admissible map of
`(succ d, p)` to `(succ m, q)` preserving the anchor `a`. -/
theorem permit_weaken {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {a : Bits M} {d p m q t B : Num M}
    (E : System D L P) (pa : Present a) (ga : L.good a)
    (along : Along D a (succ d) p (succ m) q t) (ok : P a d p B) :
    P a m q (D.move t B) := by
  have body := (E.sol a pa ga d p B).mp ok
  apply (E.sol a pa ga m q (D.move t B)).mpr
  rintro l r b _ sl ext rfl v cut e fit z rfl
  obtain ⟨j, comp, move⟩ := Along.comp E.laws.maps along ext
  exact body l r j _ sl comp (move B) v cut e fit _ rfl

/-- Suffixes `H` at depth `j` such that joining `H` after any valid forest `B`
permitted at `a, d, p` (with `j = succ d`) remains permitted. -/
def Stitch (D : Ops M) (P : Calls M) (a : Bits M) : BMSBounds.Forest.Family M :=
  fun j p H => ∀ d, j = succ d → ∀ B, D.valid j B → P a d p B →
    ∀ z, D.join B H = z → P a d p z

/-- `Stitch D P a` is inductive on `a`, by reducing nonempty suffixes to
`Forest.belowRoot_inductive` on `D.join B H` and splitting moves with `Move.right`. -/
theorem stitch_inductive {X : Real M} {D : Ops M} [Readable D] {L : Language (bits X) h}
    {P : Calls M} {a : Bits M}
    (E : System D L P) (pa : Present a) :
    InductiveOn D L P a (Stitch D P a) := by
  rintro j p H s vH ready d rfl B vB ok _ rfl
  by_cases emp : H = D.nil
  · rw [emp, E.laws.hor.right]
    exact ok
  apply belowRoot_inductive E pa (succ d) p (D.join B H) s (E.laws.hor.join vB vH) ?_ d rfl
  rintro l q t _ sl along rfl z mv m rfl
  rw [E.laws.maps.join along.1 vB vH] at mv
  have vmB := E.laws.maps.valid along.1 vB
  have vmH := E.laws.maps.valid along.1 vH
  obtain ⟨y, step, rfl⟩ := Move.right E vmB vmH (E.laws.maps.nonempty along.1 vH emp) mv
  exact ready (succ m) q t (D.move t H) sl along rfl y step m rfl (D.move t B) vmB
    (permit_weaken E pa s.1 along ok) _ rfl

/-- Joining a valid permitted prefix `B` with an `Absolute` suffix `H` at
depth `succ d` preserves permission `P a d p`. -/
theorem stitch {X : Real M} {D : Ops M} [Readable D] {L : Language (bits X) h}
    {P : Calls M} {a : Bits M} {d p B H : Num M}
    (E : System D L P) (pa : Present a)
    (s : Stack L a (succ d) p) (v : D.valid (succ d) B) (ok : P a d p B)
    (hab : Absolute D L P a (succ d) p H) :
    P a d p (D.join B H) := by
  have hclosed0 := stitch_inductive E pa
  obtain ⟨A, rfl⟩ := pa
  obtain ⟨C, ⟨w⟩, hX, hA, _⟩ := Context.parameters X A (zero M) (zero M) (zero M) (zero M)
  let K : Bits M := fun u => ∃ j q G, u = pair (arg j q G) (zero M) ∧ Stitch D P (bits A) j q G
  have hKar : C.more.Ar (fun x => K x.2) := by
    have pc : CallsAr (bits X) P := E.ar
    unfold CallsAr at pc
    dsimp only [K, Stitch]
    apply Context.Ar.ex
    apply Context.Ar.ex
    apply Context.Ar.ex
    let C3 := C.more.more.more.more
    have tu : C3.Tm (fun x => x.1.1.1.2) := (Context.Tm.last C).wk.wk.wk
    have tj : C3.Tm (fun x => x.1.1.2) := (Context.Tm.last C.more).wk.wk
    have tq : C3.Tm (fun x => x.1.2) := (Context.Tm.last C.more.more).wk
    have tG : C3.Tm (fun x => x.2) := Context.Tm.last C.more.more.more
    refine Context.Ar.and (Context.Ar.eq tu ((argAr tj tq tG).pair (Context.Tm.zero _))) ?_
    apply Context.Ar.all
    have tj1 := tj.wk
    have tq1 := tq.wk
    have tG1 := tG.wk
    have td : C3.more.Tm (fun x => x.2) := Context.Tm.last C3
    refine Context.Ar.imp (Context.Ar.eq tj1 td.succ) ?_
    apply Context.Ar.all
    have tj2 := tj1.wk
    have tq2 := tq1.wk
    have tG2 := tG1.wk
    have td2 := td.wk
    have tB : C3.more.more.Tm (fun x => x.2) := Context.Tm.last C3.more
    have hX2 := hX.wk.wk.wk.wk.wk.wk
    have hA2 := hA.wk.wk.wk.wk.wk.wk
    refine Context.Ar.imp (Readable.valid tj2 tB) ?_
    refine Context.Ar.imp (pc hX2 hA2 td2 tq2 tB) ?_
    apply Context.Ar.all
    have tq3 := tq2.wk
    have tG3 := tG2.wk
    have td3 := td2.wk
    have tB3 := tB.wk
    have tz : C3.more.more.more.Tm (fun x => x.2) := Context.Tm.last C3.more.more
    have hX3 := hX2.wk
    have hA3 := hA2.wk
    exact Context.Ar.imp (Readable.join tB3 tG3 tz) (pc hX3 hA3 td3 tq3 tz)
  obtain ⟨K0, hK0⟩ := Context.line E.model w K hKar
  have pK : Present K := ⟨K0, funext fun u => propext (hK0 u)⟩
  have hread : read K = Stitch D P (bits A) := by
    funext j q G
    apply propext
    constructor
    · rintro ⟨j', q', G', heq, hs⟩
      obtain ⟨heq', _⟩ := FragmentPairing.injective E.model heq
      obtain ⟨rfl, rfl, rfl⟩ := arg_inj E.model heq'
      exact hs
    · intro hs
      exact ⟨j, q, G, rfl, hs⟩
  have hclosed : InductiveOn D L P (bits A) (read K) := by
    rwa [hread]
  have hst := Absolute.test E.laws.maps s hab pK hclosed
  rw [hread] at hst
  exact hst d rfl B v ok _ rfl

end TR0.LowerBound
