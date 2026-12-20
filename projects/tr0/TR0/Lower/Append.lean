import TR0.Lower.Batch
import TR0.Lower.Stitch

/-!
# Suffixes preserving permissions under horizontal join

Defines `Appends`, the property that joining a suffix `Z` onto any valid forest
`B` accepted by `P A d p` remains accepted, proves its arithmeticity, closure
under `Forest.Copies` (via `Forest.iterate` and `Batch.assoc`), and
introduction from one-step moves (via `Forest.belowRoot_inductive` and
`Forest.Move.right`).

Main results:
- `Appends`: permission-preserving suffix predicate at `(A, d, p, Z)`.
- `Appends.use`: direct elimination yielding `P A d p (D.join B Z)`.
- `appends_ar`: arithmeticity of `Appends` in any `ColumnDescent.Context`.
- `Appends.copies`: closure of `Appends` under `Forest.Copies`.
- `appends_of_moves`: introduction of `Appends` from `Appends` on all moves
  of every admissible shift `D.move e Z`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Present Language Context)
open BMSBounds.Forest
  (Calls CallsAr Ops Readable Stack Along System Move Copies
    iterate belowRoot_inductive)

variable {M : Structure.{0, 0, 0, 0} sig} {h : Nat}

/-- Suffixes `Z` such that joining `Z` onto any valid forest `B` accepted by
`P A d p` remains accepted by `P A d p`. -/
def Appends (D : Ops M) (P : Calls M) (A : Bits M) (d p Z : Num M) : Prop :=
  ∀ B, D.valid (succ d) B → P A d p B → ∀ W, D.join B Z = W → P A d p W

/-- Apply an `Appends` witness directly to a valid accepted prefix `B`. -/
theorem Appends.use {D : Ops M} {P : Calls M} {A : Bits M} {d p Z B : Num M}
    (h : Appends D P A d p Z) (vB : D.valid (succ d) B) (ok : P A d p B) :
    P A d p (D.join B Z) :=
  h B vB ok _ rfl

/-- `Appends` is arithmetic whenever `D` is `Readable` and `P` is `CallsAr`. -/
theorem appends_ar {X : Real M} {D : Ops M} [Readable D] {P : Calls M}
    {C : Context M} {A d p z}
    (pc : CallsAr (bits X) P)
    (x : C.V (fun _ => bits X)) (aa : C.V A)
    (dd : C.Tm d) (pp : C.Tm p) (zz : C.Tm z) :
    C.Ar (fun q => Appends D P (A q) (d q) (p q) (z q)) := by
  dsimp only [Appends]
  apply Context.Ar.all
  have tB : C.more.Tm (fun q => q.2) := Context.Tm.last C
  refine Context.Ar.imp (Readable.valid dd.wk.succ tB) ?_
  refine Context.Ar.imp (pc x.wk aa.wk dd.wk pp.wk tB) ?_
  apply Context.Ar.all
  have tW : C.more.more.Tm (fun q => q.2) := Context.Tm.last C.more
  exact Context.Ar.imp (Readable.join tB.wk zz.wk.wk tW)
    (pc x.wk.wk aa.wk.wk dd.wk.wk pp.wk.wk tW)

/-- Repeating a valid `Appends` suffix via `Forest.Copies` preserves `Appends`. -/
theorem Appends.copies {X : Real M} {D : Ops M} [Readable D] {L : Language (bits X) h}
    {P : Calls M} {J : Gear M} {t : TR0.Order.Tape M}
    {A : Bits M} {d p Z W : Num M}
    (E : System D L P) (bat : Batch D J t) (pa : Present A)
    (vz : D.valid (succ d) Z) (h : Appends D P A d p Z) (run : Copies D Z W) :
    Appends D P A d p W := by
  obtain ⟨r, m, base, last, next⟩ := run
  obtain ⟨A0, rfl⟩ := pa
  obtain ⟨C, ⟨c⟩, cx, cA, cd, cp, cr, cm⟩ := Context.parameters X A0 d p r m
  have induction : ∀ Z', D.atTime r m = Z' → Appends D P (bits A0) d p Z' := by
    refine iterate E.model c (fun k => ∀ Z', D.atTime r k = Z' → Appends D P (bits A0) d p Z')
      ?_ m cm ?_ ?_
    · apply Context.Ar.all
      have tk : C.more.Tm (fun q => q.2) := Context.Tm.last C
      have tZ' : C.more.more.Tm (fun q => q.2) := Context.Tm.last C.more
      exact Context.Ar.imp (Readable.atTime cr.wk.wk tk.wk tZ')
        (appends_ar E.ar cx.wk.wk cA.wk.wk cd.wk.wk cp.wk.wk tZ')
    · intro Z' eq
      rw [← eq, base]
      intro B _ ok W' hW'
      rw [E.laws.hor.right] at hW'
      exact hW' ▸ ok
    · intro k hk prev Z' eq
      have ih := prev _ rfl
      rw [← eq, next k hk]
      intro B vB ok W' hW'
      rw [← bat.assoc] at hW'
      exact hW' ▸ ih.use (E.laws.hor.join vB vz) (h.use vB ok)
  exact induction W last

/-- A nonempty valid suffix `Z` satisfies `Appends` if every one-step move of
every admissible shift `D.move e Z` does. -/
theorem appends_of_moves {X : Real M} {D : Ops M} [Readable D] {L : Language (bits X) h}
    {P : Calls M} {A : Bits M} {d p Z : Num M}
    (E : System D L P) (pa : Present A)
    (s : Stack L A (succ d) p) (vz : D.valid (succ d) Z) (ne : Z ≠ D.nil)
    (hstep : ∀ m q e, Stack L A (succ m) q → Along D A (succ d) p (succ m) q e →
      ∀ Y, Move D L P A (succ m) q (D.move e Z) Y → Appends D P A m q Y) :
    Appends D P A d p Z := by
  intro B vB ok _ rfl
  apply belowRoot_inductive E pa (succ d) p (D.join B Z) s (E.laws.hor.join vB vz) ?_ d rfl
  rintro l q e _ sl along rfl W mv m rfl
  rw [E.laws.maps.join along.1 vB vz] at mv
  have vmB := E.laws.maps.valid along.1 vB
  have vmZ := E.laws.maps.valid along.1 vz
  obtain ⟨Y, step, rfl⟩ := Move.right E vmB vmZ (E.laws.maps.nonempty along.1 vz ne) mv
  exact (hstep m q e sl along Y step).use vmB (permit_weaken E pa s.1 along ok)

end TR0.LowerBound
