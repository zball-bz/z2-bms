import TR0.Lower.Descent
import TR0.Lower.Supply
import TR0.Lower.Safe
import Forest.Seed

/-!
# Main lower-bound lemma, stem safety for all `r`, and root closure

Combines `descent_root`, `route_cascade`, `Supply`, and `Safe` to prove the
step preservation lemma `main_lemma : Safe … r → Adds … r`, closes `safe_all`
for every external `r : Nat` via `safe_zero` and `safe_succ`, and derives
`root_closed` by testing `Forest.base (bits X)` against the filled root over
`supply.dummy`, following upstream `BMSBounds.Forest.run` (`Forest/Seed.lean`).
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present Language Context)
open BMSBounds.Forest (Calls Ops Stack System Fits Boundary Scoped Named W collect base)

variable {M : BMSBounds.Forest.Uniform.Model} {h : Nat}

/-- If `stem D J r` is safe at every world, adding one boosted bud over a valid
`Absolute` forest preserves `Absolute` under any fitting root header. -/
theorem main_lemma {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {X : Real M} {L : Language (bits X) h} {P : Calls M} {Ω : RelativeChains.Domain M}
    {r : Nat} [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h) (supply : Supply D L P t Ω)
    (safe : Safe D J L P Ω r) :
    Adds D J L P Ω r := by
  intro A y d v f G wa ay sy fit vg abs
  have py : Present y := wa.present.project E.model ay
  obtain ⟨V, tw⟩ := supply.provide y (wa.inside ay) py d v G sy vg abs
  obtain ⟨hc, hr⟩ := route_cascade E.model E.ar py kit.tr E.laws.maps sy abs
  have hb : BaseCase D J L P t y (part V t.nil) (startAt t d v G) :=
    descent_root E kit py hc hr tw
  let b : Bits M := part V t.nil
  have wb : World L Ω b := tw.world (TR0.Order.run_nil kit.tr) TR0.Order.at_nil
  have by' : owns b y := tw.param (TR0.Order.run_nil kit.tr) TR0.Order.at_nil
  obtain ⟨q, sq, tip, cut, _⟩ := sy.up E.model py wb.present wb.good by'
  let cb : Boundary L b d q y v := ⟨sq, tip, cut⟩
  have ok : P b d q (stem D J r d) := safe b wb d q cb.big
  have hsup : Support D J L y b d q (Forest.arg d v G)
      (J.boost d (succ (succ (succ d))) G) :=
    Support.initial E.model E.laws.maps cb vg
  have hl : Layout D J L t y b d q (startAt t d v G)
      (t.push t.nil (J.boost d (succ (succ (succ d))) G)) :=
    Packet.push E.model kit.vec (Packet.nil E.model kit.vec) hsup
  have happ : Appends D P b d q (bud D J d (J.boost d (succ (succ (succ d))) G)) := by
    rw [← front_single kit.vec kit.bat d (J.boost d (succ (succ (succ d))) G)]
    exact hb d q _ cb.big hl _ rfl
  have ok' : P b d q
      (D.join (stem D J r d) (bud D J d (J.boost d (succ (succ (succ d))) G))) :=
    happ.use (stem_valid kit r) ok
  have fit_b : Fits D L y d v f b := World.fits E.model wa wb sy by' fit
  exact (absolute_iff E.model E.ar wb.rich by').mpr (cb.fill E wb.present fit_b ok')

/-- Every finite stem `stem D J r` is safe, by external induction on `r`. -/
theorem safe_all {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {X : Real M} {L : Language (bits X) h} {P : Calls M} {Ω : RelativeChains.Domain M}
    [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h) (supply : Supply D L P t Ω) (r : Nat) :
    Safe D J L P Ω r := by
  induction r with
  | zero => exact safe_zero E
  | succ r ih => exact safe_succ E kit (main_lemma E kit supply ih)

/-- Any `bits X`-closed predicate holds on `D.node (zero M) f (stem D J r (zero M))`
for any scoped root header `f`. Adapts the `W.test` step on `Forest.base (bits X)`
from upstream `BMSBounds.Forest.run` (`Forest/Seed.lean`). -/
theorem root_closed {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {X : Real M} {L : Language (bits X) h} {P : Calls M} {Ω : RelativeChains.Domain M}
    [Forest.Readable D] [Gear.Readable J] [Nest.Readable N] [TR0.Order.Readable t]
    (E : System D L P) (kit : Kit D J N t h) (supply : Supply D L P t Ω)
    (r : Nat) {f : Num M} (sc : Scoped D h (zero M) f)
    (closed : ∀ g, (∀ z, D.step (zero M) g z → bits X z) → bits X g) :
    bits X (D.node (zero M) f (stem D J r (zero M))) := by
  obtain ⟨A, a, wa, ga, haa⟩ := supply.dummy
  have pa : Present a := wa.present.project E.model haa
  have sa : Stack L a (zero M) (zero M) := by
    refine ⟨ga, fun i l => (FiniteLabels.below_zero E.model i l).elim, ?_⟩
    intro j j0 i ij
    rcases (FiniteLabels.below_succ E.model ..).mp j0 with w | rfl
    · exact (FiniteLabels.below_zero E.model _ w).elim
    · exact (FiniteLabels.below_zero E.model _ ij).elim
  obtain ⟨q, sq, tip, cut, _⟩ := sa.up E.model pa wa.present wa.good haa
  let cb : Boundary L A (zero M) q a (zero M) := ⟨sq, tip, cut⟩
  have ok : P A (zero M) q (stem D J r (zero M)) :=
    safe_all E kit supply r A wa (zero M) q cb.big
  have fit : Fits D L a (zero M) (zero M) f A :=
    fun k i edge => (FiniteLabels.below_zero E.model i (sc k i edge).2).elim
  have hw : W D L P A a (zero M) (zero M) (D.node (zero M) f (stem D J r (zero M))) :=
    cb.fill E wa.present fit ok
  have ax : owns A (bits X) := L.contains wa.good
  have name : Named A (base (bits X)) := by
    apply collect E.model wa.present (E.knows wa.good) _ _ ax ax (fun a _ => base a)
    intro C a' y' d' p' f' _ v _ i _ k
    exact (Context.Ar.eq i (Context.Tm.zero _)).imp (v.atTm k)
  refine W.test E sa hw name ?_ rfl
  rintro _ p' g st _ ready rfl
  apply closed g
  intro z step
  obtain ⟨e, along, fixed⟩ := Forest.Along.refl E.laws.maps a (zero M) p'
  exact ready _ _ _ g st along (fixed g) z (.inl step) rfl

#print axioms main_lemma
#print axioms safe_all
#print axioms root_closed

end TR0.LowerBound
