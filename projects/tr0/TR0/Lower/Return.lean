import TR0.Lower.TailAr
import TR0.Lower.Permit
import TR0.Lower.Tower

/-!
# Return step from smaller semantic worlds

Packages the induction hypothesis that every column owned by `A` sits inside an
owned semantic world satisfying `BaseCase` (`Smaller`), proves that this lets
any layout front be appended before filling a boundary (`smaller_fill`), derives
`BaseCase` on `A` itself (`base_of_smaller`), and constructs `Smaller` on a
`Tower` node from the Kleene-Brouwer induction hypothesis (`Tower.smaller`).

Main results:
- `Smaller`: every set owned by `A` is owned by an owned `World` satisfying
  `BaseCase D J L P t a b w`.
- `smaller_fill`: fills a boundary `c : Boundary L A d p y v` over
  `D.join B (front D J d u)` from `Smaller`.
- `base_of_smaller`: lifts `Smaller` on `A` to `BaseCase D J L P t a A w`.
- `Tower.smaller`: obtains `Smaller` at a live tower run `i` from `BaseCase`
  on strictly `KB`-smaller live runs via `Tower.child`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present Language)
open BMSBounds.Forest (Calls Ops Readable Stack Along System Fits Boundary W)
open BMSBounds.RelativeChains (Graph Domain)
open TR0.Order (Tape Run At KB)

variable {M : Structure.{0, 0, 0, 0} sig} {h : Nat}

/-- Every column owned by `A` belongs to an owned semantic world `b` on which
`BaseCase` holds for `(a, b, w)`. -/
def Smaller (D : Ops M) (J : Gear M) {X : Real M} (L : Language (bits X) h)
    (P : Calls M) (t : Tape M) (Ω : Domain M) (a A : Bits M) (w : Num M) : Prop :=
  ∀ y, owns A y → ∃ b, World L Ω b ∧ owns A b ∧ owns b y ∧ BaseCase D J L P t a b w

/-- Fills a boundary `c` over `D.join B (front D J d u)` by descending to a
smaller owned world satisfying `BaseCase` and transferring `W` back to `A`. -/
theorem smaller_fill {X : Real M} {D : Ops M} [Readable D] {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : Tape M}
    {Ω : Domain M} {a A y : Bits M} {d p v f B w u : Num M}
    (E : System D L P)
    (wa : World L Ω A)
    (sm : Smaller D J L P t Ω a A w)
    (c : Boundary L A d p y v)
    (fit : Fits D L y d v f A)
    (vb : D.valid (succ d) B)
    (ok : P A d p B)
    (hl : Layout D J L t a A d p w u) :
    W D L P A y d v (D.node d f (D.join B (front D J d u))) := by
  have hm := E.model
  have ay : owns A y := c.inside hm
  obtain ⟨b, wb, ab, by', base⟩ := sm y ay
  have py : Present y := wb.present.project hm by'
  obtain ⟨q, sq, tip_q, sl_q, _⟩ := (c.small hm).up hm py wb.present wb.good by'
  have cb : Boundary L b d q y v := ⟨sq, tip_q, sl_q⟩
  have fit_b : Fits D L y d v f b := World.fits hm wa wb (c.small hm) by' fit
  have hl_b : Layout D J L t a b d q w u :=
    Layout.rebase E hl fun i hi => (c.same hm hi).trans (cb.same hm hi).symm
  have ok_b : P b d q B := permit_down E wa wb ab c cb ok
  have ok_join : P b d q (D.join B (front D J d u)) :=
    (base d q u sq hl_b _ rfl).use vb ok_b
  have hw_b : W D L P b y d v (D.node d f (D.join B (front D J d u))) :=
    cb.fill E wb.present fit_b ok_join
  exact (transfer_W hm E.ar wa.rich wb.rich ay by').mpr hw_b

/-- Lifts `Smaller` on a world `A` to `BaseCase` on `A`. -/
theorem base_of_smaller {X : Real M} {D : Ops M} [Readable D] {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : Tape M}
    {Ω : Domain M} {a A : Bits M} {w : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (wa : World L Ω A) (sm : Smaller D J L P t Ω a A w) :
    BaseCase D J L P t a A w := by
  rintro d p u s hl _ rfl B vB ok _ rfl
  have vf : D.valid (succ d) (front D J d u) := Layout.front_valid E vec rst hl
  apply permit_of_fill E wa.present s (E.laws.hor.join vB vf)
  rintro m q e y v f c along fit
  obtain ⟨u', hl', hstrip⟩ := Layout.weaken E vec rst hl along
  rw [E.laws.maps.join along.1 vB vf, front_move rst along.1 hstrip]
  exact smaller_fill E wa sm c fit
    (E.laws.maps.valid along.1 vB)
    (permit_weaken E wa.present wa.good along ok)
    hl'

/-- Derives `Smaller` at a live tower node `(i, x)` and successor state `w`
from `BaseCase` on all strictly `KB`-smaller live runs via `Tower.child`. -/
theorem Tower.smaller {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : Tape M}
    {Ω : Domain M} {a V : Bits M} {G : Graph M} {s i x w : Num M}
    (tw : Tower L Ω a t G s V)
    (hi : Run t G s i) (hx : At t s i x) (hw : G x w)
    (ih : ∀ j, Run t G s j → KB t j i → ∀ z, At t s j z → BaseCase D J L P t a (part V j) z) :
    Smaller D J L P t Ω a (part V i) w := by
  intro y hy
  obtain ⟨j, hj, hz, hlt, hij, hjy⟩ := tw.child hi hx hy hw
  exact ⟨part V j, tw.world hj hz, hij, hjy, ih j hj hlt w hz⟩

end TR0.LowerBound
