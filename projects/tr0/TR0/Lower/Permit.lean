import TR0.Lower.World
import TR0.Lower.Tips

/-!
# Permission constructors and context raising

Provides direct constructors for permissions `P A d p B` from either fill
witnesses (`permit_of_fill`) or one-step move witnesses (`permit_of_moves`)
across arbitrary `Along` extensions and `Boundary` slices, and proves
`raise_context` to lift a boundary `(A, d, p, y, v)` over an intermediate
world `b` owning `y` using `Tips`.

Main results:
- `permit_of_fill`: derives `P A d p B` directly from `W` at every rooted fill.
- `permit_of_moves`: derives `P A d p B` from `W` after every `Move` from a
  rooted fill, via `W.closed`, `Stack.up`, `Slice.liftAlong`, `Along.comp`,
  `maps.node`, and `Fits.rename`.
- `raise_context`: constructs inner and outer boundaries `q, r` with matching
  `Along` map `N.ins d`, inner header fit `N.tall d f`, and transferred
  permissions via `permit_down` and `permit_weaken`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits owns Present Language)
open BMSBounds.Forest (Calls Ops Readable Stack Along System Fits Boundary Move W
  Slice label ltLift ltNext)

variable {M : Structure.{0, 0, 0, 0} sig} {h : Nat}

/-- Introduces `P A d p B` when every boundary extension and fitting header
directly yields `W` for the rooted forest `D.node m f (D.move t B)`. -/
theorem permit_of_fill {X : Real M} {D : Ops M} [Readable D] {L : Language (bits X) h}
    {P : Calls M} {A : Bits M} {d p B : Num M}
    (E : System D L P) (pa : Present A) (s : Stack L A (succ d) p) (_vb : D.valid (succ d) B)
    (hmv : ∀ m q t y v f, Boundary L A m q y v →
      Along D A (succ d) p (succ m) q t → Fits D L y m v f A →
      W D L P A y m v (D.node m f (D.move t B))) :
    P A d p B := by
  apply (E.sol A pa s.1 d p B).mpr
  rintro m q t _ sq ext rfl v sl f fit _ rfl
  exact hmv m q t (label A (succ m) q m) v f ⟨sq, rfl, sl⟩ ext fit

/-- Introduces `P A d p B` when every boundary extension, fitting header, and
one-step `Move` out of `D.node m f (D.move t B)` yields `W`. -/
theorem permit_of_moves {X : Real M} {D : Ops M} [Readable D] {L : Language (bits X) h}
    {P : Calls M} {A : Bits M} {d p B : Num M}
    (E : System D L P) (pa : Present A) (s : Stack L A (succ d) p) (vb : D.valid (succ d) B)
    (hmv : ∀ m q t y v f z, Boundary L A m q y v →
      Along D A (succ d) p (succ m) q t → Fits D L y m v f A →
      Move D L P y m v (D.node m f (D.move t B)) z → W D L P A y m v z) :
    P A d p B := by
  have hm := E.model
  have maps := E.laws.maps
  apply (E.sol A pa s.1 d p B).mpr
  rintro m q t _ sq ext rfl v sl f fit _ rfl
  let y := label A (succ m) q m
  have c : Boundary L A m q y v := ⟨sq, rfl, sl⟩
  have ay : owns A y := c.inside hm
  have py : Present y := pa.project hm ay
  have vtb : D.valid (succ m) (D.move t B) := maps.valid ext.1 vb
  apply W.closed E A y m v (D.node m f (D.move t B)) (c.small hm) (E.laws.hor.node vtb)
  rintro m' q' t' _ sq' ext' rfl z mv
  obtain ⟨w, sw, tip, cut, agree⟩ := sq'.up hm py pa c.big.1 ay
  have c' : Boundary L A m' w y q' := ⟨sw, tip, cut⟩
  have large : Along D A (succ m) q (succ m') w t' :=
    c.cut.liftAlong hm c.tip agree ext' maps
  obtain ⟨r, comp, move⟩ := Along.comp maps ext large
  obtain ⟨e, change, edges⟩ := maps.node ext'.1 fit.scoped vtb
  rw [change, ← move B] at mv
  exact hmv m' w r y q' e z c' comp (Fits.rename E fit ext' edges) mv

/-- Raises a boundary `c : Boundary L A d p y v` across an intermediate world
`b` owned by `A` and owning `y`, producing nested boundaries `q, r`, the
insertion alignment `N.ins d`, the tall header fit `N.tall d f`, and the
descended/weakened permissions. -/
theorem raise_context {X : Real M} {D : Ops M} [Readable D] {L : Language (bits X) h}
    {P : Calls M} {J : Gear M} {N : Nest M} {Ω : RelativeChains.Domain M}
    {A b y : Bits M} {d p v f B : Num M}
    (E : System D L P) (wa : World L Ω A) (wb : World L Ω b)
    (ab : owns A b) (by' : owns b y) (c : Boundary L A d p y v)
    (fit : Fits D L y d v f A) (ok : P A d p B) (tip : Tips D J N h) :
    ∃ q r, Boundary L b d q y v ∧ Boundary L A (succ d) r b q ∧
      Along D A (succ d) p (succ (succ d)) r (N.ins d) ∧
      Fits D L b (succ d) q (N.tall d f) A ∧
      P b d q B ∧ P A (succ d) r (D.move (N.ins d) B) := by
  have hm := E.model
  have py : Present y := wb.present.project hm by'
  obtain ⟨q, sq, tip_q, sl_q, agree_q⟩ := (c.small hm).up hm py wb.present wb.good by'
  have cb : Boundary L b d q y v := ⟨sq, tip_q, sl_q⟩
  obtain ⟨r, sr, tip_r, sl_r, agree_r⟩ := sq.up hm wb.present wa.present wa.good ab
  have cr : Boundary L A (succ d) r b q := ⟨sr, tip_r, sl_r⟩
  obtain ⟨hemb, hfix⟩ := tip.ins d
  have along : Along D A (succ d) p (succ (succ d)) r (N.ins d) := by
    refine ⟨hemb, fun i hi j hij => ?_⟩
    have hji : j = i := hij.symm.trans (hfix i hi)
    rw [hji, c.same hm hi, ← agree_q i hi, ← agree_r i (ltLift hm hi)]
  have fit_b : Fits D L b (succ d) q (N.tall d f) A := by
    intro k i hedge
    obtain ⟨hk, hi⟩ := tip.tall d f fit.scoped k i hedge
    rw [hi]
    refine ⟨ltNext hm d, ?_⟩
    rw [Forest.label_top]
    exact World.link wb wa ab hk
  exact ⟨q, r, cb, cr, along, fit_b,
    permit_down E wa wb ab c cb ok,
    permit_weaken E wa.present wa.good along ok⟩

end TR0.LowerBound
