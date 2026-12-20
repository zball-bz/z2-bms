import TR0.Lower.Stitch
import Ramified.Witnesses
import RelativeChains.Finite

/-!
# Semantic worlds and downward transfer of permissions

Packages the semantic invariants of a coded `Rich` model `a` sitting inside an
ambient domain `A` (with correct relative tests up to level `h`), derives
`World` from `Ramified.Saturates`, links nested worlds via `Language.link`,
transports `Forest.Fits` between worlds, and proves `permit_down`: permissions
`P a d p F` descend from a larger world `a` to a smaller world `b` owned by `a`
across matching boundaries over a common tip `y`.

Main results:
- `World`: semantic invariant packaging `Present`, `L.good`, `Rich`, inclusion
  in `A`, and test agreement with `Ramified.probe`.
- `world_of_saturates`: constructs a `World` for `RelativeChains.language` from
  `Ramified.Saturates`.
- `World.link`: nested worlds satisfy `L.link k a b` for all `k < h`.
- `World.fits`: transports `Fits D L y d v f a` to `Fits D L y d v f b`.
- `permit_down`: transfers `P a d p F` down to `P b d q F` when `owns a b`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below succ)
open FormalEndpoint (number)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present Language)
open BMSBounds.Forest (Calls Ops Readable Stack Along System Fits Boundary W label succLt)
open BMSBounds.Ramified (Rich Saturates probe goodCode)

variable {M : Structure.{0, 0, 0, 0} sig} {h : Nat}

/-- Semantic world: a `Present`, `L.good` code `a` whose owned columns form a
`Rich` subdomain of `A` on which `L.test` agrees with `Ramified.probe` up to
level `h`. -/
structure World {X : Real M} (L : Language (bits X) h)
    (A : RelativeChains.Domain M) (a : Bits M) : Prop where
  present : Present a
  good : L.good a
  rich : Rich (bits X) (owns a)
  inside : ∀ {Y}, owns a Y → A Y
  correct : ∀ k, below k (number M h) → ∀ e Y, owns a Y →
    (L.test k e Y a ↔ probe (bits X) A h k e Y)

/-- A saturated code inside a `Rich` domain `A` containing `bits X` forms a
`World` for `RelativeChains.language`. -/
theorem world_of_saturates {n : Nat} {X : Real M} {A : RelativeChains.Domain M} {s : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (ps : Present s) (cl : Rich (bits X) A) (base : owns s (bits X))
    (sat : Saturates (bits X) h (owns s) A) :
    World (RelativeChains.language hm X h) A s := by
  obtain ⟨elig, corr⟩ := goodCode hm sat cl base
  exact {
    present := ps
    good := elig
    rich := sat.rich hm cl base
    inside := sat.1
    correct := fun k hk e Y ⟨y, hy⟩ => hy ▸ corr k hk e y
  }

/-- Any two worlds for the same ambient domain `A` with `owns b a` satisfy
`L.link k a b` for every `k < h`. -/
theorem World.link {X : Real M} {L : Language (bits X) h} {A : RelativeChains.Domain M}
    {a b : Bits M} {k : Num M}
    (wa : World L A a) (wb : World L A b) (ba : owns b a)
    (hk : below k (number M h)) :
    L.link k a b :=
  ⟨hk, ba, fun e i ht =>
    (wa.correct k hk e (part a i) ⟨i, rfl⟩).mpr
      ((wb.correct k hk e (part a i) (L.project wb.good ba i)).mp ht)⟩

/-- Transports a header-fit condition `Fits D L y d v f a` to another world `b`
owning `y` over the same ambient domain `A`. -/
theorem World.fits {n : Nat} {X : Real M} {D : Ops M} {L : Language (bits X) h}
    {A : RelativeChains.Domain M} {a b y : Bits M} {d v f : Num M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (wa : World L A a) (wb : World L A b)
    (sy : Stack L y d v) (by' : owns b y) (fit : Fits D L y d v f a) :
    Fits D L y d v f b := by
  intro k i edge
  obtain ⟨hi, hk, ha_lbl, hlink⟩ := fit k i edge
  have hb_lbl : owns b (label y d v (succ i)) :=
    sy.under hm wb.good by' ((succLt hm).mpr hi)
  refine ⟨hi, hk, hb_lbl, fun e j ht => ?_⟩
  exact hlink e j <|
    (wa.correct k hk e (part (label y d v (succ i)) j) (L.project wa.good ha_lbl j)).mpr
      ((wb.correct k hk e (part (label y d v (succ i)) j) (L.project wb.good hb_lbl j)).mp ht)

/-- Downward transfer of permissions from a larger world `a` to a smaller world
`b` owned by `a` across boundaries sharing the same tip `y` and slice `v`. -/
theorem permit_down {X : Real M} {D : Ops M} [Readable D] {L : Language (bits X) h}
    {P : Calls M} {A : RelativeChains.Domain M} {a b y : Bits M} {d p q v F : Num M}
    (E : System D L P) (wa : World L A a) (wb : World L A b) (ab : owns a b)
    (ca : Boundary L a d p y v) (cb : Boundary L b d q y v) (ok : P a d p F) :
    P b d q F := by
  have body := (E.sol a wa.present wa.good d p F).mp ok
  apply (E.sol b wb.present wb.good d q F).mpr
  rintro m q' t g sq' ext' eq' v' sl' e fit' z hz
  let y' := label b (succ m) q' m
  have cb' : Boundary L b m q' y' v' := ⟨sq', rfl, sl'⟩
  have sy' : Stack L y' m v' := cb'.small E.model
  have by' : owns b y' := cb'.inside E.model
  have ay' : owns a y' := L.down wa.good by' ab
  have py' : Present y' := wb.present.project E.model by'
  obtain ⟨r, sr, top_r, sl_r, agree_r⟩ := sy'.up E.model py' wa.present wa.good ay'
  have ext_a : Along D a (succ d) p (succ m) r t := by
    refine ⟨ext'.1, fun i hi j hij => ?_⟩
    have hj : below j (succ m) := hij ▸ E.laws.maps.before ext'.1 i hi
    rw [ca.same E.model hi, ← cb.same E.model hi, ext'.2 i hi j hij,
      cb'.same E.model hj, ← agree_r j hj]
  have fit_a : Fits D L y' m v' e a := World.fits E.model wb wa sy' ay' fit'
  have hw_a : W D L P a y' m v' z := by
    have hw := body m r t g sr ext_a eq' v' sl_r e (top_r.symm ▸ fit_a) z hz
    rwa [top_r] at hw
  exact (transfer_W E.model E.ar wa.rich wb.rich ay' by').mp hw_a

end TR0.LowerBound
