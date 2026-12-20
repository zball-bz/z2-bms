import TR0.Higher.Window
import TR0.Higher.Accumulate

/-!
# Capture closure of jump recursion history slices

Combines the simultaneous history window (`Window.history_window`) and
arithmetic accumulation (`Accumulate.accum_mem`) via internal well-order
induction to show every slice `slice D R F i` of a jump recursion solution
`F` lies in `K.dom` (`slices_dom`), and hence is `Captured` from the parameter
support together with the slice itself (`slices_captured`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits part owns Present)
open BMSBounds.RelativeChains (graph)
open TR0.LowerBound (before)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Every predecessor slice `slice D R F i` (`D i`) of a solution `F` to the
jump recursion along an internal well-order `(D, graph R)` lies in `K.dom`
whenever the parameters `mix D (mix R P)` are captured and `F` is present. -/
theorem slices_dom {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) (high : d + 32 ≤ H)
    {D R P F : Bits M}
    (wo : TR0.Order.WO D (graph R))
    (pF : Present F)
    (hp : Captured X K d H (mix D (mix R P)))
    (sol : Solves K (bits X) d D R P F) :
    ∀ i, D i → K.dom (slice D R F i) := by
  obtain ⟨kD, kR, _⟩ := unpack_params hm lib.ok.rich hp.1
  have pD : Present D := lib.ok.rich.real kD
  have pR : Present R := lib.ok.rich.real kR
  have pS : Present (fun i => K.dom (slice D R F i)) :=
    slice_domain_present hm le lib pD pR pF
  refine wo.induct hm pS fun i hi ih => ?_
  have prev : ∀ j, before D R i j → K.dom (slice D R F j) :=
    fun j hj => ih j hj.1 hj.2
  obtain ⟨V, kv, rv, vd, vr, vp, hV⟩ :=
    history_window hm le lib high wo pF hp sol hi prev
  have hEq : accum K (bits X) d D R P V i = slice D R F i := by
    funext z
    apply propext
    constructor
    · rintro ⟨j, t, l, rfl, hbef, hval, hnr⟩
      obtain ⟨hown, hvalid, hread⟩ := hV j hbef
      have hl : part V l = slice D R F j :=
        valid_unique hm wo pD pR hbef.1 (rv.real ⟨l, rfl⟩) (rv.real hown) hval hvalid
      rw [hl] at hnr
      exact ⟨j, t, rfl, hbef, (hread t).mpr hnr⟩
    · rintro ⟨j, t, rfl, hbef, hFt⟩
      obtain ⟨hown, hvalid, hread⟩ := hV j hbef
      obtain ⟨l, hl⟩ := hown
      exact ⟨j, t, l, rfl, hbef, hl ▸ hvalid, hl ▸ (hread t).mp hFt⟩
  exact hEq ▸ accum_mem hm lib d rv vd vr vp kv i

/-- Every predecessor slice `slice D R F i` (`D i`) of a solution `F` to the
jump recursion along an internal well-order `(D, graph R)` is `Captured`
whenever the parameters `mix D (mix R P)` are captured and `F` is present. -/
theorem slices_captured {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) (high : d + 32 ≤ H)
    {D R P F : Bits M}
    (wo : TR0.Order.WO D (graph R))
    (pF : Present F)
    (hp : Captured X K d H (mix D (mix R P)))
    (sol : Solves K (bits X) d D R P F) :
    ∀ i, D i → Captured X K d H (slice D R F i) := by
  have hdom := slices_dom hm le lib high wo pF hp sol
  obtain ⟨hDRP, z, kz, rs⟩ := hp
  obtain ⟨_, _, kP⟩ := unpack_params hm lib.ok.rich hDRP
  intro i hi
  have ksi : K.dom (slice D R F i) := hdom i hi
  have vi : ValidHistory K (bits X) d K.dom D R P (slice D R F i) i :=
    valid_slice hm le lib wo hi sol kP (fun j hj => hdom j hj.1)
  exact ⟨ksi, mix z (slice D R F i), lib.ok.rich.join kz ksi,
    retains_history hm le lib high wo hi rs vi⟩

end TR0.Higher
