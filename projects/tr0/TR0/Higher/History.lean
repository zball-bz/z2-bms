import TR0.Higher.JumpRead
import TR0.Lower.History
import TR0.Order.Internal

/-!
# Jump recursion history slices and uniqueness

Defines predecessor slices `slice D R F i`, the recursion solution predicate
`Solves`, predecessor support `Masked`, and the domain-relative history
predicate `ValidHistory`. Proves uniform arithmeticity and presence of
`slice`, idempotence along predecessors (`slice_slice`), conversion from a
literal `TR0.Solution` (`solves_of_solution`), uniqueness of valid histories
over a shared domain (`valid_unique`), and validity of slices of any solution
whose earlier slices lie in `K.dom` (`valid_slice`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair column zero)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits part Present Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (Domain graph graphAr)
open TR0.LowerBound (before «prefix» part_prefix)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- The predecessor history slice of `F` strictly below `i` along `(D, graph R)`. -/
def slice (D R F : Bits M) (i : Num M) : Bits M :=
  «prefix» (before D R i) F

/-- `F` solves the jump recursion for `¬jump` along `(D, graph R)`. -/
def Solves (K : Catalogue M) (X : Bits M) (d : Nat) (D R P F : Bits M) : Prop :=
  ∀ i, D i → ∀ t, part F i t ↔ ¬jump K X d P (slice D R F i) t

/-- Every element of `Y` is a coded pair `(j, t)` with `before D R i j`. -/
def Masked (D R Y : Bits M) (i : Num M) : Prop :=
  ∀ z, Y z → ∃ j t, z = pair j t ∧ before D R i j

/-- `Y` is a valid `A`-read history up to `i`: masked to predecessors of `i` and
matching `¬readJump` over `A` at every column in `before D R i`. -/
def ValidHistory (K : Catalogue M) (X : Bits M) (d : Nat) (A : Domain M)
    (D R P Y : Bits M) (i : Num M) : Prop :=
  Masked D R Y i ∧
    ∀ j, before D R i j → ∀ t, part Y j t ↔ ¬readJump K X d A P (slice D R Y j) t

/-- `slice` is uniformly arithmetic in varying `D, R, F : C.D → Bits M` and
`i : C.D → Num M`. -/
theorem slice_ar {C : Context M} {D R F : C.D → Bits M} {i : C.D → Num M}
    (hD : C.V D) (hR : C.V R) (hF : C.V F) (hi : C.Tm i) :
    C.V (fun p => slice (D p) (R p) (F p) (i p)) := by
  unfold Context.V slice «prefix» before
  refine Ar.ex (Ar.ex ?_)
  let jTm : C.more.more.more.Tm (fun w => w.1.2) := (Tm.last C.more).wk
  let tTm : C.more.more.more.Tm (fun w => w.2) := Tm.last C.more.more
  let zTm : C.more.more.more.Tm (fun w => w.1.1.2) := (Tm.last C).wk.wk
  exact (Ar.eq zTm (jTm.pair tTm)).and
    (((hD.wk.wk.wk.atTm jTm).and (graphAr hR.wk.wk.wk jTm hi.wk.wk.wk)).and
      (hF.wk.wk.wk.atTm (jTm.pair tTm)))

/-- Comprehension gives presence of `slice D R F i` for present `D, R, F`. -/
theorem slice_present (hm : Theory.Models M (BMSBounds.theory n))
    {D R F : Bits M} (pd : Present D) (pr : Present R) (pf : Present F) (i : Num M) :
    Present (slice D R F i) := by
  obtain ⟨C, ⟨w⟩, vD, vR, vF, _, vi, _⟩ := room i i i pd pr pf pf
  exact V.realize hm (slice_ar vD vR vF vi) w

/-- Along an internal well-order, slicing a slice at a predecessor agrees with
slicing the original history at that predecessor. -/
theorem slice_slice (hm : Theory.Models M (BMSBounds.theory n))
    {D R F : Bits M} {i j : Num M}
    (wo : TR0.Order.WO D (graph R)) (hi : D i) (hj : before D R i j) :
    slice D R (slice D R F i) j = slice D R F j := by
  funext z
  apply propext
  unfold slice «prefix»
  refine exists_congr fun k => exists_congr fun t =>
    and_congr_right fun _ => and_congr_right fun hk => ?_
  have hki : before D R i k := ⟨hk.1, wo.trans hk.1 hj.1 hi hk.2 hj.2⟩
  exact Iff.of_eq (congrFun (part_prefix hm (U := F) hki) t)

/-- Any literal `TR0.Solution` for `¬jump` (as returned by `jump_solution`)
satisfies `Solves`. -/
theorem solves_of_solution {K : Catalogue M} {d : Nat}
    {X D R P F : Real M}
    (sol : Solution D R (fun _ t Y => ¬jump K (bits X) d (bits P) (bits Y) t) F) :
    Solves K (bits X) d (bits D) (bits R) (bits P) (bits F) := by
  intro i hi
  obtain ⟨V, hprev, hcol⟩ := sol.2 i hi
  have hV : bits V = slice (bits D) (bits R) (bits F) i := by
    funext c
    apply propext
    refine (hprev c).trans ?_
    unfold slice «prefix» before
    constructor
    · rintro ⟨j, t, hjD, hjR, hc, hF⟩
      exact ⟨j, t, hc, ⟨hjD, hjR⟩, hF⟩
    · rintro ⟨j, t, hc, ⟨hjD, hjR⟩, hF⟩
      exact ⟨j, t, hjD, hjR, hc, hF⟩
  intro t
  exact (hcol t).trans (by dsimp only; rw [hV])

/-- Two present valid histories up to `i` over the same domain `A` coincide.
Assumes no catalogue membership on `Y`, `Z`, or `P`. -/
theorem valid_unique (hm : Theory.Models M (BMSBounds.theory n))
    {K : Catalogue M} {X : Bits M} {d : Nat} {A : Domain M}
    {D R P Y Z : Bits M} {i : Num M}
    (wo : TR0.Order.WO D (graph R)) (pd : Present D) (pr : Present R) (hi : D i)
    (pY : Present Y) (pZ : Present Z)
    (vY : ValidHistory K X d A D R P Y i)
    (vZ : ValidHistory K X d A D R P Z i) :
    Y = Z := by
  let Q : Bits M := fun j => before D R i j ∧ ∃ t, ¬(part Y j t ↔ part Z j t)
  have pQ : Present Q := by
    obtain ⟨C, ⟨w⟩, vD, vR, vYv, vZv, vi, _⟩ := room i i i pd pr pY pZ
    let jTm : C.more.Tm (fun p => p.2) := Tm.last C
    have hbef : C.more.Ar (fun p => before D R i p.2) :=
      (vD.wk.atTm jTm).and (graphAr vR.wk jTm vi.wk)
    have hdiff : C.more.Ar (fun p => ∃ t, ¬(part Y p.2 t ↔ part Z p.2 t)) := by
      refine Ar.ex ?_
      let pTm := jTm.wk.pair (Tm.last C.more)
      have h1 := vYv.wk.wk.atTm pTm
      have h2 := vZv.wk.wk.atTm pTm
      exact ((h1.and h2.neg).or (h2.and h1.neg)).congr fun _ => by
        tauto
    obtain ⟨q, hq⟩ := Context.line hm w Q (hbef.and hdiff)
    exact ⟨q, funext fun j => propext (hq j)⟩
  have hagree : ∀ j, before D R i j → ∀ t, part Y j t ↔ part Z j t := by
    intro j hj t
    by_contra hne
    obtain ⟨m, hmD, ⟨hmbef, t₀, ht₀⟩, hmin⟩ := wo.least pQ ⟨j, hj.1, hj, t, hne⟩
    have hsl : slice D R Y m = slice D R Z m := by
      funext z
      apply propext
      unfold slice «prefix»
      refine exists_congr fun k => exists_congr fun s =>
        and_congr_right fun _ => and_congr_right fun hk => ?_
      have hki : before D R i k := ⟨hk.1, wo.trans hk.1 hmD hi hk.2 hmbef.2⟩
      have hnk : ¬Q k := hmin k hk.1 hk.2
      by_contra hkn
      exact hnk ⟨hki, s, hkn⟩
    have heq : part Y m t₀ ↔ part Z m t₀ := by
      rw [vY.2 m hmbef t₀, vZ.2 m hmbef t₀, hsl]
    exact ht₀ heq
  funext z
  apply propext
  constructor
  · intro hz
    obtain ⟨j, t, rfl, hbef⟩ := vY.1 z hz
    exact (hagree j hbef t).mp hz
  · intro hz
    obtain ⟨j, t, rfl, hbef⟩ := vZ.1 z hz
    exact (hagree j hbef t).mpr hz

/-- Slicing a solution `F` at `i` yields a valid `K.dom`-read history up to `i`
whenever `P` and every strictly earlier slice of `F` lie in `K.dom`. -/
theorem valid_slice {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H)
    {D R P F : Bits M} {i : Num M}
    (wo : TR0.Order.WO D (graph R)) (hi : D i)
    (sol : Solves K (bits X) d D R P F)
    (pk : K.dom P)
    (prev : ∀ j, before D R i j → K.dom (slice D R F j)) :
    ValidHistory K (bits X) d K.dom D R P (slice D R F i) i := by
  refine ⟨fun z ⟨j, t, hz, hbef, _⟩ => ⟨j, t, hz, hbef⟩, fun j hj t => ?_⟩
  have hpart : part (slice D R F i) j = part F j := part_prefix hm hj
  rw [hpart, slice_slice hm wo hi hj]
  exact (sol j hj.1 t).trans (not_congr (jump_read hm le lib pk (prev j hj) t))

end TR0.Higher
