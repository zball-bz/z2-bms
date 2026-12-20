import TR0.Higher.History
import TR0.Higher.Cover

/-!
# Slice membership, band validity, and domain presentation

Proves closure of any `Rich X A` domain under predecessor slices (`slice_mem`),
domain invariance of `ValidHistory` between a `Band` and `K.dom`
(`Band.valid_iff`), presence of the set of indices whose slice lies in `K.dom`
(`slice_domain_present`), coding of all slices into a single table
(`slices_table`), and presence of predecessor sets (`before_present`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits part Present Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (Domain graphAr extend newest termExt valueExt)
open TR0.LowerBound (before)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Every `Rich X A` domain containing `D`, `R`, and `Y` contains every
predecessor slice `slice D R Y i`. -/
theorem slice_mem (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M} (r : Rich X A)
    {D R Y : Bits M} (hD : A D) (hR : A R) (hY : A Y) (i : Num M) :
    A (slice D R Y i) := by
  let f : Num M → Bits M → Bits M :=
    fun i' p => slice (fst p) (fst (snd p)) (snd (snd p)) i'
  have af : AMap X f := fun {C} _ _ _ hi hp =>
    slice_ar (hp.part (Tm.number C 0))
      ((hp.part (Tm.number C 1)).part (Tm.number C 0))
      ((hp.part (Tm.number C 1)).part (Tm.number C 1)) hi
  have hmem : A (f i (mix D (mix R Y))) :=
    af.mem hm r (r.join hD (r.join hR hY)) i
  simpa only [f, fst_mix hm, snd_mix hm] using hmem

/-- Over any `Band` containing `bits X`, `D`, `R`, `P`, and `Y`,
`ValidHistory` over `f.domain` agrees with `ValidHistory` over `K.dom`. -/
theorem Band.valid_iff {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) {f : K.Family} (pf : Band K (bits X) d f)
    (fx : f.domain (bits X)) {D R P Y : Bits M}
    (fD : f.domain D) (fR : f.domain R) (fP : f.domain P) (fY : f.domain Y)
    (i : Num M) :
    ValidHistory K (bits X) d f.domain D R P Y i ↔
      ValidHistory K (bits X) d K.dom D R P Y i := by
  have richF : Rich (bits X) f.domain := pf.rich hm lib fx
  unfold ValidHistory
  refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun _ =>
    forall_congr' fun t => iff_congr Iff.rfl (not_congr ?_)
  have fsl : f.domain (slice D R Y j) := slice_mem hm richF fD fR fY j
  exact (Band.jump_read hm le lib pf fx fP fsl t).trans
    (TR0.Higher.jump_read hm le lib (pf.sat.1 fP) (pf.sat.1 fsl) t)

/-- For present `D, R, F`, the set of indices `i` whose slice `slice D R F i`
belongs to `K.dom` is present in `M`. -/
theorem slice_domain_present {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) {D R F : Bits M}
    (pd : Present D) (pr : Present R) (pf : Present F) :
    Present (fun i => K.dom (slice D R F i)) := by
  have cx : Present (bits X) := lib.ok.rich.real lib.ok.rich.seed
  obtain ⟨C, ⟨w⟩, vX, vD, vR, vF, _⟩ := room (zero M) (zero M) (zero M) cx pd pr pf
  have hdom : Exist C.more 2 (fun p => K.dom (slice D R F p.2)) := by
    unfold Catalogue.dom
    apply Proj.set
    have vs : (extend C.more).V (fun p => bits p.2) := newest C.more
    have hX' : (extend C.more).V (fun _ => bits X) := valueExt vX.wk
    have hok : Exist (extend C.more) 2 (fun p => K.ok (bits p.2)) :=
      (lib.ok.readable.check hX' vs).turn
    have hval : (extend C.more).Ar (fun p => K.val (bits p.2) = slice D R F p.1.2) :=
      (lib.ok.readable.value vs).eq
        (slice_ar (valueExt vD.wk) (valueExt vR.wk) (valueExt vF.wk) (termExt (Tm.last C)))
    exact Proj.both hok (Proj.ar hval)
  obtain ⟨S, hS⟩ := Proj.collect hm (by omega : 2 ≤ n) hdom w
  exact ⟨S, funext fun i => propext (hS i)⟩

/-- All slices `slice D R F i` for present `D, R, F` can be collected into a
single present table `U`. -/
theorem slices_table (hm : Theory.Models M (BMSBounds.theory n))
    {D R F : Bits M} (pd : Present D) (pr : Present R) (pf : Present F) :
    ∃ U, Present U ∧ ∀ i, part U i = slice D R F i := by
  obtain ⟨C, ⟨w⟩, vD, vR, vF, _, _⟩ := room (zero M) (zero M) (zero M) pd pr pf pf
  have hP : C.more.more.more.Ar (fun v => slice D R F v.1.2 v.2) :=
    (slice_ar vD.wk.wk.wk vR.wk.wk.wk vF.wk.wk.wk (Tm.last C.more).wk).atTm (Tm.last C.more.more)
  obtain ⟨U, hU⟩ := Context.tab₂ (C := C) hm w (fun i j => slice D R F i j) hP
  exact ⟨bits U, ⟨U, rfl⟩, fun i => funext fun j => propext (hU i j)⟩

/-- The predecessor set `before D R i` is present for present `D` and `R`. -/
theorem before_present (hm : Theory.Models M (BMSBounds.theory n))
    {D R : Bits M} (pd : Present D) (pr : Present R) (i : Num M) :
    Present (before D R i) := by
  obtain ⟨C, ⟨w⟩, vD, vR, _, _, vi, _⟩ := room i i i pd pr pd pd
  have hbef : C.V (fun _ => before D R i) :=
    (vD.wk.atTm (Tm.last C)).and (graphAr vR.wk (Tm.last C) vi.wk)
  exact V.realize hm hbef w

end TR0.Higher
