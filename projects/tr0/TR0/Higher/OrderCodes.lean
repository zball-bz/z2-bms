import TR0.Higher.Graphs
import TR0.Order.History

/-!
# Order predicates coded inside `Rich` domains

Shows that inside any `Rich X A` domain over a model of `BMSBounds.theory n`,
for any readable tape `t`:
- `TR0.Order.KB t` is coded in `A` (`kb_in`),
- `TR0.Order.At t s` is coded in `A` (`at_in`),
- `TR0.Order.Run t E s` belongs to `A` whenever `E` is coded in `A` (`run_in`),
- the full natural-number domain and `Z2BM4.DiagramColumns.below` belong to / are
  coded in `A` (`nat_in`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num zero succ pair below)
open BMSBounds.ColumnDescent (Bits Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (Domain Graph graph graphAr)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

private theorem kb_ar {t : TR0.Order.Tape M} [TR0.Order.Readable t] {C : Context M}
    {fx fy : C.D → Num M} (hx : C.Tm fx) (hy : C.Tm fy) :
    C.Ar (fun v => TR0.Order.KB t (fx v) (fy v)) := by
  have h1 : C.Ar (fun v => t.pref (fy v) (fx v) ∧ fy v ≠ fx v) :=
    (TR0.Order.Readable.pref hy hx).and (Ar.eq hy hx).neg
  have tp : C.more.more.more.more.more.Tm (fun v => v.1.1.1.1.2) :=
    (Tm.last C).wk.wk.wk.wk
  have ta : C.more.more.more.more.more.Tm (fun v => v.1.1.1.2) :=
    (Tm.last C.more).wk.wk.wk
  have tb : C.more.more.more.more.more.Tm (fun v => v.1.1.2) :=
    (Tm.last C.more.more).wk.wk
  have tu : C.more.more.more.more.more.Tm (fun v => v.1.2) :=
    (Tm.last C.more.more.more).wk
  have tv : C.more.more.more.more.more.Tm (fun v => v.2) :=
    Tm.last C.more.more.more.more
  have hx' : C.more.more.more.more.more.Tm (fun v => fx v.1.1.1.1.1) :=
    hx.wk.wk.wk.wk.wk
  have hy' : C.more.more.more.more.more.Tm (fun v => fy v.1.1.1.1.1) :=
    hy.wk.wk.wk.wk.wk
  have hbody :=
    (TR0.Order.Readable.push (t := t) tp ta tu).and
      ((TR0.Order.Readable.push (t := t) tp tb tv).and
        ((TR0.Order.Readable.pref (t := t) tu hx').and
          ((TR0.Order.Readable.pref (t := t) tv hy').and (Ar.below ta tb))))
  exact h1.or hbody.ex.ex.ex.ex.ex

private theorem at_ar {t : TR0.Order.Tape M} [TR0.Order.Readable t] {C : Context M}
    {fs fx fu : C.D → Num M} (hs : C.Tm fs) (hx : C.Tm fx) (hu : C.Tm fu) :
    C.Ar (fun v => TR0.Order.At t (fs v) (fx v) (fu v)) := by
  have hnil : C.Ar (fun v => fx v = t.nil) :=
    (TR0.Order.Readable.nil hx).congr fun _ => eq_comm
  have hbase : C.Ar (fun v => fx v = t.nil ∧ fu v = fs v) :=
    hnil.and (Ar.eq hu hs)
  have hstep : C.Ar (fun v => fx v ≠ t.nil ∧ ∃ j, t.last (fx v) = pair j (succ (fu v))) :=
    hnil.neg.and (Ar.ex (TR0.Order.Readable.last hx.wk ((Tm.last C).pair hu.wk.succ)))
  exact hbase.or hstep

private theorem ticket_ar {C : Context M} {r : C.D → Bits M}
    (hr : C.V r) {f g : C.D → Num M} (hf : C.Tm f) (hg : C.Tm g) :
    C.Ar (fun w => TR0.Order.Ticket (graph (r w)) (f w) (g w)) := by
  let hj : C.more.Tm (fun w => w.2) := Tm.last C
  have hterm : C.more.Ar (fun w => g w.1 = pair w.2 (zero M)) :=
    Ar.eq hg.wk (hj.pair (Tm.zero _))
  have hedge : C.more.Ar (fun w => ∃ v, g w.1 = pair w.2 (succ v) ∧ graph (r w.1) (f w.1) v) := by
    apply Ar.ex
    let hv : C.more.more.Tm (fun w => w.2) := Tm.last C.more
    exact (Ar.eq hg.wk.wk (hj.wk.pair hv.succ)).and (graphAr hr.wk.wk hf.wk.wk hv)
  exact Ar.ex (hterm.or hedge)

/-- The Kleene-Brouwer order `TR0.Order.KB t` of a readable tape is coded in `A`. -/
theorem kb_in (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M} (ra : Rich X A)
    (t : TR0.Order.Tape M) [TR0.Order.Readable t] :
    CodeIn A (TR0.Order.KB t) :=
  codeIn_of_ar hm ra ra.seed (zero M) (fun _ _ => TR0.Order.KB t)
    (fun _ _ _ hi hj => kb_ar hi hj)

/-- The state relation `TR0.Order.At t s` of a readable tape is coded in `A`. -/
theorem at_in (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M} (ra : Rich X A)
    (t : TR0.Order.Tape M) [TR0.Order.Readable t] (s : Num M) :
    CodeIn A (TR0.Order.At t s) :=
  codeIn_of_ar hm ra ra.seed s (fun k _ => TR0.Order.At t k)
    (fun _ hk _ hi hj => at_ar hk hi hj)

/-- The valid-run predicate `TR0.Order.Run t E s` belongs to `A` whenever `E` is
coded in `A` and `t` is readable. -/
theorem run_in (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M} (ra : Rich X A)
    (t : TR0.Order.Tape M) [TR0.Order.Readable t]
    {E : Graph M} (ce : CodeIn A E) (s : Num M) :
    A (TR0.Order.Run t E s) := by
  obtain ⟨r1, ar1, hr1⟩ := ce
  obtain ⟨r2, ar2, hr2⟩ := at_in hm ra t s
  let f : Num M → Bits M → Bits M := fun _ m x =>
    ∀ p a q, t.push p a = q → t.pref q x →
      ∃ u, graph (snd m) p u ∧ TR0.Order.Ticket (graph (fst m)) u a
  have af : AMap X f := by
    intro C _ m _ _ hm'
    change C.more.Ar (fun v =>
      ∀ p a q, t.push p a = q → t.pref q v.2 →
        ∃ u, graph (snd (m v.1)) p u ∧ TR0.Order.Ticket (graph (fst (m v.1))) u a)
    apply Ar.all
    apply Ar.all
    apply Ar.all
    let tx : C.more.more.more.more.Tm (fun v => v.1.1.1.2) := (Tm.last C).wk.wk.wk
    let tp : C.more.more.more.more.Tm (fun v => v.1.1.2) := (Tm.last C.more).wk.wk
    let ta : C.more.more.more.more.Tm (fun v => v.1.2) := (Tm.last C.more.more).wk
    let tq : C.more.more.more.more.Tm (fun v => v.2) := Tm.last C.more.more.more
    refine (TR0.Order.Readable.push tp ta tq).imp ((TR0.Order.Readable.pref tq tx).imp ?_)
    apply Ar.ex
    let tu : C.more.more.more.more.more.Tm (fun v => v.2) := Tm.last C.more.more.more.more
    let hm1 := hm'.wk.wk.wk.wk.wk.part (Tm.number _ 0)
    let hm2 := hm'.wk.wk.wk.wk.wk.part (Tm.number _ 1)
    exact (graphAr hm2 tp.wk tu).and (ticket_ar hm1 tu ta.wk)
  have hmem : A (f (zero M) (mix r1 r2)) := af.mem hm ra (ra.join ar1 ar2) (zero M)
  have heq : f (zero M) (mix r1 r2) = TR0.Order.Run t E s := by
    funext x
    apply propext
    simp only [f, fst_mix hm, snd_mix hm, TR0.Order.Run, TR0.Order.Ticket, hr1, hr2]
  exact heq ▸ hmem

/-- The full natural-number predicate belongs to `A` and `below` is coded in `A`. -/
theorem nat_in (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M} (ra : Rich X A) :
    A (fun _ : Num M => True) ∧ CodeIn A below := by
  have huniv : A (fun _ : Num M => True) := by
    let f : Num M → Bits M → Bits M := fun _ _ _ => True
    have af : AMap X f := fun {C} _ _ _ _ _ =>
      (Ar.eq (Tm.zero C.more) (Tm.zero C.more)).congr fun _ => ⟨fun _ => trivial, fun _ => rfl⟩
    exact af.mem hm ra ra.seed (zero M)
  have hbelow : CodeIn A below :=
    codeIn_of_ar hm ra ra.seed (zero M) (fun _ _ => below)
      (fun _ _ _ hi hj => Ar.below hi hj)
  exact ⟨huniv, hbelow⟩

end TR0.Higher
