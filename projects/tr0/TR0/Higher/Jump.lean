import TR0.Higher.Captured
import TR0.Lower.Sequence

/-!
# Jump relation and its recursion solution

Defines the coded key `key`, the oracle input dispatch `inputAt`, the
catalogue-based jump predicate `jump` (using `Catalogue.select`), and its
band-relative counterpart `readJump` (using `TR0.Higher.Chooses`). Proves
arithmetic definability of `inputAt` (`inputAt_ar`), `Σ¹_{d+2}` definability
of `jump` (`jump_exist`), and existence of a transfinite recursion solution
for `¬ jump` in any model of `TR0.theory (d + 2)` (`jump_solution`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair zero)
open DiagramFormula (N S)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits Present Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (Domain extend newest termExt valueExt)

variable {M : Structure.{0,0,0,0} sig}

/-- Paired index `(i, (j, b))` addressing a single jump query. -/
def key (i j b : Num M) := pair i (pair j b)

/-- Dispatches a slot-tagged index `i` to the base parameter `mix X P`, the
diagonal history `mix V V`, or the complemented row `¬ V (r, (k, ·))`. -/
def inputAt (X P V : Bits M) (i : Num M) : Bits M := fun z =>
  (i = slot 0 (zero M) ∧ mix X P z) ∨
    (i = slot 1 (zero M) ∧ mix V V z) ∨
    ∃ r k, i = slot 2 (pair r k) ∧ ¬ V (pair r (pair k z))

/-- Jump predicate over a catalogue `K` at level `d`, using `K.select`. -/
def jump (K : Catalogue M) (X : Bits M) (d : Nat) (P V : Bits M) (t : Num M) :=
  ∃ i j b k, t = pair (key i j b) k ∧
    ∃ s, Present s ∧ K.select X d (inputAt X P V i) (inputAt X P V j) b s ∧ K.val s k

/-- Domain-relative jump predicate using `TR0.Higher.Chooses` over `A`. -/
def readJump (K : Catalogue M) (X : Bits M) (d : Nat) (A : Domain M)
    (P V : Bits M) (t : Num M) :=
  ∃ i j b k, t = pair (key i j b) k ∧
    ∃ s, Chooses K X d A (inputAt X P V i) (inputAt X P V j) b s ∧ K.val s k

/-- `inputAt` is uniformly definable as a `Context.V` predicate. -/
theorem inputAt_ar {C : Context M} {X P V : C.D → Bits M} {i : C.D → Num M}
    (hX : C.V X) (hP : C.V P) (hV : C.V V) (hi : C.Tm i) :
    C.V (fun p => inputAt (X p) (P p) (V p) (i p)) := by
  unfold Context.V inputAt
  have h0 := (Ar.eq hi.wk (slotTerm 0 (Tm.zero C.more))).and (mixAr hX hP)
  have h1 := (Ar.eq hi.wk (slotTerm 1 (Tm.zero C.more))).and (mixAr hV hV)
  have h2 : C.more.Ar (fun p =>
      ∃ r k, i p.1 = slot 2 (pair r k) ∧ ¬ V p.1 (pair r (pair k p.2))) := by
    refine Ar.ex (Ar.ex ?_)
    let rTm := (Tm.last C.more).wk
    let kTm := Tm.last C.more.more
    let zTm := (Tm.last C).wk.wk
    exact (Ar.eq hi.wk.wk.wk (slotTerm 2 (rTm.pair kTm))).and
      (Ar.neg (hV.wk.wk.wk.atTm (rTm.pair (kTm.pair zTm))))
  exact h0.or (h1.or h2)

/-- `jump` is `Exist` of height `d + 2` for any readable catalogue `K` over a
constant parameter `X` and varying `P`, `V`, and `t`. -/
theorem jump_exist {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {K : Catalogue M} {X : Bits M} (r : K.Readable X) (d : Nat)
    {C : Context M} {P V : C.D → Bits M} {t : C.D → Num M}
    (hX : C.V (fun _ => X)) (hP : C.V P) (hV : C.V V) (ht : C.Tm t) :
    Exist C (d + 2) (fun p => jump K X d (P p) (V p) (t p)) := by
  unfold jump key
  apply Proj.num hm
  apply Proj.num hm
  apply Proj.num hm
  apply Proj.num hm
  let iTm := (Tm.last C).wk.wk.wk
  let jTm := (Tm.last C.more).wk.wk
  let bTm := (Tm.last C.more.more).wk
  let kTm := Tm.last C.more.more.more
  apply Proj.both (Proj.ar (Ar.eq ht.wk.wk.wk.wk ((iTm.pair (jTm.pair bTm)).pair kTm)))
  apply Proj.set
  have hX' := valueExt hX.wk.wk.wk.wk
  have hP' := valueExt hP.wk.wk.wk.wk
  have hV' := valueExt hV.wk.wk.wk.wk
  have hi' := termExt iTm
  have hj' := termExt jTm
  have hb' := termExt bTm
  have hk' := termExt kTm
  have hs' := newest C.more.more.more.more
  have hxi := inputAt_ar hX' hP' hV' hi'
  have hxj := inputAt_ar hX' hP' hV' hj'
  have hsel := Catalogue.selectLevel hm r d hX' hxi hxj hb' hs'
  exact hsel.both (Proj.ar ((r.value hs').atTm hk'))

/-- Inside any model of `TR0.theory (d + 2)`, transfinite recursion along any
internal strict well-order `(D, R)` produces a solution for `¬ jump`. -/
theorem jump_solution {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (TR0.theory (d + 2))) (X : Real M)
    (lib : Library X K H) (D R P : Real M) (wo : InternalWO D R) :
    ∃ F : Real M,
      Solution D R (fun _ t Y => ¬ jump K (bits X) d (bits P) (bits Y) t) F := by
  let C := TR0.LowerBound.lookupContext X P
  have hm' : Theory.Models M (BMSBounds.theory (d + 2)) := TR0.models_ca hm
  let tTm : C.Tm (fun p => p.2.1) := ⟨.fvar (.there .here), fun _ => rfl⟩
  let xV : C.V (fun _ => bits X) :=
    V.ofTerm (C := C) (.fvar (.there (.there (.there (.there .here)))))
  let pV : C.V (fun _ => bits P) :=
    V.ofTerm (C := C) (.fvar (.there (.there (.there .here))))
  let yV : C.V (fun p => bits p.2.2) :=
    V.ofTerm (C := C) (.fvar (.there (.there .here)))
  have hUniv : Univ C (d + 2) (fun p => ¬ jump K (bits X) d (bits P) (bits p.2.2) p.2.1) :=
    (jump_exist hm' lib.ok.readable d xV pV yV tTm).neg
  obtain ⟨opF, ok, hsat⟩ := hUniv
  let η : Env M [] [S, S] :=
    ((Env.empty (M := M)).pushFree (sort := S) X).pushFree (sort := S) P
  obtain ⟨F, hrange, hstage⟩ := ((TR0.models_iff (d + 2)).mp hm).2 opF ok η D R wo
  refine ⟨F, hrange, fun i hi => ?_⟩
  obtain ⟨Y, hprev, hcol⟩ := hstage i hi
  exact ⟨Y, hprev, fun t => (hcol t).trans (hsat (i, t, Y))⟩

end TR0.Higher
