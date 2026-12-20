import TR0.Higher.History
import TR0.Higher.JumpIndex

/-!
# Indexing valid jump recursion histories

Provides arithmetic map and test combinators `AMap.slice` and `ATest.before`,
and shows that `ValidHistory` is `Indexed` at level `d + 29` (`indexed_valid`)
and its existential projection `∃ Y, A Y ∧ ValidHistory ...` is `Indexed` at
level `d + 31` (`indexed_valid_exists`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num Real pair)
open ColumnDescent (Bits bits part)
open ColumnDescent.Context (Ar Tm)
open RelativeChains (graphAr)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Compose `slice` with three `AMap`s and an index `NMap`. -/
theorem AMap.slice {X : Bits M}
    {D R F : Num M → Bits M → Bits M} {i : Num M → Bits M → Num M}
    (ad : AMap X D) (ar : AMap X R) (af : AMap X F) (ni : NMap X i) :
    AMap X (fun b p => TR0.Higher.slice (D b p) (R b p) (F b p) (i b p)) := by
  intro C b p hX hb hp
  change C.more.Ar (fun w =>
    TR0.Higher.slice (D (b w.1) (p w.1)) (R (b w.1) (p w.1)) (F (b w.1) (p w.1))
      (i (b w.1) (p w.1)) w.2)
  apply ni.bind hX.wk hb.wk hp.wk
    (P := fun (w : C.more.D) u =>
      TR0.Higher.slice (D (b w.1) (p w.1)) (R (b w.1) (p w.1)) (F (b w.1) (p w.1)) u w.2)
  exact (slice_ar (ad hX hb hp).wk.wk (ar hX hb hp).wk.wk (af hX hb hp).wk.wk
    (Tm.last C.more)).atTm (Tm.last C).wk

/-- Test `TR0.LowerBound.before` on two `AMap`s and two `NMap`s. -/
theorem ATest.before {X : Bits M}
    {D R : Num M → Bits M → Bits M} {i j : Num M → Bits M → Num M}
    (ad : AMap X D) (ar : AMap X R) (ni : NMap X i) (nj : NMap X j) :
    ATest X (fun b p => TR0.LowerBound.before (D b p) (R b p) (i b p) (j b p)) := by
  intro C b p hX hb hp
  apply ni.bind hX hb hp
    (P := fun z u => TR0.LowerBound.before (D (b z) (p z)) (R (b z) (p z)) u (j (b z) (p z)))
  apply nj.bind hX.wk hb.wk hp.wk
    (P := fun (w : C.more.D) v =>
      TR0.LowerBound.before (D (b w.1) (p w.1)) (R (b w.1) (p w.1)) w.2 v)
  exact ((ad hX hb hp).wk.wk.atTm (Tm.last C.more)).and
    (graphAr (ar hX hb hp).wk.wk (Tm.last C.more) (Tm.last C).wk)

private theorem test_masked {X : Bits M}
    {D R Y : Num M → Bits M → Bits M} {i : Num M → Bits M → Num M}
    (ad : AMap X D) (ar : AMap X R) (ay : AMap X Y) (ni : NMap X i) :
    ATest X (fun b p => Masked (D b p) (R b p) (Y b p) (i b p)) := by
  intro C b p hX hb hp
  unfold Masked
  apply ni.bind hX hb hp
    (P := fun z u =>
      ∀ y, Y (b z) (p z) y →
        ∃ j t, y = pair j t ∧ TR0.LowerBound.before (D (b z) (p z)) (R (b z) (p z)) u j)
  apply Ar.all
  refine Ar.imp ((ay hX hb hp).wk.wk.atTm (Tm.last C.more)) ?_
  apply Ar.ex
  apply Ar.ex
  let C4 := C.more.more.more.more
  let tj : C4.Tm (fun w => w.1.2) := (Tm.last C.more.more).wk
  let tt : C4.Tm (fun w => w.2) := Tm.last C.more.more.more
  let ty : C4.Tm (fun w => w.1.1.2) := (Tm.last C.more).wk.wk
  let tu : C4.Tm (fun w => w.1.1.1.2) := (Tm.last C).wk.wk.wk
  exact (Ar.eq ty (tj.pair tt)).and
    (((ad hX hb hp).wk.wk.wk.wk.atTm tj).and
      (graphAr (ar hX hb hp).wk.wk.wk.wk tj tu))

/-- `ValidHistory` over arithmetic parameter maps is `Indexed` at level `d + 29`. -/
theorem indexed_valid (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {K : Catalogue M} {H : Nat} (lib : Library X K H) (d : Nat)
    {D R P Y : Num M → Bits M → Bits M} {i : Num M → Bits M → Num M}
    (ad : AMap (bits X) D) (ar : AMap (bits X) R)
    (ap : AMap (bits X) P) (ay : AMap (bits X) Y)
    (ni : NMap (bits X) i) :
    Indexed X (d + 29) (fun A b p =>
      ValidHistory K (bits X) d A (D b p) (R b p) (P b p) (Y b p) (i b p)) := by
  have nL : NMap (bits X) (fun q _ => numL q) := NMap.identity.left hm
  have nLL : NMap (bits X) (fun q _ => numL (numL q)) := nL.left hm
  have nJ : NMap (bits X) (fun q _ => numR (numL q)) := nL.right hm
  have nT : NMap (bits X) (fun q _ => numR q) :=
    NMap.identity.right hm
  have aId : AMap (bits X) (fun _ p => p) := fun hX hb hp => AMap.identity hX hb hp
  have ad' : AMap (bits X) (fun q p => D (numL (numL q)) p) :=
    fun hX hq hp => ad.comp (g := fun q _ => numL (numL q)) (h := fun _ p => p)
      (fun hX hq hp hv => nLL hX hq hp hv) aId hX hq hp
  have ar' : AMap (bits X) (fun q p => R (numL (numL q)) p) :=
    fun hX hq hp => ar.comp (g := fun q _ => numL (numL q)) (h := fun _ p => p)
      (fun hX hq hp hv => nLL hX hq hp hv) aId hX hq hp
  have ap' : AMap (bits X) (fun q p => P (numL (numL q)) p) :=
    fun hX hq hp => ap.comp (g := fun q _ => numL (numL q)) (h := fun _ p => p)
      (fun hX hq hp hv => nLL hX hq hp hv) aId hX hq hp
  have ay' : AMap (bits X) (fun q p => Y (numL (numL q)) p) :=
    fun hX hq hp => ay.comp (g := fun q _ => numL (numL q)) (h := fun _ p => p)
      (fun hX hq hp hv => nLL hX hq hp hv) aId hX hq hp
  have ni' : NMap (bits X) (fun q p => i (numL (numL q)) p) :=
    fun hX hq hp hv => ni.comp (g := fun q _ => numL (numL q)) (h := fun _ p => p)
      (fun hX hq hp hv => nLL hX hq hp hv) aId hX hq hp hv
  have hQ : Indexed X 0 (fun _ q p =>
      part (Y (numL (numL q)) p) (numR (numL q)) (numR q)) :=
    indexed_ar hm (fun hX hq hp =>
      ATest.mem (f := fun q p => part (Y (numL (numL q)) p) (numR (numL q)))
        (k := fun q _ => numR q)
        (fun hX hq hp => AMap.part (f := fun q p => Y (numL (numL q)) p)
          (g := fun q _ => numR (numL q)) ay' nJ hX hq hp) nT hX hq hp)
  have hV : Indexed X (d + 16) (fun A q p =>
      readJump K (bits X) d A (P (numL (numL q)) p)
        (slice (D (numL (numL q)) p) (R (numL (numL q)) p) (Y (numL (numL q)) p) (numR (numL q)))
        (numR q)) :=
    indexed_readJump hm lib d ap'
      (fun hX hq hp =>
        AMap.slice (D := fun q p => D (numL (numL q)) p) (R := fun q p => R (numL (numL q)) p)
          (F := fun q p => Y (numL (numL q)) p) (i := fun q _ => numR (numL q))
          ad' ar' ay' nJ hX hq hp) nT
  have hIff : Indexed X (d + 19) (fun A q p =>
      part (Y (numL (numL q)) p) (numR (numL q)) (numR q) ↔
        ¬ readJump K (bits X) d A (P (numL (numL q)) p)
          (slice (D (numL (numL q)) p) (R (numL (numL q)) p) (Y (numL (numL q)) p) (numR (numL q)))
          (numR q)) := by
    have hEq : max (max 0 (d + 16) + 2) (max 0 (d + 16) + 1) + 1 = d + 19 := by omega
    refine (hEq ▸ (hQ.both hm hV).nor hm (hQ.nor hm hV)).congr fun _ _ _ _ _ => ?_
    exact ⟨fun ⟨h1, h2⟩ =>
      ⟨fun hq hv => h1 ⟨hq, hv⟩, fun hnv => Classical.byContradiction fun hq => h2 ⟨hq, hnv⟩⟩,
      fun h => ⟨fun ⟨hq, hv⟩ => h.mp hq hv, fun ⟨hq, hv⟩ => hq (h.mpr hv)⟩⟩
  have hBef : Indexed X 0 (fun _ q p =>
      TR0.LowerBound.before (D (numL (numL q)) p) (R (numL (numL q)) p)
        (i (numL (numL q)) p) (numR (numL q))) :=
    indexed_ar hm (fun hX hq hp =>
      ATest.before (D := fun q p => D (numL (numL q)) p) (R := fun q p => R (numL (numL q)) p)
        (i := fun q p => i (numL (numL q)) p) (j := fun q _ => numR (numL q))
        ad' ar' ni' nJ hX hq hp)
  have hImp : Indexed X (d + 23) (fun A q p =>
      TR0.LowerBound.before (D (numL (numL q)) p) (R (numL (numL q)) p)
        (i (numL (numL q)) p) (numR (numL q)) →
        (part (Y (numL (numL q)) p) (numR (numL q)) (numR q) ↔
          ¬ readJump K (bits X) d A (P (numL (numL q)) p)
            (slice (D (numL (numL q)) p) (R (numL (numL q)) p) (Y (numL (numL q)) p) (numR (numL q)))
            (numR q))) := by
    have hEq : max 0 (d + 19 + 1) + 2 + 1 = d + 23 := by omega
    refine (hEq ▸ (hBef.both hm (hIff.neg hm)).neg hm).congr fun _ _ _ _ _ => ?_
    exact ⟨fun h hb => Classical.byContradiction fun np => h ⟨hb, np⟩,
      fun h ⟨hb, np⟩ => np (h hb)⟩
  have hAll : Indexed X (d + 27) (fun A b p =>
      ∀ j, TR0.LowerBound.before (D b p) (R b p) (i b p) j →
        ∀ t, part (Y b p) j t ↔
          ¬ readJump K (bits X) d A (P b p) (slice (D b p) (R b p) (Y b p) j) t) := by
    refine ((hImp.allNum hm).allNum hm).congr fun _ _ b p _ => ?_
    simp only [numL_pair hm, numR_pair hm]
    exact ⟨fun h j hj t => h j t hj, fun h j t hj => h j hj t⟩
  have hMask : Indexed X 0 (fun _ b p => Masked (D b p) (R b p) (Y b p) (i b p)) :=
    indexed_ar hm (fun hX hb hp =>
      test_masked (D := D) (R := R) (Y := Y) (i := i) ad ar ay ni hX hb hp)
  have hEq : max 0 (d + 27) + 2 = d + 29 := by omega
  exact (hEq ▸ hMask.both hm hAll).congr fun _ _ _ _ _ => Iff.rfl

/-- Existence of a valid `A`-read history in `A` is `Indexed` at level `d + 31`. -/
theorem indexed_valid_exists (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {K : Catalogue M} {H : Nat} (lib : Library X K H) (d : Nat)
    {D R P : Num M → Bits M → Bits M} {i : Num M → Bits M → Num M}
    (ad : AMap (bits X) D) (ar : AMap (bits X) R)
    (ap : AMap (bits X) P) (ni : NMap (bits X) i) :
    Indexed X (d + 31) (fun A b p =>
      ∃ Y, A Y ∧ ValidHistory K (bits X) d A (D b p) (R b p) (P b p) Y (i b p)) := by
  have nId : NMap (bits X) (fun b _ => b) := fun hX hb hp hv => NMap.identity hX hb hp hv
  have aFst : AMap (bits X) (fun _ p => fst p) := fun hX hb hp => AMap.identity.fst hX hb hp
  have aSnd : AMap (bits X) (fun _ p => snd p) := fun hX hb hp => AMap.identity.snd hX hb hp
  have hVal := indexed_valid hm lib d
    (D := fun b p => D b (fst p)) (R := fun b p => R b (fst p))
    (P := fun b p => P b (fst p)) (Y := fun _ p => snd p)
    (i := fun b p => i b (fst p))
    (fun hX hb hp => ad.comp (g := fun b _ => b) (h := fun _ p => fst p) nId aFst hX hb hp)
    (fun hX hb hp => ar.comp (g := fun b _ => b) (h := fun _ p => fst p) nId aFst hX hb hp)
    (fun hX hb hp => ap.comp (g := fun b _ => b) (h := fun _ p => fst p) nId aFst hX hb hp)
    aSnd
    (fun hX hb hp hv => ni.comp (g := fun b _ => b) (h := fun _ p => fst p) nId aFst hX hb hp hv)
  refine (hVal.exSet hm).congr fun _ _ _ _ _ => ?_
  simp only [fst_mix hm, snd_mix hm]

end TR0.Higher
