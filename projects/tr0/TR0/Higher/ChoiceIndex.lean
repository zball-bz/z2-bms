import TR0.Higher.TaskIndex
import TR0.Higher.Quantify

/-!
# Indexing catalogue choice

Adds composition combinators for `AMap`, `NMap`, and `ATest`, catalogue
readability maps `AMap.val` and `AMap.prior`, and shows that the catalogue
choice predicate `Chooses` is `Indexed` at level `d + 10` (`indexed_chooses`)
and its existential projection `∃ s, Chooses ... s` is `Indexed` at level
`d + 12` (`indexed_hasChoice`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num Real pair)
open ColumnDescent (Bits bits)
open ColumnDescent.Context (Tm)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Precompose an `AMap` with a numeric selector `NMap` and a real map `AMap`. -/
theorem AMap.comp {X : Bits M}
    {f : Num M → Bits M → Bits M} {g : Num M → Bits M → Num M} {h : Num M → Bits M → Bits M}
    (af : AMap X f) (ng : NMap X g) (ah : AMap X h) :
    AMap X (fun b p => f (g b p) (h b p)) := by
  intro C b p hX hb hp
  change C.more.Ar (fun w => f (g (b w.1) (p w.1)) (h (b w.1) (p w.1)) w.2)
  apply ng.bind hX.wk hb.wk hp.wk
    (P := fun (w : C.more.D) u => f u (h (b w.1) (p w.1)) w.2)
  exact (af hX.wk.wk (Tm.last C.more) (ah hX hb hp).wk.wk).atTm (Tm.last C).wk

/-- Precompose an `NMap` with a numeric selector `NMap` and a real map `AMap`. -/
theorem NMap.comp {X : Bits M}
    {f : Num M → Bits M → Num M} {g : Num M → Bits M → Num M} {h : Num M → Bits M → Bits M}
    (nf : NMap X f) (ng : NMap X g) (ah : AMap X h) :
    NMap X (fun b p => f (g b p) (h b p)) := by
  intro C b p v hX hb hp hv
  apply ng.bind hX hb hp (P := fun z u => f u (h (b z) (p z)) = v z)
  exact nf hX.wk (Tm.last C) (ah hX hb hp).wk hv.wk

/-- Precompose an `ATest` with a numeric selector `NMap` and a real map `AMap`. -/
theorem ATest.comp {X : Bits M}
    {f : Num M → Bits M → Prop} {g : Num M → Bits M → Num M} {h : Num M → Bits M → Bits M}
    (af : ATest X f) (ng : NMap X g) (ah : AMap X h) :
    ATest X (fun b p => f (g b p) (h b p)) := by
  intro C b p hX hb hp
  apply ng.bind hX hb hp (P := fun z u => f u (h (b z) (p z)))
  exact af hX.wk (Tm.last C) (ah hX hb hp).wk

/-- Compose an `AMap` with `Catalogue.val` for a readable catalogue. -/
theorem AMap.val {X : Bits M} {K : Catalogue M} (r : K.Readable X)
    {s : Num M → Bits M → Bits M} (as : AMap X s) :
    AMap X (fun b p => K.val (s b p)) :=
  fun hX hb hp => r.value (as hX hb hp)

/-- Compose an `AMap` and an `NMap` with `Catalogue.prior` for a readable catalogue. -/
theorem AMap.prior {X : Bits M} {K : Catalogue M} (r : K.Readable X)
    {s : Num M → Bits M → Bits M} {i : Num M → Bits M → Num M}
    (as : AMap X s) (ni : NMap X i) :
    AMap X (fun b p => K.prior (s b p) (i b p)) := by
  intro C b p hX hb hp
  change C.more.Ar (fun w => K.prior (s (b w.1) (p w.1)) (i (b w.1) (p w.1)) w.2)
  apply ni.bind hX.wk hb.wk hp.wk
    (P := fun (w : C.more.D) u => K.prior (s (b w.1) (p w.1)) u w.2)
  exact (r.project (as hX hb hp).wk.wk (Tm.last C.more)).atTm (Tm.last C).wk

/-- `Chooses` over arithmetic parameter maps is `Indexed` at level `d + 10`. -/
theorem indexed_chooses (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {K : Catalogue M} {H : Nat} (lib : Library X K H) (d : Nat)
    {x y s : Num M → Bits M → Bits M} {b : Num M → Bits M → Num M}
    (ax : AMap (bits X) x) (ay : AMap (bits X) y)
    (nb : NMap (bits X) b) (as' : AMap (bits X) s) :
    Indexed X (d + 10) (fun A t p => Chooses K (bits X) d A (x t p) (y t p) (b t p) (s t p)) := by
  let r := lib.ok.readable
  have nL : NMap (bits X) (fun q _ => numL q) := NMap.identity.left hm
  have nR : NMap (bits X) (fun q _ => numR q) := NMap.identity.right hm
  have hOk := indexed_ok hm lib as'
  have hVal := indexed_task hm d ax ay nb (w := fun t p => K.val (s t p))
    (fun hX hb hp => (as'.val r) hX hb hp)
  have asL : AMap (bits X) (fun q p => s (numL q) p) :=
    fun hX hq hp => as'.comp (g := fun q _ => numL q) (h := fun _ p => p)
      (fun hX hq hp hv => nL hX hq hp hv) (fun hX hq hp => AMap.identity hX hq hp) hX hq hp
  have aEar : ATest (bits X) (fun q p => K.earlier (s (numL q) p) (numR q)) := by
    intro C q p hX hq hp
    apply nR.bind hX hq hp (P := fun z i => K.earlier (s (numL (q z)) (p z)) i)
    exact r.before (asL hX.wk hq.wk hp.wk) (Tm.last C)
  have hEar := indexed_ar hm (f := fun q p => K.earlier (s (numL q) p) (numR q))
    (fun hX hq hp => aEar hX hq hp)
  have hPri := indexed_task hm d
    (x := fun q p => x (numL q) p) (y := fun q p => y (numL q) p)
    (b := fun q p => b (numL q) p) (w := fun q p => K.prior (s (numL q) p) (numR q))
    (fun hX hq hp => ax.comp (g := fun q _ => numL q) (h := fun _ p => p)
      (fun hX hq hp hv => nL hX hq hp hv) (fun hX hq hp => AMap.identity hX hq hp) hX hq hp)
    (fun hX hq hp => ay.comp (g := fun q _ => numL q) (h := fun _ p => p)
      (fun hX hq hp hv => nL hX hq hp hv) (fun hX hq hp => AMap.identity hX hq hp) hX hq hp)
    (fun hX hq hp hv => nb.comp (g := fun q _ => numL q) (h := fun _ p => p)
      (fun hX hq hp hv => nL hX hq hp hv) (fun hX hq hp => AMap.identity hX hq hp) hX hq hp hv)
    (fun hX hq hp => asL.prior r (i := fun q _ => numR q)
      (fun hX hq hp hv => nR hX hq hp hv) hX hq hp)
  have hEx := ((hEar.both hm hPri).exNum hm).congr fun A _ t p _ => by
    simp only [numL_pair hm, numR_pair hm]
    exact Iff.rfl
  have hNo := hEx.neg hm
  have hAll := hOk.both hm (hVal.both hm hNo)
  have hEq : max 1 (max (d + 1) (max 0 (d + 1) + 2 + 2 + 1) + 2) + 2 = d + 10 := by omega
  refine (hEq ▸ hAll).congr fun A rich t p ap => ?_
  have hs : A (s t p) := as'.mem hm rich ap t
  unfold Chooses
  exact ⟨fun ⟨hok, hval, hno⟩ =>
      ⟨hs, hok, hval, fun i hi ht => hno ⟨i, hi, ht⟩⟩,
    fun ⟨_, hok, hval, hmin⟩ =>
      ⟨hok, hval, fun ⟨i, hi, ht⟩ => hmin i hi ht⟩⟩

/-- Existential catalogue choice `∃ s, Chooses ... s` over arithmetic parameter
maps is `Indexed` at level `d + 12`. -/
theorem indexed_hasChoice (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {K : Catalogue M} {H : Nat} (lib : Library X K H) (d : Nat)
    {x y : Num M → Bits M → Bits M} {b : Num M → Bits M → Num M}
    (ax : AMap (bits X) x) (ay : AMap (bits X) y) (nb : NMap (bits X) b) :
    Indexed X (d + 12) (fun A t p => ∃ s, Chooses K (bits X) d A (x t p) (y t p) (b t p) s) := by
  have aFst : AMap (bits X) (fun _ p => fst p) :=
    fun hX ht hp => AMap.identity.fst hX ht hp
  have aSnd : AMap (bits X) (fun _ p => snd p) :=
    fun hX ht hp => AMap.identity.snd hX ht hp
  have nId : NMap (bits X) (fun t _ => t) :=
    fun hX ht hp hv => NMap.identity hX ht hp hv
  have h := indexed_chooses hm lib d
    (x := fun t p => x t (fst p)) (y := fun t p => y t (fst p))
    (b := fun t p => b t (fst p)) (s := fun _ p => snd p)
    (fun hX ht hp => ax.comp (g := fun t _ => t) (h := fun _ p => fst p)
      (fun hX ht hp hv => nId hX ht hp hv) (fun hX ht hp => aFst hX ht hp) hX ht hp)
    (fun hX ht hp => ay.comp (g := fun t _ => t) (h := fun _ p => fst p)
      (fun hX ht hp hv => nId hX ht hp hv) (fun hX ht hp => aFst hX ht hp) hX ht hp)
    (fun hX ht hp hv => nb.comp (g := fun t _ => t) (h := fun _ p => fst p)
      (fun hX ht hp hv => nId hX ht hp hv) (fun hX ht hp => aFst hX ht hp) hX ht hp hv)
    (fun hX ht hp => aSnd hX ht hp)
  refine (h.exSet hm).congr fun A _ t p _ => ?_
  simp only [fst_mix hm, snd_mix hm]
  exact ⟨fun ⟨s, _, hc⟩ => ⟨s, hc⟩, fun ⟨s, hc⟩ => ⟨s, hc.1, hc⟩⟩

end TR0.Higher
