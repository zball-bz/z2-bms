import TR0.Higher.ChoiceIndex
import TR0.Higher.JumpRead

/-!
# Indexing jump reads

Adds arithmetic map and test combinators (`AMap.inputAt`, `ATest.mem`,
`ATest.eq`), proves that a single catalogue-choice bit is `Indexed` at level
`d + 14` (`indexed_choiceBit`), and proves that `readJump` over arithmetic
parameter maps is `Indexed` at level `d + 16` (`indexed_readJump`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num Real pair)
open ColumnDescent (Bits bits)
open ColumnDescent.Context (Ar Tm)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Compose `inputAt` with two `AMap`s and an index `NMap`. -/
theorem AMap.inputAt {X : Bits M}
    {P V : Num M → Bits M → Bits M} {i : Num M → Bits M → Num M}
    (ap : AMap X P) (av : AMap X V) (ni : NMap X i) :
    AMap X (fun b p => TR0.Higher.inputAt X (P b p) (V b p) (i b p)) := by
  intro C b p hX hb hp
  change C.more.Ar (fun w =>
    TR0.Higher.inputAt X (P (b w.1) (p w.1)) (V (b w.1) (p w.1)) (i (b w.1) (p w.1)) w.2)
  apply ni.bind hX.wk hb.wk hp.wk
    (P := fun (w : C.more.D) u =>
      TR0.Higher.inputAt X (P (b w.1) (p w.1)) (V (b w.1) (p w.1)) u w.2)
  exact (inputAt_ar hX.wk.wk (ap hX hb hp).wk.wk (av hX hb hp).wk.wk (Tm.last C.more)).atTm
    (Tm.last C).wk

/-- Test membership of an `NMap` index in an `AMap` real. -/
theorem ATest.mem {X : Bits M}
    {f : Num M → Bits M → Bits M} {k : Num M → Bits M → Num M}
    (af : AMap X f) (nk : NMap X k) :
    ATest X (fun b p => f b p (k b p)) := by
  intro C b p hX hb hp
  apply nk.bind hX hb hp (P := fun z u => f (b z) (p z) u)
  exact (af hX hb hp).wk.atTm (Tm.last C)

/-- Test equality of two `NMap` selectors. -/
theorem ATest.eq {X : Bits M}
    {f g : Num M → Bits M → Num M}
    (nf : NMap X f) (ng : NMap X g) :
    ATest X (fun b p => f b p = g b p) := by
  intro C b p hX hb hp
  apply nf.bind hX hb hp (P := fun z u => u = g (b z) (p z))
  apply ng.bind hX.wk hb.wk hp.wk (P := fun (w : C.more.D) v => w.2 = v)
  exact Ar.eq (Tm.last C).wk (Tm.last C.more)

/-- A single bit read from the chosen catalogue entry is `Indexed` at level `d + 14`. -/
theorem indexed_choiceBit (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {K : Catalogue M} {H : Nat} (lib : Library X K H) (d : Nat)
    {x y : Num M → Bits M → Bits M} {b k : Num M → Bits M → Num M}
    (ax : AMap (bits X) x) (ay : AMap (bits X) y)
    (nb : NMap (bits X) b) (nk : NMap (bits X) k) :
    Indexed X (d + 14) (fun A t p =>
      ∃ s, Chooses K (bits X) d A (x t p) (y t p) (b t p) s ∧ K.val s (k t p)) := by
  have aFst : AMap (bits X) (fun _ p => fst p) :=
    fun hX ht hp => AMap.identity.fst hX ht hp
  have aSnd : AMap (bits X) (fun _ p => snd p) :=
    fun hX ht hp => AMap.identity.snd hX ht hp
  have nId : NMap (bits X) (fun t _ => t) :=
    fun hX ht hp hv => NMap.identity hX ht hp hv
  have hCh := indexed_chooses hm lib d
    (x := fun t p => x t (fst p)) (y := fun t p => y t (fst p))
    (b := fun t p => b t (fst p)) (s := fun _ p => snd p)
    (fun hX ht hp => ax.comp (g := fun t _ => t) (h := fun _ p => fst p)
      (fun hX ht hp hv => nId hX ht hp hv) (fun hX ht hp => aFst hX ht hp) hX ht hp)
    (fun hX ht hp => ay.comp (g := fun t _ => t) (h := fun _ p => fst p)
      (fun hX ht hp hv => nId hX ht hp hv) (fun hX ht hp => aFst hX ht hp) hX ht hp)
    (fun hX ht hp hv => nb.comp (g := fun t _ => t) (h := fun _ p => fst p)
      (fun hX ht hp hv => nId hX ht hp hv) (fun hX ht hp => aFst hX ht hp) hX ht hp hv)
    (fun hX ht hp => aSnd hX ht hp)
  have aVal : AMap (bits X) (fun _ p => K.val (snd p)) :=
    fun hX ht hp => aSnd.val lib.ok.readable hX ht hp
  have nkFst : NMap (bits X) (fun t p => k t (fst p)) :=
    fun hX ht hp hv => nk.comp (g := fun t _ => t) (h := fun _ p => fst p)
      (fun hX ht hp hv => nId hX ht hp hv) (fun hX ht hp => aFst hX ht hp) hX ht hp hv
  have hBit := indexed_ar hm
    (f := fun t p => K.val (snd p) (k t (fst p)))
    (fun hX ht hp => ATest.mem (f := fun _ p => K.val (snd p)) (k := fun t p => k t (fst p))
      aVal nkFst hX ht hp)
  have hEq : max (d + 10) 0 + 2 + 2 = d + 14 := by omega
  refine (hEq ▸ (hCh.both hm hBit).exSet hm).congr fun A _ t p _ => ?_
  simp only [fst_mix hm, snd_mix hm]
  exact ⟨fun ⟨s, _, hc, hk⟩ => ⟨s, hc, hk⟩, fun ⟨s, hc, hk⟩ => ⟨s, hc.1, hc, hk⟩⟩

/-- `readJump` over arithmetic parameter maps is `Indexed` at level `d + 16`. -/
theorem indexed_readJump (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {K : Catalogue M} {H : Nat} (lib : Library X K H) (d : Nat)
    {P V : Num M → Bits M → Bits M} {t : Num M → Bits M → Num M}
    (ap : AMap (bits X) P) (av : AMap (bits X) V) (nt : NMap (bits X) t) :
    Indexed X (d + 16) (fun A b p => readJump K (bits X) d A (P b p) (V b p) (t b p)) := by
  have ntL : NMap (bits X) (fun b p => numL (t b p)) := nt.left hm
  have ntLR : NMap (bits X) (fun b p => numR (numL (t b p))) := ntL.right hm
  have ni : NMap (bits X) (fun b p => numL (numL (t b p))) := ntL.left hm
  have nj : NMap (bits X) (fun b p => numL (numR (numL (t b p)))) := ntLR.left hm
  have nq : NMap (bits X) (fun b p => numR (numR (numL (t b p)))) := ntLR.right hm
  have nk : NMap (bits X) (fun b p => numR (t b p)) := nt.right hm
  have njq : NMap (bits X) (fun b p =>
      pair (numL (numR (numL (t b p)))) (numR (numR (numL (t b p))))) :=
    fun hX hb hp hv => NMap.pair
      (f := fun b p => numL (numR (numL (t b p))))
      (g := fun b p => numR (numR (numL (t b p)))) nj nq hX hb hp hv
  have nKey : NMap (bits X) (fun b p =>
      key (numL (numL (t b p))) (numL (numR (numL (t b p)))) (numR (numR (numL (t b p))))) :=
    fun hX hb hp hv => NMap.pair
      (f := fun b p => numL (numL (t b p)))
      (g := fun b p => pair (numL (numR (numL (t b p)))) (numR (numR (numL (t b p)))))
      ni njq hX hb hp hv
  have nShape : NMap (bits X) (fun b p =>
      pair
        (key (numL (numL (t b p))) (numL (numR (numL (t b p)))) (numR (numR (numL (t b p)))))
        (numR (t b p))) :=
    fun hX hb hp hv => NMap.pair
      (f := fun b p =>
        key (numL (numL (t b p))) (numL (numR (numL (t b p)))) (numR (numR (numL (t b p)))))
      (g := fun b p => numR (t b p)) nKey nk hX hb hp hv
  have hShape := indexed_ar hm
    (f := fun b p =>
      t b p = pair
        (key (numL (numL (t b p))) (numL (numR (numL (t b p)))) (numR (numR (numL (t b p)))))
        (numR (t b p)))
    (fun hX hb hp => ATest.eq (X := bits X) (f := t)
      (g := fun b p =>
        pair
          (key (numL (numL (t b p))) (numL (numR (numL (t b p)))) (numR (numR (numL (t b p)))))
          (numR (t b p)))
      nt nShape hX hb hp)
  have hBit := indexed_choiceBit hm lib d
    (x := fun b p => inputAt (bits X) (P b p) (V b p) (numL (numL (t b p))))
    (y := fun b p => inputAt (bits X) (P b p) (V b p) (numL (numR (numL (t b p)))))
    (b := fun b p => numR (numR (numL (t b p))))
    (k := fun b p => numR (t b p))
    (fun hX hb hp => AMap.inputAt (i := fun b p => numL (numL (t b p))) ap av ni hX hb hp)
    (fun hX hb hp => AMap.inputAt (i := fun b p => numL (numR (numL (t b p)))) ap av nj hX hb hp)
    (fun hX hb hp hv => nq hX hb hp hv)
    (fun hX hb hp hv => nk hX hb hp hv)
  have hEq : max 0 (d + 14) + 2 = d + 16 := by omega
  refine (hEq ▸ hShape.both hm hBit).congr fun A _ b p _ => ?_
  unfold readJump key
  constructor
  · rintro ⟨ht, s, hc, hk⟩
    exact ⟨_, _, _, _, ht, s, hc, hk⟩
  · rintro ⟨i, j, q, k, ht, s, hc, hk⟩
    have hi : numL (numL (t b p)) = i := by rw [ht, numL_pair hm, numL_pair hm]
    have hj : numL (numR (numL (t b p))) = j := by rw [ht, numL_pair hm, numR_pair hm, numL_pair hm]
    have hq : numR (numR (numL (t b p))) = q := by rw [ht, numL_pair hm, numR_pair hm, numR_pair hm]
    have hke : numR (t b p) = k := by rw [ht, numR_pair hm]
    exact ⟨by rw [hi, hj, hq, hke, ht], s, by rwa [hi, hj, hq], by rwa [hke]⟩

end TR0.Higher
