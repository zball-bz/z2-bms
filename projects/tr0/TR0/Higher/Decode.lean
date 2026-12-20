import TR0.Higher.ProductOrder
import TR0.Higher.Domain

/-!
# Decoding stage histories from product-order solutions

Defines `answer`, `stage`, and `decode` over the product domain `blocks D`
with lexicographic order `blockOrder R`. Proves column projections
(`part_stage`, `part_decode`), ownership characterization (`owns_stage_iff`),
uniform arithmeticity and presence (`stage_ar`, `decode_ar`, `decode_present`),
invariance of decoded histories under block-zero slicing (`decode_slice`),
domain closure for decoded histories (`owns_decoded_history`), and preservation
of earlier answers under slicing (`answer_previous`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits part owns Present Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (Domain)
open TR0.LowerBound (before «prefix» part_prefix)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- The negated answer column stored at `(i, l, k)` in a product table `F`. -/
def answer (F : Bits M) (i l k : Num M) : Bits M :=
  fun z => ¬ F (pair (pair i l) (pair k z))

/-- The stage real at block `i`, placing `answer F i (numL w) (numR w)` in column `w`. -/
def stage (F : Bits M) (i : Num M) : Bits M :=
  fun z => ∃ w t, z = pair w t ∧ answer F i (numL w) (numR w) t

/-- The decoded sequence placing `stage F i` in column `i`. -/
def decode (F : Bits M) : Bits M :=
  fun z => ∃ i k, z = pair i k ∧ stage F i k

/-- Column `w` of `stage F i` is `answer F i (numL w) (numR w)`. -/
theorem part_stage (hm : Theory.Models M (BMSBounds.theory n))
    {F : Bits M} {i w : Num M} :
    part (stage F i) w = answer F i (numL w) (numR w) := by
  funext t
  apply propext
  change (∃ w' t', pair w t = pair w' t' ∧ answer F i (numL w') (numR w') t') ↔
    answer F i (numL w) (numR w) t
  constructor
  · rintro ⟨w', t', heq, h⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq
    exact h
  · intro h
    exact ⟨w, t, rfl, h⟩

/-- `stage F i` owns precisely the answers `answer F i l k`. -/
theorem owns_stage_iff (hm : Theory.Models M (BMSBounds.theory n))
    {F : Bits M} {i : Num M} {Y : Bits M} :
    owns (stage F i) Y ↔ ∃ l k, answer F i l k = Y := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨numL w, numR w, (part_stage hm).symm.trans hw⟩
  · rintro ⟨l, k, h⟩
    refine ⟨pair l k, ?_⟩
    rw [part_stage hm, numL_pair hm, numR_pair hm, h]

/-- Column `i` of `decode F` is `stage F i`. -/
theorem part_decode (hm : Theory.Models M (BMSBounds.theory n))
    {F : Bits M} {i : Num M} :
    part (decode F) i = stage F i := by
  funext k
  apply propext
  change (∃ i' k', pair i k = pair i' k' ∧ stage F i' k') ↔ stage F i k
  constructor
  · rintro ⟨i', k', heq, h⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq
    exact h
  · intro h
    exact ⟨i, k, rfl, h⟩

/-- `stage` is uniformly arithmetic in a varying table `F` and block index `i`. -/
theorem stage_ar (hm : Theory.Models M (BMSBounds.theory n))
    {C : Context M} {F : C.D → Bits M} {i : C.D → Num M}
    (hF : C.V F) (hi : C.Tm i) :
    C.V (fun p => stage (F p) (i p)) := by
  have hX : ∀ {D : Context M}, D.V (fun _ _ => False) := fun {D} => Ar.false D.more
  have nL : NMap (fun _ => False) (fun b _ => numL b) := NMap.identity.left hm
  have nR : NMap (fun _ => False) (fun b _ => numR b) := NMap.identity.right hm
  unfold Context.V stage answer
  refine Ar.ex (Ar.ex ?_)
  let D := C.more.more.more
  let zTm : D.Tm (fun v => v.1.1.2) := (Tm.last C).wk.wk
  let wTm : D.Tm (fun v => v.1.2) := (Tm.last C.more).wk
  let tTm : D.Tm (fun v => v.2) := Tm.last C.more.more
  refine (Ar.eq zTm (wTm.pair tTm)).and ?_
  apply nL.bind hX wTm hX
    (P := fun (v : D.D) l => ¬ F v.1.1.1 (pair (pair (i v.1.1.1) l) (pair (numR v.1.2) v.2)))
  apply nR.bind hX wTm.wk hX
    (P := fun (v : D.more.D) r => ¬ F v.1.1.1.1 (pair (pair (i v.1.1.1.1) v.2) (pair r v.1.2)))
  exact (hF.wk.wk.wk.wk.wk.atTm
    ((hi.wk.wk.wk.wk.wk.pair (Tm.last D).wk).pair
      ((Tm.last D.more).pair tTm.wk.wk))).neg

/-- `decode` is uniformly arithmetic in a varying table `F`. -/
theorem decode_ar (hm : Theory.Models M (BMSBounds.theory n))
    {C : Context M} {F : C.D → Bits M} (hF : C.V F) :
    C.V (fun p => decode (F p)) := by
  unfold Context.V decode
  refine Ar.ex (Ar.ex ?_)
  let zTm : C.more.more.more.Tm (fun v => v.1.1.2) := (Tm.last C).wk.wk
  let iTm : C.more.more.more.Tm (fun v => v.1.2) := (Tm.last C.more).wk
  let kTm : C.more.more.more.Tm (fun v => v.2) := Tm.last C.more.more
  exact (Ar.eq zTm (iTm.pair kTm)).and ((stage_ar hm hF.wk.wk.wk iTm).atTm kTm)

/-- Comprehension gives presence of `decode F` for present `F`. -/
theorem decode_present (hm : Theory.Models M (BMSBounds.theory n))
    {F : Bits M} (pf : Present F) :
    Present (decode F) := by
  obtain ⟨C, ⟨w⟩, vF, _⟩ := room (zero M) (zero M) (zero M) pf pf pf pf
  exact V.realize hm (decode_ar hm vF) w

/-- Decoding `F` agrees on all blocks strictly preceding `i` with decoding the
slice of `F` at `(i, 0)` along `(blocks D, blockOrder R)`. -/
theorem decode_slice (hm : Theory.Models M (BMSBounds.theory n))
    {D R F : Bits M} {i : Num M} :
    «prefix» (before D R i) (decode F) =
      «prefix» (before D R i) (decode (slice (blocks D) (blockOrder R) F (pair i (zero M)))) := by
  funext z
  apply propext
  unfold «prefix»
  refine exists_congr fun j => exists_congr fun t =>
    and_congr_right fun _ => and_congr_right fun hj => ?_
  rw [part_decode hm, part_decode hm]
  unfold stage answer
  refine exists_congr fun w => exists_congr fun s =>
    and_congr_right fun _ => not_congr ?_
  exact (block_slice_read hm hj).symm

/-- Any `Rich X A` domain containing `D`, `R`, and the slice of `F` at `(i, 0)`
also contains the decoded predecessor history `«prefix» (before D R i) (decode F)`. -/
theorem owns_decoded_history (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M} (r : Rich X A)
    {D R F : Bits M} {i : Num M}
    (hD : A D) (hR : A R)
    (hS : A (slice (blocks D) (blockOrder R) F (pair i (zero M)))) :
    A («prefix» (before D R i) (decode F)) := by
  rw [decode_slice hm]
  have ad : AMap X (fun _ p => decode p) := fun _ _ hp => decode_ar hm hp
  exact slice_mem hm r hD hR (ad.mem hm r hS (zero M)) i

/-- Slicing `F` at `(j, m)` preserves `answer F i l k` whenever `(i, l)`
strictly precedes `(j, m)` in `(blocks D, blockOrder R)`. -/
theorem answer_previous (hm : Theory.Models M (BMSBounds.theory n))
    {D R F : Bits M} {j m i l k : Num M}
    (h : before (blocks D) (blockOrder R) (pair j m) (pair i l)) :
    answer (slice (blocks D) (blockOrder R) F (pair j m)) i l k = answer F i l k := by
  funext z
  apply propext
  unfold answer
  exact not_congr (Iff.of_eq (congrFun (part_prefix hm (U := F) h) (pair k z)))

end TR0.Higher
