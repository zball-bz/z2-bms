import Ramified.Witnesses

/-!
# Coded union of a directed family of stage models

Defines `merged X B U`, a single real coding the union of the columns of all
stages `part U j` indexed by `j` with `B j`, defaulting to `X` on all column
indices not of the form `pair j k` with `B j`.

Main results:
- `merged_congr`: `merged X B U` depends only on `part U j` for `j` with `B j`.
- `rich_merged`: any `Rich X A` domain containing `B` and `U` contains
  `merged X B U`.
- `owns_merged`: assuming some `j ∈ B` owns `X`, the sets owned by
  `merged X B U` are precisely those owned by some `part U j` with `j ∈ B`.
- `merged_saturates`: if `B` is nonempty and directed with respect to
  ownership containment and each `part U j` (`j ∈ B`) owns `X` and saturates
  `A`, then `merged X B U` saturates `A`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair zero)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present Context ArithmeticMatrix Matrix)
open BMSBounds.RelativeChains (Domain)
open BMSBounds.Ramified (Saturates Rich Task mix fst snd fst_mix snd_mix)

variable {M : Structure.{0, 0, 0, 0} sig}

/-- Real coding the union of the columns of `part U j` over all `j` with `B j`,
defaulting to `X` on all column indices not of the form `pair j k` with `B j`. -/
def merged (X B U : Bits M) : Bits M := fun z =>
  ∃ l t, z = pair l t ∧
    ((∃ j k, l = pair j k ∧ B j ∧ part (part U j) k t) ∨
     ((¬∃ j k, l = pair j k ∧ B j) ∧ X t))

/-- `merged X B U` depends only on the stages `part U j` for `j` with `B j`. -/
theorem merged_congr {X B U V : Bits M}
    (e : ∀ j, B j → part U j = part V j) :
    merged X B U = merged X B V := by
  funext z
  apply propext
  unfold merged
  refine exists_congr fun l => exists_congr fun t => and_congr_right fun _ =>
    or_congr_left <| exists_congr fun j => exists_congr fun k =>
      and_congr_right fun _ => and_congr_right fun bj => ?_
  rw [e j bj]

private theorem mergedAr {C : Context M} {x b u : C.D → Bits M}
    (hx : C.V x) (hb : C.V b) (hu : C.V u) :
    C.V (fun v => merged (x v) (b v) (u v)) := by
  let zTm := Context.Tm.last C
  let lTm := Context.Tm.last C.more
  let tTm := Context.Tm.last C.more.more
  have hasStage : C.more.more.more.Ar
      (fun v => ∃ j k, v.1.2 = pair j k ∧ b v.1.1.1 j) := by
    let jTm := Context.Tm.last C.more.more.more
    let kTm := Context.Tm.last C.more.more.more.more
    refine Context.Ar.ex <| Context.Ar.ex ?_
    exact Context.Ar.and
      (Context.Ar.eq lTm.wk.wk.wk (jTm.wk.pair kTm))
      (hb.wk.wk.wk.wk.wk.atTm jTm.wk)
  have inStage : C.more.more.more.Ar
      (fun v => ∃ j k, v.1.2 = pair j k ∧ b v.1.1.1 j ∧
        part (part (u v.1.1.1) j) k v.2) := by
    let jTm := Context.Tm.last C.more.more.more
    let kTm := Context.Tm.last C.more.more.more.more
    refine Context.Ar.ex <| Context.Ar.ex ?_
    refine Context.Ar.and (Context.Ar.eq lTm.wk.wk.wk (jTm.wk.pair kTm)) ?_
    refine Context.Ar.and (hb.wk.wk.wk.wk.wk.atTm jTm.wk) ?_
    exact ((hu.wk.wk.wk.wk.wk.part jTm.wk).part kTm).atTm tTm.wk.wk
  unfold Context.V merged
  refine Context.Ar.ex <| Context.Ar.ex ?_
  refine Context.Ar.and (Context.Ar.eq zTm.wk.wk (lTm.wk.pair tTm)) ?_
  exact Context.Ar.or inStage (Context.Ar.and (Context.Ar.neg hasStage) (hx.wk.wk.wk.atTm tTm))

/-- Any domain satisfying `Rich X A` that contains `B` and `U` also contains
`merged X B U`. -/
theorem rich_merged {n : Nat} {X B U : Bits M} {A : Domain M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (r : Rich X A) (b : A B) (u : A U) :
    A (merged X B U) := by
  let F : Matrix M := fun _ q v => ∀ z, v z ↔ merged X (fst q) (snd q) z
  have ar : ArithmeticMatrix X F := fun hX _ hq hv =>
    Context.Ar.all <| hv.iff <|
      mergedAr hX (hq.part (Context.Tm.number _ 0)) (hq.part (Context.Tm.number _ 1))
  obtain ⟨XR, hXR⟩ := r.real r.seed
  obtain ⟨QR, hQR⟩ := r.real (r.join b u)
  let z0 := zero M
  obtain ⟨C, ⟨x0⟩, hX, hQ, _, _, _, _⟩ := Context.parameters XR QR z0 z0 z0 z0
  have hM : C.V (fun _ => merged (bits XR) (fst (bits QR)) (snd (bits QR))) :=
    mergedAr hX (hQ.part (Context.Tm.number _ 0)) (hQ.part (Context.Tm.number _ 1))
  obtain ⟨W, hW⟩ := hM.realize hm x0
  have hfW : F z0 (mix B U) (bits W) := fun z => by
    rw [hW, hXR, hQR, fst_mix hm, snd_mix hm]
  obtain ⟨v, hv, hfv⟩ := r.choose (r.join b u) ar z0 ⟨bits W, ⟨W, rfl⟩, hfW⟩
  have heq : v = merged X B U := by
    funext z
    apply propext
    simpa [fst_mix hm, snd_mix hm] using hfv z
  exact heq ▸ hv

private theorem part_merged_iff {n : Nat} {X B U : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n)) (l t : Num M) :
    part (merged X B U) l t ↔
      (∃ j k, l = pair j k ∧ B j ∧ part (part U j) k t) ∨
      ((¬∃ j k, l = pair j k ∧ B j) ∧ X t) := by
  change (∃ l' t', pair l t = pair l' t' ∧
    ((∃ j k, l' = pair j k ∧ B j ∧ part (part U j) k t') ∨
     ((¬∃ j k, l' = pair j k ∧ B j) ∧ X t'))) ↔ _
  constructor
  · rintro ⟨l', t', heq, h⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq
    exact h
  · intro h
    exact ⟨l, t, rfl, h⟩

private theorem part_merged_stage {n : Nat} {X B U : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n)) {j k : Num M} (bj : B j) :
    part (merged X B U) (pair j k) = part (part U j) k := by
  funext t
  apply propext
  rw [part_merged_iff hm]
  constructor
  · rintro (⟨j', k', heq, _, ht⟩ | ⟨hn, _⟩)
    · obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq
      exact ht
    · exact (hn ⟨j, k, rfl, bj⟩).elim
  · intro ht
    exact .inl ⟨j, k, rfl, bj, ht⟩

private theorem part_merged_default {n : Nat} {X B U : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n)) {l : Num M}
    (hn : ¬∃ j k, l = pair j k ∧ B j) :
    part (merged X B U) l = X := by
  funext t
  apply propext
  rw [part_merged_iff hm]
  constructor
  · rintro (⟨j, k, heq, bj, _⟩ | ⟨_, ht⟩)
    · exact (hn ⟨j, k, heq, bj⟩).elim
    · exact ht
  · intro ht
    exact .inr ⟨hn, ht⟩

/-- Assuming some stage indexed by `B` owns `X`, the sets owned by
`merged X B U` are exactly those owned by some stage `part U j` with `B j`. -/
theorem owns_merged {n : Nat} {X B U : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (base : ∃ j, B j ∧ owns (part U j) X) (Y : Bits M) :
    owns (merged X B U) Y ↔ ∃ j, B j ∧ owns (part U j) Y := by
  constructor
  · rintro ⟨l, rfl⟩
    by_cases h : ∃ j k, l = pair j k ∧ B j
    · obtain ⟨j, k, rfl, bj⟩ := h
      refine ⟨j, bj, k, ?_⟩
      exact (part_merged_stage hm bj).symm
    · rw [part_merged_default hm h]
      exact base
  · rintro ⟨j, bj, k, rfl⟩
    exact ⟨pair j k, part_merged_stage hm bj⟩

/-- If `B` is nonempty and directed under ownership containment, and every
stage `part U j` with `B j` owns `X` and saturates `A`, then `merged X B U`
saturates `A`. -/
theorem merged_saturates {n h : Nat} {A : Domain M} {X B U : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (ne : ∃ j, B j)
    (st : ∀ j, B j → owns (part U j) X ∧ Saturates X h (owns (part U j)) A)
    (dir : ∀ i j, B i → B j → ∃ k, B k ∧
      (∀ Y, owns (part U i) Y → owns (part U k) Y) ∧
      (∀ Y, owns (part U j) Y → owns (part U k) Y)) :
    Saturates X h (owns (merged X B U)) A := by
  have base : ∃ j, B j ∧ owns (part U j) X := by
    obtain ⟨j, bj⟩ := ne
    exact ⟨j, bj, (st j bj).1⟩
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨j, bj, hj⟩ := (owns_merged hm base w).mp hw
    exact (st j bj).2.1 hj
  · intro x hx y hy b ok
    obtain ⟨i, bi, hi⟩ := (owns_merged hm base x).mp hx
    obtain ⟨j, bj, hj⟩ := (owns_merged hm base y).mp hy
    obtain ⟨k, bk, ik, jk⟩ := dir i j bi bj
    obtain ⟨w, kw, tw⟩ := (st k bk).2.2 x (ik x hi) y (jk y hj) b ok
    exact ⟨w, (owns_merged hm base w).mpr ⟨k, bk, kw⟩, tw⟩

end TR0.LowerBound
