import TR0.Lower.Chain

/-!
# Limit anchors along coded transfinite reflection chains

Defines the predecessor-union anchor `anchor X D R U i := merged X (before D R i) U`
for a coded chain `U` along `(D, R)` over seed `X`, and proves stagewise
ownership, exact column characterization, saturation, eligibility, correctness,
and same-column test agreement across stages and limit anchors.

Main results:
- `anchor`: predecessor-union real `merged X (before D R i) U`.
- `Chain.owns_anchor`: every stage `i ∈ D` owns its own anchor.
- `Chain.owns_earlier_anchor`: every stage `i ∈ D` owns the anchor of any
  strictly earlier stage `j ∈ D` (`graph R j i`).
- `Chain.anchor_iff`: at any stage `i ∈ D` with a strict predecessor, the sets
  owned by `anchor X D R U i` are precisely those owned by some strictly earlier
  stage `part U j`.
- `Chain.anchor_saturates`, `Chain.anchor_eligible`, `Chain.anchor_correct`:
  under comparability on `D`, every nonempty-predecessor anchor saturates `A`
  at height `h`, is eligible over `X`, and is `Correct X h A`.
- `Chain.stage_tests_agree`, `Chain.anchor_stage_tests_agree`,
  `Chain.anchor_tests_agree`: same-column test agreement via `Correct.link`.
- `first_chain_with_anchors`: packages `first_chain` with anchor ownership,
  eligibility, correctness, and exact column characterization using
  `InternalWO` comparability.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member below)
open FormalEndpoint (number)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present)
open BMSBounds.RelativeChains (graph Domain eligible tests)
open BMSBounds.Ramified (Correct Saturates Rich goodCode present_rich)

variable {M : Structure.{0, 0, 0, 0} sig} {n h : Nat}

/-- Coded union of all strict predecessor stages `part U j` (`before D R i j`)
along `(D, R)` over seed `X`, defaulting to `X` outside indexed predecessor
columns. -/
def anchor (X D R U : Bits M) (i : Num M) : Bits M :=
  merged X (before D R i) U

section Generic

variable {X D R P U : Bits M} {A : Domain M}
  (hm' : Theory.Models M (BMSBounds.theory n)) (a : Rich X A)
  (c : Chain X h A D R P U)

include hm' a c

/-- Every stage `i ∈ D` owns its predecessor-union anchor `anchor X D R U i`,
formed internally from its owned predecessor slice and history prefix. -/
theorem Chain.owns_anchor {i : Num M} (hi : D i) :
    owns (part U i) (anchor X D R U i) := by
  have hmem : owns (part U i) (merged X (before D R i) («prefix» (before D R i) U)) :=
    rich_merged hm' (c.rich hm' a hi) (c.pred i hi) (c.history i hi)
  have heq : merged X (before D R i) («prefix» (before D R i) U) = anchor X D R U i :=
    merged_congr fun _ hj => part_prefix hm' hj
  exact heq ▸ hmem

/-- Every stage `i ∈ D` owns the anchor of every strictly earlier stage `j ∈ D`
(`graph R j i`). -/
theorem Chain.owns_earlier_anchor {i j : Num M} (hi : D i) (hj : D j) (hji : graph R j i) :
    owns (part U i) (anchor X D R U j) :=
  c.inclusion hm' a hi hj hji (c.owns_anchor hm' a hj)

omit a in
/-- At any stage `i ∈ D` with a strict predecessor, the sets owned by
`anchor X D R U i` are precisely those owned by some strictly earlier stage
`part U j` (`before D R i j`). -/
theorem Chain.anchor_iff {i : Num M} (hi : D i)
    (hne : ∃ j, before D R i j) (Y : Bits M) :
    owns (anchor X D R U i) Y ↔ ∃ j, before D R i j ∧ owns (part U j) Y := by
  have _ := hi
  obtain ⟨j, hj⟩ := hne
  exact owns_merged hm' ⟨j, hj, c.seed j hj.1⟩ Y

/-- Under comparability of `graph R` on `D`, the anchor at any stage `i ∈ D`
with a strict predecessor saturates `A` at height `h`. -/
theorem Chain.anchor_saturates {i : Num M} (hi : D i)
    (hne : ∃ j, before D R i j)
    (cmp : ∀ j k, D j → D k → graph R j k ∨ j = k ∨ graph R k j) :
    Saturates X h (owns (anchor X D R U i)) A := by
  have _ := hi
  refine merged_saturates hm' hne (fun j hj => ⟨c.seed j hj.1, c.sat j hj.1⟩) ?_
  intro j k hj hk
  rcases cmp j k hj.1 hk.1 with hjk | rfl | hkj
  · exact ⟨k, hk, fun _ hY => c.inclusion hm' a hk.1 hj.1 hjk hY, fun _ hY => hY⟩
  · exact ⟨j, hj, fun _ hY => hY, fun _ hY => hY⟩
  · exact ⟨j, hj, fun _ hY => hY, fun _ hY => c.inclusion hm' a hj.1 hk.1 hkj hY⟩

private theorem Chain.anchor_good {i : Num M} (hi : D i)
    (hne : ∃ j, before D R i j)
    (cmp : ∀ j k, D j → D k → graph R j k ∨ j = k ∨ graph R k j) :
    BMSBounds.RelativeChains.eligible X (anchor X D R U i) ∧ Correct X h A (anchor X D R U i) := by
  obtain ⟨j, hj⟩ := hne
  have hbase : owns (anchor X D R U i) X :=
    (c.anchor_iff hm' hi ⟨j, hj⟩ X).mpr ⟨j, hj, c.seed j hj.1⟩
  exact goodCode hm' (c.anchor_saturates hm' a hi ⟨j, hj⟩ cmp) a hbase

/-- Under comparability of `graph R` on `D`, the anchor at any stage `i ∈ D`
with a strict predecessor is eligible over `X`. -/
theorem Chain.anchor_eligible {i : Num M} (hi : D i)
    (hne : ∃ j, before D R i j)
    (cmp : ∀ j k, D j → D k → graph R j k ∨ j = k ∨ graph R k j) :
    BMSBounds.RelativeChains.eligible X (anchor X D R U i) :=
  (c.anchor_good hm' a hi hne cmp).1

/-- Under comparability of `graph R` on `D`, the anchor at any stage `i ∈ D`
with a strict predecessor is `Correct X h A`. -/
theorem Chain.anchor_correct {i : Num M} (hi : D i)
    (hne : ∃ j, before D R i j)
    (cmp : ∀ j k, D j → D k → graph R j k ∨ j = k ∨ graph R k j) :
    Correct X h A (anchor X D R U i) :=
  (c.anchor_good hm' a hi hne cmp).2

/-- Any two stages in `D` agree on height-`h` tests over every shared column. -/
theorem Chain.stage_tests_agree {i j k e : Num M} {Y : Bits M}
    (hi : D i) (hj : D j) (hk : below k (number M h))
    (hYi : owns (part U i) Y) (hYj : owns (part U j) Y) :
    tests X h (owns (part U i)) k e Y ↔ tests X h (owns (part U j)) k e Y :=
  (c.correct hm' a hi).link (c.correct hm' a hj) k hk e hYi hYj

/-- Under comparability of `graph R` on `D`, any nonempty-predecessor anchor
and any stage in `D` agree on height-`h` tests over every shared column. -/
theorem Chain.anchor_stage_tests_agree {i j k e : Num M} {Y : Bits M}
    (hj : D j) (hnej : ∃ l, before D R j l)
    (cmp : ∀ p q, D p → D q → graph R p q ∨ p = q ∨ graph R q p)
    (hi : D i) (hk : below k (number M h))
    (hYj : owns (anchor X D R U j) Y) (hYi : owns (part U i) Y) :
    tests X h (owns (anchor X D R U j)) k e Y ↔ tests X h (owns (part U i)) k e Y :=
  (c.anchor_correct hm' a hj hnej cmp).link (c.correct hm' a hi) k hk e hYj hYi

/-- Under comparability of `graph R` on `D`, any two nonempty-predecessor
anchors agree on height-`h` tests over every shared column. -/
theorem Chain.anchor_tests_agree {i j k e : Num M} {Y : Bits M}
    (hi : D i) (hnei : ∃ l, before D R i l)
    (hj : D j) (hnej : ∃ l, before D R j l)
    (cmp : ∀ p q, D p → D q → graph R p q ∨ p = q ∨ graph R q p)
    (hk : below k (number M h))
    (hYi : owns (anchor X D R U i) Y) (hYj : owns (anchor X D R U j) Y) :
    tests X h (owns (anchor X D R U i)) k e Y ↔ tests X h (owns (anchor X D R U j)) k e Y :=
  (c.anchor_correct hm' a hi hnei cmp).link
    (c.anchor_correct hm' a hj hnej cmp) k hk e hYi hYj

end Generic

/-- Level-1 `Chain` along any internal strict well-order `(D, R)` in a model
of `TR0.theory n` (`1 ≤ n`), equipped with stagewise anchor ownership and, at
every stage with a strict predecessor, anchor eligibility, correctness over
`Present`, and exact column characterization. -/
theorem first_chain_with_anchors
    (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (D R X P : Real M) (hwo : InternalWO D R) :
    ∃ U : Real M,
      Chain (bits X) 1 Present (bits D) (bits R) (bits P) (bits U) ∧
      ∀ i, member i D →
        owns (part (bits U) i) (anchor (bits X) (bits D) (bits R) (bits U) i) ∧
        ((∃ j, before (bits D) (bits R) i j) →
          eligible (bits X) (anchor (bits X) (bits D) (bits R) (bits U) i) ∧
          Correct (bits X) 1 Present (anchor (bits X) (bits D) (bits R) (bits U) i) ∧
          ∀ Y, owns (anchor (bits X) (bits D) (bits R) (bits U) i) Y ↔
            ∃ j, before (bits D) (bits R) i j ∧ owns (part (bits U) j) Y) := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  have a : Rich (bits X) Present := present_rich hm' ⟨X, rfl⟩
  have cmp : ∀ j k, bits D j → bits D k →
      graph (bits R) j k ∨ j = k ∨ graph (bits R) k j := by
    intro j k hj hk
    rcases hwo.2.2.1 j k hj hk with rfl | hjk | hkj
    · exact .inr (.inl rfl)
    · exact .inl hjk
    · exact .inr (.inr hkj)
  obtain ⟨U, c⟩ := first_chain hm hn D R X P hwo
  refine ⟨U, c, fun i hi => ⟨c.owns_anchor hm' a hi, fun hne => ?_⟩⟩
  exact ⟨c.anchor_eligible hm' a hi hne cmp,
    c.anchor_correct hm' a hi hne cmp,
    c.anchor_iff hm' hi hne⟩

end TR0.LowerBound
