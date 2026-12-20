import TR0.Lower.History
import TR0.Lower.Union

/-!
# Transfinite reflection chains and the first-level chain

Defines the `Chain` predicate packaging a uniform `U`-coded sequence of
reflection models over an internal order `(D, R)` with seed `X`, packed
parameter `P`, internal predecessor slices `before D R i`, owned history
prefixes `«prefix» (before D R i) U`, and stagewise `Saturates` over an
ambient domain `A`.

Main results:
- `Chain`: structure bundling stagewise reflection, ownership, and history
  prefix conditions without requiring `A (part U i)`.
- `Chain.rich`, `Chain.eligible`, `Chain.correct`: generic stagewise
  properties for any `Rich X A` ambient domain.
- `Chain.owns_earlier`, `Chain.inclusion`: stagewise ownership of earlier
  stages and monotonicity of owned columns along `graph R`.
- `first_chain`: constructs a level-1 `Chain` over `Present` for any internal
  strict well-order `(D, R)` and parameters `X, P` in any model of
  `TR0.theory n` (`1 ≤ n`).
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real)
open FormalEndpoint (number)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present)
open BMSBounds.RelativeChains (graph Domain eligible)
open BMSBounds.Ramified (Correct Saturates Rich goodCode mix fst_mix snd_mix present_mix)
open BMSBounds.Ramified.First (agenda)

variable {M : Structure.{0, 0, 0, 0} sig} {n h : Nat}

/-- A coded transfinite chain `U` along `(D, R)` over seed `X`, parameter `P`,
and ambient domain `A`. Each stage `part U i` (`D i`) is `Present`, owns `X`,
`P`, the predecessor slice `before D R i`, and the decoded history prefix
`«prefix» (before D R i) U`, and saturates `A` at height `h`. -/
structure Chain (X : Bits M) (h : Nat) (A : Domain M) (D R P U : Bits M) : Prop where
  real : Present U
  stage : ∀ i, D i → Present (part U i)
  seed : ∀ i, D i → owns (part U i) X
  parameter : ∀ i, D i → owns (part U i) P
  pred : ∀ i, D i → owns (part U i) (before D R i)
  history : ∀ i, D i → owns (part U i) («prefix» (before D R i) U)
  sat : ∀ i, D i → Saturates X h (owns (part U i)) A

section Generic

variable {X D R P U : Bits M} {A : Domain M}
  (hm' : Theory.Models M (BMSBounds.theory n)) (a : Rich X A)
  (c : Chain X h A D R P U)

include hm' a c

/-- Every stage of a `Chain` over a `Rich X A` ambient domain owns a `Rich`
family over `X`. -/
theorem Chain.rich {i : Num M} (hi : D i) :
    Rich X (owns (part U i)) :=
  (c.sat i hi).rich hm' a (c.seed i hi)

/-- Every stage of a `Chain` over a `Rich X A` ambient domain is eligible. -/
theorem Chain.eligible {i : Num M} (hi : D i) :
    eligible X (part U i) :=
  (goodCode hm' (c.sat i hi) a (c.seed i hi)).1

/-- Every stage of a `Chain` over a `Rich X A` ambient domain is correct at
height `h`. -/
theorem Chain.correct {i : Num M} (hi : D i) :
    Correct X h A (part U i) :=
  (goodCode hm' (c.sat i hi) a (c.seed i hi)).2

/-- Any stage `i ∈ D` owns every strictly earlier stage `part U j`
(`j ∈ D`, `graph R j i`) via column projection from its owned history prefix. -/
theorem Chain.owns_earlier {i j : Num M} (hi : D i) (hj : D j) (hji : graph R j i) :
    owns (part U i) (part U j) := by
  have hp := (c.rich hm' a hi).project hm' (c.history i hi) j
  rwa [part_prefix hm' (show before D R i j from ⟨hj, hji⟩)] at hp

/-- Every column owned by an earlier stage `part U j` is also owned by any
later stage `part U i` (`i, j ∈ D`, `graph R j i`). -/
theorem Chain.inclusion {i j : Num M} (hi : D i) (hj : D j) (hji : graph R j i)
    {Y : Bits M} (hY : owns (part U j) Y) :
    owns (part U i) Y := by
  obtain ⟨k, rfl⟩ := hY
  exact (c.rich hm' a hi).project hm' (c.owns_earlier hm' a hi hj hji) k

end Generic

/-- Constructs a level-1 `Chain` over `Present` along any internal strict
well-order `(D, R)` with seed `X` and parameter `P` inside any model of
`TR0.theory n` (`1 ≤ n`). Packs `Q := mix P (mix D R)` into the `first_access`
parameter so every stage recovers `P`, `D`, `R`, `before D R i`, and the
history prefix internally via `rich_before` and `rich_prefix`. -/
theorem first_chain
    (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (D R X P : Real M) (hwo : InternalWO D R) :
    ∃ U : Real M, Chain (bits X) 1 Present (bits D) (bits R) (bits P) (bits U) := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  obtain ⟨Q, hQ⟩ :=
    present_mix hm' (show Present (bits P) from ⟨P, rfl⟩)
      (present_mix hm' (show Present (bits D) from ⟨D, rfl⟩)
        (show Present (bits R) from ⟨R, rfl⟩))
  obtain ⟨a, K, U, hU, hstage⟩ := first_access hm hn D R X Q hwo
  refine ⟨U, ⟨U, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (hstage i hi).1
  · intro i hi
    exact (hstage i hi).2.1.2
  · intro i hi
    obtain ⟨_, _, _, _, hrich, hownQ, _, _⟩ := hstage i hi
    rw [hQ] at hownQ
    exact fst_mix hm' (bits P) (mix (bits D) (bits R)) ▸
      hrich.project hm' hownQ (number M 0)
  · intro i hi
    obtain ⟨_, _, _, _, hrich, hownQ, _, _⟩ := hstage i hi
    rw [hQ] at hownQ
    have hownDR : owns (part (bits U) i) (mix (bits D) (bits R)) :=
      snd_mix hm' (bits P) (mix (bits D) (bits R)) ▸
        hrich.project hm' hownQ (number M 1)
    have hownD : owns (part (bits U) i) (bits D) :=
      fst_mix hm' (bits D) (bits R) ▸
        hrich.project hm' hownDR (number M 0)
    have hownR : owns (part (bits U) i) (bits R) :=
      snd_mix hm' (bits D) (bits R) ▸
        hrich.project hm' hownDR (number M 1)
    exact rich_before hm' hrich hownD hownR i
  · intro i hi
    obtain ⟨_, _, _, _, hrich, hownQ, _, Z, hownZ, hZ⟩ := hstage i hi
    rw [hQ] at hownQ
    have hownDR : owns (part (bits U) i) (mix (bits D) (bits R)) :=
      snd_mix hm' (bits P) (mix (bits D) (bits R)) ▸
        hrich.project hm' hownQ (number M 1)
    have hownD : owns (part (bits U) i) (bits D) :=
      fst_mix hm' (bits D) (bits R) ▸
        hrich.project hm' hownDR (number M 0)
    have hownR : owns (part (bits U) i) (bits R) :=
      snd_mix hm' (bits D) (bits R) ▸
        hrich.project hm' hownDR (number M 1)
    have hownB : owns (part (bits U) i) (before (bits D) (bits R) i) :=
      rich_before hm' hrich hownD hownR i
    refine rich_prefix hm' hn hrich hownZ hownB ?_ ?_
    · intro j ⟨hjD, hjR⟩
      obtain ⟨_, _, _, _, _, _, ⟨Y, htab⟩, _⟩ := hstage j hjD
      refine ⟨agenda (bits X) (mix (bits Q) (bits Y)) a, ?_⟩
      rwa [hZ j hjD hjR]
    · intro j ⟨hjD, hjR⟩
      rw [hU j, hZ j hjD hjR]
  · intro i hi
    exact (hstage i hi).2.2.2.1

end TR0.LowerBound
