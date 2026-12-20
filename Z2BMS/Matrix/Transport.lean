import SmallStegert.Matrix.Geometry
import Z2BMS.Matrix.Rank

/-!
# Strengthened fork and site transport

- `fork_all`: strengthens `SSO.fork` so that every copy `j ≤ n` (not only the
  final copy `n`) preserves all prefix ancestor edges inside one strictly smaller
  array `B`. Adapted from `copy_shift`, `toSlot`, `fork_at`, `fork_route`, and
  `fork` in `SmallStegert.Matrix.Geometry`
  (`.lake/packages/small_stegert/SmallStegert/Matrix/Geometry.lean`).
- `Site`, `Carry`, `Visit`, `Jump`: relational transport interfaces over
  `SSO.Arr`, `SSO.Edge`, and `Z2BMS.Matrix.rank`, with composition lemmas and
  the `jump` theorem derived from `SSO.fork` at copy index `0`.
-/

set_option autoImplicit false

open YesMetaZFC.BMS StabilityFrame Item1IntrinsicGeometry Item1IntrinsicExpose
open Item1Reduction.Copy Item1RankedReference

namespace Z2BMS.Matrix

/-- Copy `j + 1` of `ExpansionContext.copyColumn` agrees with `SSO.shift`.
Adapted from `copy_shift` in `SmallStegert.Matrix.Geometry`
(`.lake/packages/small_stegert/SmallStegert/Matrix/Geometry.lean`). -/
private theorem copy_shift {v : ValidArray} (c : ExpansionContext v)
    (j x : Nat) : copyColumn c (j + 1) x = SSO.shift c.parentColumn c.lastIndex j x := by
  unfold copyColumn SSO.shift
  split
  · rfl
  · have h := c.parentColumn_lt_lastIndex
    rw [ExpansionContext.copyPosition, ExpansionContext.copyStart, Nat.succ_mul]
    unfold ExpansionContext.blockLength
    omega

/-- Represent any column strictly below `c.lastIndex` as a `Slot c`.
Adapted from `toSlot` in `SmallStegert.Matrix.Geometry`
(`.lake/packages/small_stegert/SmallStegert/Matrix/Geometry.lean`). -/
private theorem toSlot {v : ValidArray} (c : ExpansionContext v)
    {x : Nat} (h : x < c.lastIndex) :
    ∃ u : Slot c, place c 0 u = x ∧ ∀ j, place c j u = copyColumn c j x := by
  by_cases left : x < c.parentColumn
  · exact ⟨.inl ⟨x, left⟩, rfl, fun _ => by simp [place, copyColumn, left]⟩
  · let k : Fin c.blockLength :=
      ⟨x - c.parentColumn, by unfold ExpansionContext.blockLength; omega⟩
    exact ⟨.inr k, by simp [place, k, Nat.add_sub_of_le (Nat.le_of_not_gt left)],
      fun _ => by simp [place, copyColumn, left, k]⟩

/-- Expansion at a pivot yields `SSO.Fork` together with edge preservation in
every copy `j ≤ n`. Adapted from `fork_at` in `SmallStegert.Matrix.Geometry`
(`.lake/packages/small_stegert/SmallStegert/Matrix/Geometry.lean`), applying
`Item1RankedReference.ancestor_after_copy` at index `j + 1` for each `j ≤ n`. -/
private theorem fork_all_at {w : World} {i addr : Nat} (v : Pivot w i addr) (n : Nat) :
    SSO.Fork w.matrix (enter v n).successor.matrix i v.binder w.active n ∧
      ∀ {j r x y : Nat}, j ≤ n → y < w.active → SSO.Edge w.matrix r x y →
        SSO.Edge (enter v n).successor.matrix r
          (SSO.shift v.binder w.active j x) (SSO.shift v.binder w.active j y) := by
  let s := enter v n
  let c := s.copy
  have hA : c.lastIndex = w.active := s.atUse
  have hP : c.parentColumn = v.binder := s.atTarget
  have hI : c.maximalRow = i := s.atRow
  have mapped (j x : Nat) : SSO.shift v.binder w.active j x = copyColumn c (j + 1) x := by
    rw [copy_shift, hA, hP]
  have head (j : Nat) : SSO.shift v.binder w.active j v.binder = c.copyPosition (j + 1) 0 := by
    rw [← hP, ← hA, ← copy_shift]
    simp [copyColumn]
  have hp := parent_some_lt v.site.binding
  have allCopies :
      ∀ {j r x y : Nat}, j ≤ n → y < w.active → SSO.Edge w.matrix r x y →
        SSO.Edge s.successor.matrix r
          (SSO.shift v.binder w.active j x) (SSO.shift v.binder w.active j y) := by
    intro j r x y hj hy e
    rw [mapped j x, mapped j y]
    by_cases left : y < c.parentColumn
    · have hx := e.lt
      rw [copyColumn, if_pos (show x < c.parentColumn by omega), copyColumn, if_pos left]
      exact s.successorEdge hy e
    let k : Fin c.blockLength :=
      ⟨y - c.parentColumn, by unfold ExpansionContext.blockLength; omega⟩
    obtain ⟨u, h0, hj_eq⟩ := toSlot c (x := x) (by rw [hA]; exact lt_trans e.lt hy)
    have orig : isAncestor w.prepared.val.raw r (place c 0 u) (c.copyPosition 0 k) = true := by
      have h : c.copyPosition 0 k = y := by
        simp [k, Nat.add_sub_of_le (Nat.le_of_not_gt left)]
      rw [h0, h]
      exact (isAncestor_congr_below (fun _ hq =>
        w.preparedParents (le_trans hq hy.le) r)).trans e
    obtain ⟨t, _, val, _, _⟩ := ancestor_entries_lt orig
    have hit := ancestor_after_copy c r (n + 2) (j + 1) t (by omega) u k orig val
    rw [← hj_eq (j + 1), copyColumn, if_neg left]
    unfold SSO.Edge isAncestor
    rw [List.contains_iff_mem]
    exact List.mem_of_find?_eq_some hit
  refine ⟨⟨SSO.rank_lt.mpr s.down, hp, ?_, ?_, ?_, ?_, ?_⟩, allCopies⟩
  · intro x hx
    rw [mapped n x]
    by_cases before : x < c.parentColumn
    · rw [copyColumn, if_pos before]
      exact lt_trans (s.successorActive.symm ▸ hx : x < s.successor.active) s.successor.inside
    · rw [copyColumn, if_neg before]
      exact c.copyPosition_lt_length (index := n + 2) (by omega)
        (by unfold ExpansionContext.blockLength; omega)
  · exact fun hy e => s.successorEdge hy e
  · exact fun hy e => allCopies (Nat.le_refl n) hy e
  · intro r x j hj lo e
    rw [head]
    exact (s.laterOperand (j := j) (by omega) lo e rfl).1
  · intro r j l hj hl lo
    rw [head, head]
    exact c.first_copy_ancestor_of_lt (expansionIndex := n + 2) (by omega) (by omega) (by omega)

/-- Route induction strengthening `fork_route` in `SmallStegert.Matrix.Geometry`
(`.lake/packages/small_stegert/SmallStegert/Matrix/Geometry.lean`) to preserve
prefix edges across every copy `j ≤ n`. -/
private theorem fork_all_route {w w' : World} {i p n : Nat} (route : Route i p n w w') :
    SSO.Fork w.matrix w'.matrix i p w.active n ∧
      ∀ {j r x y : Nat}, j ≤ n → y < w.active → SSO.Edge w.matrix r x y →
        SSO.Edge w'.matrix r (SSO.shift p w.active j x) (SSO.shift p w.active j y) := by
  induction route with
  | invoke v he =>
    subst p
    exact fork_all_at v n
  | @prepare w hi addr final v above _ tail ih =>
    let s := enter v 0
    rw [show (enter v 0).successor.active = w.active from s.successorActive] at ih
    obtain ⟨hf, hall⟩ := ih
    refine ⟨⟨hf.down.trans (SSO.rank_lt.mpr s.down), hf.lt, hf.fit,
      fun hy e => hf.old hy (s.successorEdge hy e),
      fun hy e => hf.map hy (s.successorEdge hy e), ?_, hf.chain⟩,
      fun hj hy e => hall hj hy (s.successorEdge hy e)⟩
    intro r x j hj lo e
    apply hf.feed hj lo
    rw [← s.successorActive]
    exact (s.operandAtEntry (lt_of_lt_of_le lo above) e rfl).1

/-- Strengthened `SSO.fork`: one strictly smaller array `B` realizes `SSO.Fork`
and preserves all old prefix ancestor edges in every copy `j ≤ n`.
Adapted from `fork` in `SmallStegert.Matrix.Geometry`
(`.lake/packages/small_stegert/SmallStegert/Matrix/Geometry.lean`). -/
theorem fork_all {A : SSO.Arr} {i p a : Nat} (bound : a < A.val.raw.length)
    (link : SSO.Edge A i p a) (n : Nat) :
    ∃ B, SSO.Fork A B i p a n ∧
      ∀ {j r x y : Nat}, j ≤ n → y < a → SSO.Edge A r x y →
        SSO.Edge B r (SSO.shift p a j x) (SSO.shift p a j y) := by
  let w : World := ⟨A, id, a, bound⟩
  exact ⟨_, fork_all_route (callRoute Z2BM4.bm4WellOrdered.wellFounded w (r := i) (b := p) link n)⟩

/-- A generated BM4 array together with a valid active column index `a`. -/
structure Site where
  A : SSO.Arr
  a : Nat
  inside : a < A.val.raw.length

/-- The ancestor relation at a site. -/
abbrev Site.e (s : Site) := SSO.Edge s.A

/-- Non-increasing prefix-embedding transport from `s` (up to `d`) into `t`. -/
structure Carry (s t : Site) (d : Nat) (f : Nat → Nat) : Prop where
  mono : StrictMono f
  room : ∀ x < d, f x < t.a
  edge : ∀ {r x y}, y < d → s.e r x y → t.e r (f x) (f y)
  le : rank t.A ≤ rank s.A

/-- Strictly descending transport from `s` (up to `d`) into `t`, sending
ancestors of `d` to ancestors of `t.a`. -/
structure Visit (s t : Site) (d : Nat) (f : Nat → Nat) : Prop extends Carry s t d f where
  down : rank t.A < rank s.A
  enter : ∀ {r x}, s.e r x d → t.e r (f x) t.a

/-- Composition of two full `Carry` transports. -/
theorem Carry.comp {s t u : Site} {f g : Nat → Nat}
    (hf : Carry s t s.a f) (hg : Carry t u t.a g) :
    Carry s u s.a (g ∘ f) where
  mono := hg.mono.comp hf.mono
  room := fun x hx => hg.room (f x) (hf.room x hx)
  edge := fun hy e => hg.edge (hf.room _ hy) (hf.edge hy e)
  le := hg.le.trans hf.le

/-- Composition of a full `Carry` from `s` at `s.a` via `f` with a `Visit`
from `t` at `f d` via `g` (for `d < s.a`), yielding a `Visit` at `d` via `g ∘ f`. -/
theorem Carry.compVisit {s t u : Site} {d : Nat} {f g : Nat → Nat}
    (hf : Carry s t s.a f) (hg : Visit t u (f d) g) (hd : d < s.a) :
    Visit s u d (g ∘ f) where
  mono := hg.mono.comp hf.mono
  room := fun x hx => hg.room (f x) (hf.mono hx)
  edge := fun hy e => hg.edge (hf.mono hy) (hf.edge (lt_trans hy hd) e)
  le := le_of_lt (lt_of_lt_of_le hg.down hf.le)
  down := lt_of_lt_of_le hg.down hf.le
  enter := fun e => hg.enter (hf.edge hd e)

/-- A `Visit` that additionally keeps the original prefix in place, fixes
columns below `p`, pushes `p` to or beyond `s.a`, and feeds lower-row operands
of `s.a` into `f p`. -/
structure Jump (s t : Site) (i p d : Nat) (f : Nat → Nat) : Prop extends Visit s t d f where
  keep : Carry s t s.a id
  fix : ∀ x < p, f x = x
  beyond : s.a ≤ f p
  feed : ∀ {j x}, j < i → s.e j x s.a → t.e j x (f p)

/-- From `s.e i p s.a` with `p ≤ d < s.a`, `SSO.fork` at copy index `0`
produces a `Jump` with new active column `f d`. -/
theorem jump {s : Site} {i p d : Nat} (edge : s.e i p s.a) (hpd : p ≤ d) (hd : d < s.a) :
    ∃ (t : Site) (f : Nat → Nat), Jump s t i p d f := by
  obtain ⟨B, hf⟩ := SSO.fork s.inside edge 0
  let f : Nat → Nat := SSO.shift p s.a 0
  let t : Site := ⟨B, f d, hf.fit hd⟩
  have hmono : StrictMono f := SSO.shift_mono hf.lt
  have hbeyond : s.a ≤ f p := by
    simp [f, SSO.shift_head]
  have hdown : rank t.A < rank s.A := hf.down
  refine ⟨t, f, ?_⟩
  exact
    { mono := hmono
      room := fun _ hx => hmono hx
      edge := fun hy e => hf.map (lt_trans hy hd) e
      le := le_of_lt hdown
      down := hdown
      enter := fun e => hf.map hd e
      keep :=
        { mono := strictMono_id
          room := fun _ hx => lt_of_lt_of_le hx (hbeyond.trans (hmono.monotone hpd))
          edge := fun hy e => hf.old hy e
          le := le_of_lt hdown }
      fix := fun _ hx => SSO.shift_below hx
      beyond := hbeyond
      feed := fun hj e => hf.feed (Nat.le_refl 0) hj e }

end Z2BMS.Matrix
