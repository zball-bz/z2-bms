import TR0.Upper.Rules
import TR0.Theory.Tests

/-!
# Early-stage gap seals and bans for TR₀ upper bounds

- `ValidIndex E s D i`: `True` for `none`, and `E s D j` for `some j`.
- `EarlierBit E s R i j`: `True` for `none`, and `E s R ((j + b) * (j + b) + j)` for `some b`.
- `Missing E s n g ns D R xs u i`: full-solution `Gap` for `none`, or partial-solution
  `Gap` at stage `j` for `some j`, both over `D :: R :: xs` at row `n` and width `Inline.width g`.
- `Earlier E s n g ns D R xs u i`: existence of a stage `j` in `D` strictly earlier than `i`
  (according to `EarlierBit`) with `Missing` at `some j`.
- `Early E s n g ns D R xs u x i`: row-0 `Seal` at `x` excluding `Earlier` across all visits.
- `Bad E s n g ns D R xs u x`: existence of a valid index `i` with `Missing` and `Early`.
- `Ban E s n g ns D R xs u x z`: no `Visit` to `z` satisfies `Bad`.
- `.carry` lemmas under full prefix `Carry` (with `Persistent E` where needed, and `z < s.a`
  for `Ban.carry`).
- `Early.excludes`, `Ban.excludes`: contradiction against `Earlier` or `Bad` at the current site
  when all names in `D :: R :: xs` are supported below `u`, with `u < x` (resp. `u < x < z`) and
  live row-0 anchor `x` (resp. `z`).
-/

set_option autoImplicit false

open Z2BMS.Matrix Z2BMS.Logic Z2BMS.Model

namespace TR0.Upper

/-- Lift a `Visit` at `f z` back along a prefix `Carry` whose domain contains `z`. -/
private theorem liftVisit {s t v : Site} {p z : Nat} {f g : Nat → Nat}
    (hc : Carry s t p f) (hvis : Visit t v (f z) g) (hz : z < p) :
    Visit s v z (g ∘ f) where
  mono := hvis.mono.comp hc.mono
  room := fun _ hx => hvis.room _ (hc.mono hx)
  edge := fun hy e => hvis.edge (hc.mono hy) (hc.edge (lt_trans hy hz) e)
  le := le_of_lt (lt_of_lt_of_le hvis.down hc.le)
  down := lt_of_lt_of_le hvis.down hc.le
  enter := fun e => hvis.enter (hc.edge hz e)

/-- Index validity: unconditional for `none`, and membership in `D` for `some j`. -/
def ValidIndex {Tag : Type} (E : Eval Tag) (s : Site) (D : Name Tag)
    (i : Option Nat) : Prop :=
  match i with
  | none => True
  | some j => E s D j

/-- Stage ordering bit: unconditional for `none`, and `(j, b) ∈ R` for `some b`. -/
def EarlierBit {Tag : Type} (E : Eval Tag) (s : Site) (R : Name Tag)
    (i : Option Nat) (j : Nat) : Prop :=
  match i with
  | none => True
  | some b => E s R ((j + b) * (j + b) + j)

/-- Missing solution `Gap` at row `n` and width `Inline.width g` over `D :: R :: xs`:
`Inline.full g` for `none`, and `Inline.part g` at stage `j` for `some j`. -/
def Missing {Tag : Type} (E : Eval Tag) (s : Site) (n : Nat) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag)) (u : Nat)
    (i : Option Nat) : Prop :=
  match i with
  | none => Gap E s n (Inline.width g) u (Inline.full g) ns (D :: R :: xs)
  | some j => Gap E s n (Inline.width g) u (Inline.part g) (j :: ns) (D :: R :: xs)

/-- Existence of a stage `j` in `D` earlier than `i` where `Missing` holds at `some j`. -/
def Earlier {Tag : Type} (E : Eval Tag) (s : Site) (n : Nat) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag)) (u : Nat)
    (i : Option Nat) : Prop :=
  ∃ j : Nat, E s D j ∧ EarlierBit E s R i j ∧ Missing E s n g ns D R xs u (some j)

/-- Row-0 seal at `x` excluding `Earlier` across every visit to the sealing point. -/
def Early {Tag : Type} (E : Eval Tag) (s : Site) (n : Nat) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag)) (u x : Nat)
    (i : Option Nat) : Prop :=
  Seal s 0 x (fun t f =>
    Earlier E t n g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) (f u) i)

/-- Existence of a valid index `i` with `Missing` and a row-0 seal `Early` at `x`. -/
def Bad {Tag : Type} (E : Eval Tag) (s : Site) (n : Nat) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag)) (u x : Nat) : Prop :=
  ∃ i : Option Nat, ValidIndex E s D i ∧ Missing E s n g ns D R xs u i ∧
    Early E s n g ns D R xs u x i

/-- No `Visit` to `z` satisfies `Bad`. -/
def Ban {Tag : Type} (E : Eval Tag) (s : Site) (n : Nat) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag)) (u x z : Nat) : Prop :=
  ∀ (t : Site) (f : Nat → Nat), Visit s t z f →
    ¬ Bad E t n g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) (f u) (f x)

/-- `ValidIndex` persists under full prefix `Carry` when `E` is persistent. -/
theorem ValidIndex.carry {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s t : Site} {D : Name Tag} {i : Option Nat} {f : Nat → Nat}
    (h : ValidIndex E s D i) (hc : Carry s t s.a f) :
    ValidIndex E t (D.rename f) i := by
  cases i with
  | none => trivial
  | some j => exact hE hc D j h

/-- `EarlierBit` persists under full prefix `Carry` when `E` is persistent. -/
theorem EarlierBit.carry {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s t : Site} {R : Name Tag} {i : Option Nat} {j : Nat} {f : Nat → Nat}
    (h : EarlierBit E s R i j) (hc : Carry s t s.a f) :
    EarlierBit E t (R.rename f) i j := by
  cases i with
  | none => trivial
  | some b => exact hE hc R ((j + b) * (j + b) + j) h

/-- `Missing` transports unconditionally along any full prefix `Carry`. -/
theorem Missing.carry {Tag : Type} {E : Eval Tag}
    {s t : Site} {n : Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u : Nat} {i : Option Nat} {f : Nat → Nat}
    (h : Missing E s n g ns D R xs u i) (hc : Carry s t s.a f) :
    Missing E t n g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) (f u) i := by
  cases i with
  | none => simpa only [Missing, List.map_cons] using Gap.carry h hc
  | some j => simpa only [Missing, List.map_cons] using Gap.carry h hc

/-- `Earlier` persists under full prefix `Carry` when `E` is persistent. -/
theorem Earlier.carry {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s t : Site} {n : Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u : Nat} {i : Option Nat} {f : Nat → Nat}
    (h : Earlier E s n g ns D R xs u i) (hc : Carry s t s.a f) :
    Earlier E t n g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) (f u) i := by
  obtain ⟨j, hD, hR, hM⟩ := h
  exact ⟨j, hE hc D j hD, hR.carry hE hc, hM.carry hc⟩

/-- `Early` transports unconditionally along any full prefix `Carry`. -/
theorem Early.carry {Tag : Type} {E : Eval Tag}
    {s t : Site} {n : Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u x : Nat} {i : Option Nat} {f : Nat → Nat}
    (h : Early E s n g ns D R xs u x i) (hc : Carry s t s.a f) :
    Early E t n g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) (f u) (f x) i := by
  simpa only [Early, List.map_map, Function.comp_def, Name.rename_comp] using Seal.carry h hc

/-- `Bad` persists under full prefix `Carry` when `E` is persistent. -/
theorem Bad.carry {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s t : Site} {n : Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u x : Nat} {f : Nat → Nat}
    (h : Bad E s n g ns D R xs u x) (hc : Carry s t s.a f) :
    Bad E t n g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) (f u) (f x) := by
  obtain ⟨i, hV, hM, hEr⟩ := h
  exact ⟨i, hV.carry hE hc, hM.carry hc, hEr.carry hc⟩

/-- `Ban` transports along any full prefix `Carry` with `z < s.a`. -/
theorem Ban.carry {Tag : Type} {E : Eval Tag}
    {s t : Site} {n : Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u x z : Nat} {f : Nat → Nat}
    (h : Ban E s n g ns D R xs u x z) (hc : Carry s t s.a f) (hz : z < s.a) :
    Ban E t n g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) (f u) (f x) (f z) := by
  intro v g' hvis hbad
  simp only [List.map_map, Function.comp_def, Name.rename_comp] at hbad
  exact h v (g' ∘ f) (liftVisit hc hvis hz) hbad

/-- A row-0 live key `x > u` satisfying `Early` excludes `Earlier` at the current site
when every name in `D :: R :: xs` is supported strictly below `u`. -/
theorem Early.excludes {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s : Site} {n : Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u x : Nat} {i : Option Nat}
    (hbefore : ∀ Y ∈ D :: R :: xs, Y.Before u)
    (hux : u < x) (hlive : s.e 0 x s.a)
    (hearly : Early E s n g ns D R xs u x i)
    (hearlier : Earlier E s n g ns D R xs u i) : False :=
  Seal.excludes hlive hearly fun {_ _ f} _ _ hj => by
    have hfix_name : ∀ Y ∈ D :: R :: xs, Y.rename f = Y := fun Y hY =>
      (Name.rename_congr_of_before
        (fun q hq => hj.fix q (lt_trans hq hux)) (hbefore Y hY)).trans
        (Name.rename_id Y)
    have hD : D.rename f = D := hfix_name D (by simp)
    have hR : R.rename f = R := hfix_name R (by simp)
    have hxs : xs.map (Name.rename f) = xs :=
      calc
        xs.map (Name.rename f) = xs.map id :=
          List.map_congr_left fun Y hY => hfix_name Y (by simp [hY])
        _ = xs := List.map_id xs
    have hfu : f u = u := hj.fix u hux
    have hkeep := hearlier.carry hE hj.keep
    have hid : Name.rename (Tag := Tag) id = id := funext Name.rename_id
    rw [hD, hR, hxs, hfu]
    simpa only [hid, List.map_id, Name.rename_id, id_eq] using hkeep

/-- A row-0 live key `z > x > u` satisfying `Ban` excludes `Bad` at the current site
when every name in `D :: R :: xs` is supported strictly below `u`, via a jump at `z` to `z`. -/
theorem Ban.excludes {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s : Site} {n : Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u x z : Nat}
    (hbefore : ∀ Y ∈ D :: R :: xs, Y.Before u)
    (hux : u < x) (hxz : x < z) (hlive : s.e 0 z s.a)
    (hban : Ban E s n g ns D R xs u x z)
    (hbad : Bad E s n g ns D R xs u x) : False := by
  obtain ⟨t, f, hj⟩ := jump hlive (le_refl z) hlive.lt
  have hfix_name : ∀ Y ∈ D :: R :: xs, Y.rename f = Y := fun Y hY =>
    (Name.rename_congr_of_before
      (fun q hq => hj.fix q (lt_trans hq (lt_trans hux hxz))) (hbefore Y hY)).trans
      (Name.rename_id Y)
  have hD : D.rename f = D := hfix_name D (by simp)
  have hR : R.rename f = R := hfix_name R (by simp)
  have hxs : xs.map (Name.rename f) = xs :=
    calc
      xs.map (Name.rename f) = xs.map id :=
        List.map_congr_left fun Y hY => hfix_name Y (by simp [hY])
      _ = xs := List.map_id xs
  have hfu : f u = u := hj.fix u (lt_trans hux hxz)
  have hfx : f x = x := hj.fix x hxz
  have hkeep := hbad.carry hE hj.keep
  have hid : Name.rename (Tag := Tag) id = id := funext Name.rename_id
  refine hban t f hj.toVisit ?_
  rw [hD, hR, hxs, hfu, hfx]
  simpa only [hid, List.map_id, Name.rename_id, id_eq] using hkeep

end TR0.Upper
