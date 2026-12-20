import TR0.Upper.Evidence

/-!
# Rule system for TR₀ upper bounds

- `Eligible s d w u xs Y us`: valid key layout `Layout (Y :: xs) us w` together with
  row-`d` protection `Protected s d u us` into endpoint `u`.
- `Hit E s d w u g ns xs`: existence of an eligible witness `(Y, us)` for which
  `Holds E g s ns (Y :: xs) (us.take g.width)`.
- `Gap E s d w u g ns xs`: `Seal` at row `0` and key `u` excluding `Hit` across all
  visits above `u`.
- `Eligible.carry`: transports `Eligible` along full prefix `Carry` when `u < s.a`.
- `Gap.carry`: unconditional transport of `Gap` along full prefix `Carry` for fixed `E`.
- `Gap.congr_below`: locality of `Gap` under pointwise agreement strictly below `rank s.A`.
- `Gap.excludes`: contradiction from `Persistent E`, `0 < w`, `s.e 0 u s.a`, `Gap`, and `Hit`.
- `Tag`, `rules`: countable tag alphabet (`comp`, `gap`, `pairGap`) and its rank-recursive
  `Rules Tag` system seeded by `challenge r`, with `@[simp]` read lemmas on each constructor.
-/

set_option autoImplicit false

open Z2BMS.Matrix Z2BMS.Logic Z2BMS.Model

namespace TR0.Upper

/-- A witness `(Y, us)` is eligible at `(s, d, w, u, xs)` when `us` forms a `Layout`
of width `w` over `Y :: xs` and every key in `us` is protected at row `d` into `u`. -/
def Eligible {Tag : Type} (s : Site) (d w u : Nat) (xs : List (Name Tag))
    (Y : Name Tag) (us : List Nat) : Prop :=
  Layout (Y :: xs) us w ∧ Protected s d u us

/-- Existence of an eligible witness `(Y, us)` satisfying `g` at `(s, ns, Y :: xs)`
with the prefix `us.take g.width`. -/
def Hit {Tag : Type} (E : Eval Tag) (s : Site) (d w u : Nat) (g : Gate)
    (ns : List Nat) (xs : List (Name Tag)) : Prop :=
  ∃ Y us, Eligible s d w u xs Y us ∧ Holds E g s ns (Y :: xs) (us.take g.width)

/-- A row-`0` seal at key `u` blocking `Hit` along every visit to the sealing point. -/
def Gap {Tag : Type} (E : Eval Tag) (s : Site) (d w u : Nat) (g : Gate)
    (ns : List Nat) (xs : List (Name Tag)) : Prop :=
  Seal s 0 u (fun t f => Hit E t d w (f u) g ns (xs.map (Name.rename f)))

/-- `Eligible` transports along a full prefix `Carry` when endpoint `u < s.a`. -/
theorem Eligible.carry {Tag : Type} {s t : Site} {d w u : Nat}
    {xs : List (Name Tag)} {Y : Name Tag} {us : List Nat} {f : Nat → Nat}
    (h : Eligible s d w u xs Y us) (hc : Carry s t s.a f) (hu : u < s.a) :
    Eligible t d w (f u) (xs.map (Name.rename f)) (Y.rename f) (us.map f) :=
  ⟨by simpa only [List.map_cons] using h.1.rename hc.mono, h.2.carry hc hu⟩

/-- `Gap` transports unconditionally along any full prefix `Carry` for a fixed `E`. -/
theorem Gap.carry {Tag : Type} {E : Eval Tag} {s t : Site} {d w u : Nat}
    {g : Gate} {ns : List Nat} {xs : List (Name Tag)} {f : Nat → Nat}
    (h : Gap E s d w u g ns xs) (hc : Carry s t s.a f) :
    Gap E t d w (f u) g ns (xs.map (Name.rename f)) := by
  simpa only [Gap, List.map_map, Function.comp_def, Name.rename_comp] using Seal.carry h hc

/-- Pointwise agreement of `E` and `E'` strictly below `rank s.A` preserves `Gap`. -/
theorem Gap.congr_below {Tag : Type} {E E' : Eval Tag} {s : Site} {d w u : Nat}
    {g : Gate} {ns : List Nat} {xs : List (Name Tag)}
    (h : ∀ v : Site, rank v.A < rank s.A → ∀ X j, E v X j ↔ E' v X j) :
    Gap E s d w u g ns xs ↔ Gap E' s d w u g ns xs := by
  refine Seal.congr_below fun t f ht => ?_
  have hsub : ∀ v : Site, rank v.A ≤ rank t.A → ∀ X j, E v X j ↔ E' v X j :=
    fun v hv => h v (lt_of_le_of_lt hv ht)
  exact exists_congr fun Y => exists_congr fun us =>
    and_congr_right fun _ => Holds.congr_le hsub

/-- When `E` is persistent, `0 < w`, and `u` is live at row `0`, `Gap` and `Hit`
at `s` are contradictory. -/
theorem Gap.excludes {Tag : Type} {E : Eval Tag} {s : Site} {d w u : Nat}
    {g : Gate} {ns : List Nat} {xs : List (Name Tag)}
    (hE : Persistent E) (hw : 0 < w) (hlive : s.e 0 u s.a)
    (hgap : Gap E s d w u g ns xs) (hhit : Hit E s d w u g ns xs) : False := by
  obtain ⟨Y, us, ⟨hlayout, hprot⟩, hholds⟩ := hhit
  refine Seal.excludes hlive hgap ?_
  intro d₀ t f hud _ hj
  have hus_lt : ∀ v ∈ us, v < u := fun v hv => (hprot v hv).lt
  have hfix_name : ∀ X ∈ Y :: xs, X.rename f = X := by
    intro X hX
    have hne : us ≠ [] := List.ne_nil_of_length_pos (by have := hlayout.1; omega)
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil us hne
    have hbefore : X.Before v := hlayout.2.2 v hv X hX
    calc
      X.rename f = X.rename id :=
        Name.rename_congr_of_before
          (fun q hq => hj.fix q (lt_trans hq (hus_lt v hv))) hbefore
      _ = X := Name.rename_id X
  have hxs : xs.map (Name.rename f) = xs :=
    calc
      xs.map (Name.rename f) = xs.map id :=
        List.map_congr_left fun X hX => hfix_name X (List.mem_cons_of_mem Y hX)
      _ = xs := List.map_id xs
  refine ⟨Y, us, ⟨by rwa [hxs], ?_⟩, ?_⟩
  · intro v hv
    have hedge := hj.toCarry.edge hud.lt (hprot v hv)
    rwa [hj.fix v (hus_lt v hv)] at hedge
  · have hkeep := Holds.carry hE hj.keep hholds
    have hid : Name.rename (Tag := Tag) id = id := funext Name.rename_id
    rw [hxs]
    simpa only [List.map_cons, hid, id_eq, List.map_id] using hkeep

/-- Tag alphabet for the TR₀ upper-bound rule system. -/
inductive Tag where
  | comp (g : Gate)
  | gap (d w : Nat) (g : Gate)
  | pairGap (d w : Nat) (g : Gate)
  deriving Countable

/-- Rank-recursive rule system for TR₀ upper bounds seeded by `challenge r`. -/
def rules (r : Nat → Ordinal.{0}) : Rules Tag where
  seed := challenge r
  seed_mono := fun hc i h => challenge_mono hc i h
  clause E s tag ns ks xs i :=
    match tag, ks with
    | .comp g, ks => Holds E g.neg.neg s (i :: ns) xs ks
    | .gap d w g, [u] => Gap E s d w u g (i :: ns) xs
    | .gap _ _ _, _ => False
    | .pairGap d w g, [u] =>
        ∃ j t : Nat, i = (j + t) * (j + t) + j ∧ Gap E s d w u g (j :: t :: ns) xs
    | .pairGap _ _ _, _ => False
  clause_local := by
    intro E E' s tag ns ks xs i h
    cases tag with
    | comp g =>
      exact Holds.congr_below (by simp [Gate.neg, Gate.width]) h
    | gap d w g =>
      cases ks with
      | nil => exact Iff.rfl
      | cons u rest =>
        cases rest with
        | nil => exact Gap.congr_below h
        | cons _ _ => exact Iff.rfl
    | pairGap d w g =>
      cases ks with
      | nil => exact Iff.rfl
      | cons u rest =>
        cases rest with
        | nil =>
          exact exists_congr fun j => exists_congr fun t =>
            and_congr_right fun _ => Gap.congr_below h
        | cons _ _ => exact Iff.rfl
  clause_mono := by
    intro E s t f hc tag ns ks xs i h
    cases tag with
    | comp g =>
      exact Holds.carry_of_width_pos (by simp [Gate.neg, Gate.width]) hc h
    | gap d w g =>
      cases ks with
      | nil => exact False.elim h
      | cons u rest =>
        cases rest with
        | nil =>
          simpa only [List.map_cons, List.map_nil] using h.carry hc
        | cons _ _ => exact False.elim h
    | pairGap d w g =>
      cases ks with
      | nil => exact False.elim h
      | cons u rest =>
        cases rest with
        | nil =>
          obtain ⟨j, k, hi, hg⟩ := h
          refine ⟨j, k, hi, ?_⟩
          simpa only [List.map_cons, List.map_nil] using hg.carry hc
        | cons _ _ => exact False.elim h

@[simp high] theorem rules_eval_seed (r : Nat → Ordinal.{0}) (s : Site) (i : Nat) :
    (rules r).eval s .seed i ↔ challenge r s i := by
  exact (rules r).eval_seed s i

@[simp high] theorem rules_eval_comp (r : Nat → Ordinal.{0}) (s : Site) (g : Gate)
    (ns ks : List Nat) (xs : List (Name Tag)) (i : Nat) :
    (rules r).eval s (.app (.comp g) ns ks xs) i ↔
      Holds (rules r).eval g.neg.neg s (i :: ns) xs ks := by
  exact (rules r).eval_app s (.comp g) ns ks xs i

@[simp high] theorem rules_eval_gap (r : Nat → Ordinal.{0}) (s : Site) (d w u : Nat)
    (g : Gate) (ns : List Nat) (xs : List (Name Tag)) (i : Nat) :
    (rules r).eval s (.app (.gap d w g) ns [u] xs) i ↔
      Gap (rules r).eval s d w u g (i :: ns) xs := by
  exact (rules r).eval_app s (.gap d w g) ns [u] xs i

@[simp high] theorem rules_eval_gap_nil (r : Nat → Ordinal.{0}) (s : Site) (d w : Nat)
    (g : Gate) (ns : List Nat) (xs : List (Name Tag)) (i : Nat) :
    (rules r).eval s (.app (.gap d w g) ns [] xs) i ↔ False := by
  exact (rules r).eval_app s (.gap d w g) ns [] xs i

@[simp high] theorem rules_eval_gap_cons_cons (r : Nat → Ordinal.{0}) (s : Site) (d w u v : Nat)
    (rest : List Nat) (g : Gate) (ns : List Nat) (xs : List (Name Tag)) (i : Nat) :
    (rules r).eval s (.app (.gap d w g) ns (u :: v :: rest) xs) i ↔ False := by
  exact (rules r).eval_app s (.gap d w g) ns (u :: v :: rest) xs i

@[simp high] theorem rules_eval_pairGap (r : Nat → Ordinal.{0}) (s : Site) (d w u : Nat)
    (g : Gate) (ns : List Nat) (xs : List (Name Tag)) (i : Nat) :
    (rules r).eval s (.app (.pairGap d w g) ns [u] xs) i ↔
      ∃ j t : Nat, i = (j + t) * (j + t) + j ∧ Gap (rules r).eval s d w u g (j :: t :: ns) xs := by
  exact (rules r).eval_app s (.pairGap d w g) ns [u] xs i

@[simp high] theorem rules_eval_pairGap_nil (r : Nat → Ordinal.{0}) (s : Site) (d w : Nat)
    (g : Gate) (ns : List Nat) (xs : List (Name Tag)) (i : Nat) :
    (rules r).eval s (.app (.pairGap d w g) ns [] xs) i ↔ False := by
  exact (rules r).eval_app s (.pairGap d w g) ns [] xs i

@[simp high] theorem rules_eval_pairGap_cons_cons (r : Nat → Ordinal.{0}) (s : Site) (d w u v : Nat)
    (rest : List Nat) (g : Gate) (ns : List Nat) (xs : List (Name Tag)) (i : Nat) :
    (rules r).eval s (.app (.pairGap d w g) ns (u :: v :: rest) xs) i ↔ False := by
  exact (rules r).eval_app s (.pairGap d w g) ns (u :: v :: rest) xs i

end TR0.Upper
