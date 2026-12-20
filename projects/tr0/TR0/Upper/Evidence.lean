import TR0.Upper.Interpret
import Z2BMS.Logic.Gate

/-!
# Finite positive gate evidence for TR₀ upper bounds

- `Layout xs ks w`: `ks` has length `w`, is strictly descending (`Pairwise (· > ·)`),
  and every key in `ks` lies strictly above the support of every name in `xs`.
- `Protected s j a ks`: every key `u ∈ ks` has an `s.e j u a` edge.
- `Holds E g s ns xs ks`: exact finite positive truth of gate `g` at site `s`
  defined by structural recursion on `g`. Atoms use `Gate.read` over
  `natAlgebra (fun i X => E s X i)`; composites require `ks = q :: rest` and wrap
  their child condition in `Seal` (with no restriction placing child keys after `q`).
- `Layout.rename`, `Protected.carry`: transport under `StrictMono` renaming and
  `Carry` when the endpoint lies in the mapped prefix.
- `Holds.carry_of_width_pos`, `Holds.carry`: persistence under full `Carry`
  (without `Persistent E` for composites `0 < g.width`, and for all gates when
  `Persistent E`).
- `Holds.congr_le`, `Holds.congr_below`: pointwise congruence when valuations agree
  at `≤ rank s.A`, and for composites (`0 < g.width`) when they agree only at
  `< rank s.A`.
-/

set_option autoImplicit false

open Z2BMS.Matrix Z2BMS.Logic

namespace TR0.Upper

/-- Key-list layout for a set context `xs` and gate width `w`: exact length,
strictly descending order, and every key strictly above every name in `xs`. -/
def Layout {Tag : Type} (xs : List (Z2BMS.Model.Name Tag)) (ks : List Nat) (w : Nat) : Prop :=
  ks.length = w ∧ ks.Pairwise (· > ·) ∧ ∀ q ∈ ks, ∀ X ∈ xs, X.Before q

/-- Every key in `ks` is connected to endpoint `a` by a row-`j` edge at site `s`. -/
def Protected (s : Site) (j a : Nat) (ks : List Nat) : Prop :=
  ∀ u ∈ ks, s.e j u a

/-- Exact finite positive truth of a gate formula `g` at site `s` under valuation `E`,
numeric assignment `ns`, set-name context `xs`, and evidence key list `ks`. -/
def Holds {Tag : Type} (E : Eval Tag) (g : Gate) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) (ks : List Nat) : Prop :=
  match g, ks with
  | .eq x y, _ =>
      Gate.read (.eq x y) (natAlgebra (fun i X => E s X i)) ns xs
  | .mem x i, _ =>
      Gate.read (.mem x i) (natAlgebra (fun i X => E s X i)) ns xs
  | .nand p b, q :: rest =>
      Seal s 0 q (fun t f =>
        Holds E p t ns (xs.map (Z2BMS.Model.Name.rename f)) ((rest.take p.width).map f) ∧
        Holds E b t ns (xs.map (Z2BMS.Model.Name.rename f)) ((rest.drop p.width).map f))
  | .negNum p, q :: rest =>
      Seal s 0 q (fun t f =>
        ∃ i : Nat,
          Holds E p t (i :: ns) (xs.map (Z2BMS.Model.Name.rename f)) (rest.map f))
  | .negBlock m p, q :: _ =>
      Seal s (p.depth + 1) q (fun t f =>
        ∃ (ys : List (Z2BMS.Model.Name Tag)) (us : List Nat),
          ys.length = m ∧
          (∀ Y ∈ ys, Y.Before t.a) ∧
          Layout (ys ++ xs.map (Z2BMS.Model.Name.rename f)) us p.width ∧
          Protected t p.depth (f q) us ∧
          Holds E p t ns (ys ++ xs.map (Z2BMS.Model.Name.rename f)) us)
  | .nand _ _, [] => False
  | .negNum _, [] => False
  | .negBlock _ _, [] => False

@[simp] theorem holds_eq {Tag : Type} (E : Eval Tag) (x y : Expr) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) (ks : List Nat) :
    Holds E (.eq x y) s ns xs ks ↔
      Gate.read (.eq x y) (natAlgebra (fun i X => E s X i)) ns xs :=
  Iff.rfl

@[simp] theorem holds_mem {Tag : Type} (E : Eval Tag) (x : Expr) (i : Nat) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) (ks : List Nat) :
    Holds E (.mem x i) s ns xs ks ↔
      Gate.read (.mem x i) (natAlgebra (fun i X => E s X i)) ns xs :=
  Iff.rfl

@[simp] theorem holds_nand_nil {Tag : Type} (E : Eval Tag) (p b : Gate) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) :
    Holds E (.nand p b) s ns xs [] ↔ False :=
  Iff.rfl

@[simp] theorem holds_nand_cons {Tag : Type} (E : Eval Tag) (p b : Gate) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) (q : Nat) (rest : List Nat) :
    Holds E (.nand p b) s ns xs (q :: rest) ↔
      Seal s 0 q (fun t f =>
        Holds E p t ns (xs.map (Z2BMS.Model.Name.rename f)) ((rest.take p.width).map f) ∧
        Holds E b t ns (xs.map (Z2BMS.Model.Name.rename f)) ((rest.drop p.width).map f)) :=
  Iff.rfl

@[simp] theorem holds_negNum_nil {Tag : Type} (E : Eval Tag) (p : Gate) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) :
    Holds E (.negNum p) s ns xs [] ↔ False :=
  Iff.rfl

@[simp] theorem holds_negNum_cons {Tag : Type} (E : Eval Tag) (p : Gate) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) (q : Nat) (rest : List Nat) :
    Holds E (.negNum p) s ns xs (q :: rest) ↔
      Seal s 0 q (fun t f =>
        ∃ i : Nat,
          Holds E p t (i :: ns) (xs.map (Z2BMS.Model.Name.rename f)) (rest.map f)) :=
  Iff.rfl

@[simp] theorem holds_negBlock_nil {Tag : Type} (E : Eval Tag) (m : Nat) (p : Gate) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) :
    Holds E (.negBlock m p) s ns xs [] ↔ False :=
  Iff.rfl

@[simp] theorem holds_negBlock_cons {Tag : Type} (E : Eval Tag) (m : Nat) (p : Gate) (s : Site)
    (ns : List Nat) (xs : List (Z2BMS.Model.Name Tag)) (q : Nat) (rest : List Nat) :
    Holds E (.negBlock m p) s ns xs (q :: rest) ↔
      Seal s (p.depth + 1) q (fun t f =>
        ∃ (ys : List (Z2BMS.Model.Name Tag)) (us : List Nat),
          ys.length = m ∧
          (∀ Y ∈ ys, Y.Before t.a) ∧
          Layout (ys ++ xs.map (Z2BMS.Model.Name.rename f)) us p.width ∧
          Protected t p.depth (f q) us ∧
          Holds E p t ns (ys ++ xs.map (Z2BMS.Model.Name.rename f)) us) :=
  Iff.rfl

/-- `Layout` is preserved by renaming keys and names along any strictly monotone map. -/
theorem Layout.rename {Tag : Type} {xs : List (Z2BMS.Model.Name Tag)}
    {ks : List Nat} {w : Nat} {f : Nat → Nat}
    (h : Layout xs ks w) (hf : StrictMono f) :
    Layout (xs.map (Z2BMS.Model.Name.rename f)) (ks.map f) w := by
  refine ⟨by simp [h.1], ?_, ?_⟩
  · exact List.pairwise_map.mpr (h.2.1.imp fun hab => hf hab)
  · intro q' hq' X' hX'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hX'
    exact Z2BMS.Model.Name.before_rename (fun _ hr => hf hr) (h.2.2 q hq X hX)

/-- `Protected` transports along a `Carry` whenever endpoint `a` lies in the mapped prefix. -/
theorem Protected.carry {s t : Site} {j a d : Nat} {ks : List Nat} {f : Nat → Nat}
    (h : Protected s j a ks) (hc : Carry s t d f) (ha : a < d) :
    Protected t j (f a) (ks.map f) := by
  intro u' hu'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
  exact hc.edge ha (h u hu)

/-- Composite gate evidence (`0 < g.width`) persists under full prefix `Carry`
for any valuation `E`, without requiring `Persistent E`. -/
theorem Holds.carry_of_width_pos {Tag : Type} {E : Eval Tag} {g : Gate} {s t : Site}
    {ns : List Nat} {xs : List (Z2BMS.Model.Name Tag)} {ks : List Nat} {f : Nat → Nat}
    (hw : 0 < g.width) (hc : Carry s t s.a f) (h : Holds E g s ns xs ks) :
    Holds E g t ns (xs.map (Z2BMS.Model.Name.rename f)) (ks.map f) := by
  cases g with
  | eq x y => simp [Gate.width] at hw
  | mem x i => simp [Gate.width] at hw
  | nand p b =>
    cases ks with
    | nil => exact False.elim h
    | cons q rest =>
      simpa only [holds_nand_cons, List.map_cons, ← List.map_take, ← List.map_drop,
        List.map_map, Function.comp_def, Z2BMS.Model.Name.rename_comp] using h.carry hc
  | negNum p =>
    cases ks with
    | nil => exact False.elim h
    | cons q rest =>
      simpa only [holds_negNum_cons, List.map_cons, List.map_map, Function.comp_def,
        Z2BMS.Model.Name.rename_comp] using h.carry hc
  | negBlock m p =>
    cases ks with
    | nil => exact False.elim h
    | cons q rest =>
      simpa only [holds_negBlock_cons, List.map_cons, List.map_map, Function.comp_def,
        Z2BMS.Model.Name.rename_comp] using h.carry hc

/-- Gate evidence persists under full prefix `Carry` whenever `E` is persistent. -/
theorem Holds.carry {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {g : Gate} {s t : Site} {ns : List Nat} {xs : List (Z2BMS.Model.Name Tag)}
    {ks : List Nat} {f : Nat → Nat}
    (hc : Carry s t s.a f) (h : Holds E g s ns xs ks) :
    Holds E g t ns (xs.map (Z2BMS.Model.Name.rename f)) (ks.map f) := by
  cases g with
  | eq x y =>
    simp only [holds_eq, Gate.read] at h ⊢
    have hx := Expr.read_nat_independent x (fun i X => E s X i) (fun i X => E t X i) ns
    have hy := Expr.read_nat_independent y (fun i X => E s X i) (fun i X => E t X i) ns
    rwa [← hx, ← hy]
  | mem x i =>
    simp only [holds_mem, Gate.read] at h ⊢
    obtain ⟨X, hget, hmem⟩ := h
    have hx := Expr.read_nat_independent x (fun i X => E s X i) (fun i X => E t X i) ns
    refine ⟨X.rename f, by simp [hget], ?_⟩
    show E t (X.rename f) (x.read (natAlgebra (fun i X => E t X i)) ns)
    rw [← hx]
    exact hE hc X _ hmem
  | nand p b =>
    exact Holds.carry_of_width_pos (by simp [Gate.width]) hc h
  | negNum p =>
    exact Holds.carry_of_width_pos (by simp [Gate.width]) hc h
  | negBlock m p =>
    exact Holds.carry_of_width_pos (by simp [Gate.width]) hc h

/-- Pointwise agreement of `E` and `E'` at all sites of rank `≤ rank s.A`
preserves `Holds` for every gate `g`. -/
theorem Holds.congr_le {Tag : Type} {E E' : Eval Tag} {g : Gate} {s : Site}
    {ns : List Nat} {xs : List (Z2BMS.Model.Name Tag)} {ks : List Nat}
    (h : ∀ u : Site, rank u.A ≤ rank s.A → ∀ X i, E u X i ↔ E' u X i) :
    Holds E g s ns xs ks ↔ Holds E' g s ns xs ks := by
  induction g generalizing s ns xs ks with
  | eq x y =>
    simp only [holds_eq, Gate.read]
    have hx := Expr.read_nat_independent x (fun i X => E s X i) (fun i X => E' s X i) ns
    have hy := Expr.read_nat_independent y (fun i X => E s X i) (fun i X => E' s X i) ns
    rw [hx, hy]
  | mem x i =>
    simp only [holds_mem, Gate.read]
    have hx := Expr.read_nat_independent x (fun i X => E s X i) (fun i X => E' s X i) ns
    refine exists_congr fun X => and_congr_right fun _ => ?_
    change E s X (x.read (natAlgebra (fun i X => E s X i)) ns) ↔
      E' s X (x.read (natAlgebra (fun i X => E' s X i)) ns)
    rw [hx]
    exact h s (le_refl _) X _
  | nand p b ihp ihb =>
    cases ks with
    | nil => exact Iff.rfl
    | cons q rest =>
      refine Seal.congr_below fun t f ht => ?_
      have hsub : ∀ u : Site, rank u.A ≤ rank t.A → ∀ X i, E u X i ↔ E' u X i :=
        fun u hu => h u (hu.trans ht.le)
      exact and_congr (ihp hsub) (ihb hsub)
  | negNum p ihp =>
    cases ks with
    | nil => exact Iff.rfl
    | cons q rest =>
      refine Seal.congr_below fun t f ht => exists_congr fun i => ?_
      exact ihp fun u hu => h u (hu.trans ht.le)
  | negBlock m p ihp =>
    cases ks with
    | nil => exact Iff.rfl
    | cons q rest =>
      refine Seal.congr_below fun t f ht =>
        exists_congr fun ys => exists_congr fun us =>
          and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun _ => and_congr_right fun _ => ?_
      exact ihp fun u hu => h u (hu.trans ht.le)

/-- For composite gates (`0 < g.width`), pointwise agreement of `E` and `E'` strictly
below `rank s.A` suffices to preserve `Holds`. -/
theorem Holds.congr_below {Tag : Type} {E E' : Eval Tag} {g : Gate} {s : Site}
    {ns : List Nat} {xs : List (Z2BMS.Model.Name Tag)} {ks : List Nat}
    (hw : 0 < g.width)
    (h : ∀ u : Site, rank u.A < rank s.A → ∀ X i, E u X i ↔ E' u X i) :
    Holds E g s ns xs ks ↔ Holds E' g s ns xs ks := by
  cases g with
  | eq x y => simp [Gate.width] at hw
  | mem x i => simp [Gate.width] at hw
  | nand p b =>
    cases ks with
    | nil => exact Iff.rfl
    | cons q rest =>
      refine Seal.congr_below fun t f ht => ?_
      have hsub : ∀ u : Site, rank u.A ≤ rank t.A → ∀ X i, E u X i ↔ E' u X i :=
        fun u hu => h u (lt_of_le_of_lt hu ht)
      exact and_congr (Holds.congr_le hsub) (Holds.congr_le hsub)
  | negNum p =>
    cases ks with
    | nil => exact Iff.rfl
    | cons q rest =>
      refine Seal.congr_below fun t f ht => exists_congr fun i => ?_
      exact Holds.congr_le fun u hu => h u (lt_of_le_of_lt hu ht)
  | negBlock m p =>
    cases ks with
    | nil => exact Iff.rfl
    | cons q rest =>
      refine Seal.congr_below fun t f ht =>
        exists_congr fun ys => exists_congr fun us =>
          and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun _ => and_congr_right fun _ => ?_
      exact Holds.congr_le fun u hu => h u (lt_of_le_of_lt hu ht)

end TR0.Upper
