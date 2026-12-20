import TR0.Theory.Inline

/-!
# Gate-level solution and negative-bit test formulas

For an operator gate `g : Gate` (compiled via `step g` to operate on number
context `j :: t :: ns` and set context `H :: D :: R :: xs`), defines three
`Gate` tests of depth `g.depth` with no extra set quantifiers:

- `full g` (numbers `ns`): `H` solves `g` on all stages `j ∈ D`;
- `part g` (numbers `i :: ns`): `H` solves `g` on all `j ∈ D` strictly below `i` in `R`;
- `negBit g` (numbers `j :: t :: ns`): `H` solves `g` strictly below `j` and fails at bit `(j, t)`.

Also defines `width g` dominating the immediate widths of all three tests.
-/

set_option autoImplicit false

namespace TR0.Inline

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real member pair column)
open Z2BMS.Logic

private def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | k + 2 => k + 2

private def partRen : Nat → Nat
  | 0 => 1
  | 1 => 0
  | k + 2 => k + 3

private theorem swap01_getElem? {α : Type} (j t : α) (ns : List α) :
    ∀ k, (j :: t :: ns)[k]? = (t :: j :: ns)[swap01 k]?
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

private theorem partRen_getElem? {α : Type} (i j t : α) (ns : List α) :
    ∀ k, (j :: t :: ns)[k]? = (t :: j :: i :: ns)[partRen k]?
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

private theorem skip1_getElem? {α : Type} (j t : α) (ns : List α) :
    ∀ k, (j :: ns)[k]? = (j :: t :: ns)[lift (· + 1) k]?
  | 0 => rfl
  | _ + 1 => rfl

/-- Test that `H` satisfies the inlined recursion equation for `g` at every
stage `j ∈ D`, over number context `ns` and set context `H :: D :: R :: xs`. -/
def full (g : Gate) : Gate :=
  .allNum <|
    .imp (.mem (.var 0) 1) <|
      .allNum <|
        .iff (.mem (pairExpr (.var 1) (.var 0)) 0)
          (reindex swap01 id (step g))

/-- Test that `H` satisfies the inlined recursion equation for `g` at every
stage `j ∈ D` with `column R j i`, over number context `i :: ns` and set
context `H :: D :: R :: xs`. -/
def part (g : Gate) : Gate :=
  .allNum <|
    .imp (.mem (.var 0) 1) <|
      .imp (.mem (pairExpr (.var 0) (.var 1)) 2) <|
        .allNum <|
          .iff (.mem (pairExpr (.var 1) (.var 0)) 0)
            (reindex partRen id (step g))

/-- Test that `H` solves `g` on all stages `j' ∈ D` strictly below `j` in `R`
while failing to match `Bit` at `(j, t)`, over number context `j :: t :: ns`
and set context `H :: D :: R :: xs`. -/
def negBit (g : Gate) : Gate :=
  .conj (reindex (lift (· + 1)) id (part g)) (.neg (step g))

/-- Inlined one-step bit predicate of operator gate `g` at `(j, t)`. -/
def Bit (M : Structure.{0, 0, 0, 0} sig) (g : Gate) (D R : Real M)
    (ns : List (Num M)) (xs : List (Real M)) (H : Real M) (j t : Num M) : Prop :=
  (step g).read (algebra M) (j :: t :: ns) (H :: D :: R :: xs)

/-- `H` matches `Bit` on all `j ∈ D` (when `i = none`) or on all `j ∈ D` with
`column R j b` (when `i = some b`). -/
def Sol (M : Structure.{0, 0, 0, 0} sig) (g : Gate) (D R : Real M)
    (ns : List (Num M)) (xs : List (Real M)) (H : Real M)
    (i : Option (Num M)) : Prop :=
  ∀ j, member j D → (∀ b, i = some b → column R j b) →
    ∀ t, column H j t ↔ Bit M g D R ns xs H j t

/-- `full` preserves block-quantifier depth. -/
theorem depth_full (g : Gate) : (full g).depth = g.depth := by
  simp [full, Gate.depth, depth_reindex, depth_step]

/-- `part` preserves block-quantifier depth. -/
theorem depth_part (g : Gate) : (part g).depth = g.depth := by
  simp [part, Gate.depth, depth_reindex, depth_step]

/-- `negBit` preserves block-quantifier depth. -/
theorem depth_negBit (g : Gate) : (negBit g).depth = g.depth := by
  simp [negBit, depth_reindex, depth_part, depth_step]

/-- Correctness of `full` for an arbitrary `sig`-structure `M`. -/
theorem read_full {M : Structure.{0, 0, 0, 0} sig}
    {D R H : Real M} {ns : List (Num M)} {xs : List (Real M)} (g : Gate) :
    (full g).read (algebra M) ns (H :: D :: R :: xs) ↔
      Sol M g D R ns xs H none := by
  simp only [full, Sol, Bit, Gate.read_allNum, Gate.read_imp, Gate.read_iff,
    Gate.read, Expr.read, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Option.some.injEq,
    exists_eq_left', reduceCtorEq, false_implies, forall_const, algebra, column]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro t
  exact iff_congr Iff.rfl
    (read_reindex (algebra M) swap01 id (step g)
      (j :: t :: ns) (t :: j :: ns) (H :: D :: R :: xs) (H :: D :: R :: xs)
      (swap01_getElem? j t ns) (fun _ => rfl))

/-- Correctness of `part` for an arbitrary `sig`-structure `M`. -/
theorem read_part {M : Structure.{0, 0, 0, 0} sig}
    {D R H : Real M} {i : Num M} {ns : List (Num M)} {xs : List (Real M)} (g : Gate) :
    (part g).read (algebra M) (i :: ns) (H :: D :: R :: xs) ↔
      Sol M g D R ns xs H (some i) := by
  simp only [part, Sol, Bit, Gate.read_allNum, Gate.read_imp, Gate.read_iff,
    Gate.read, Expr.read, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Option.some.injEq,
    exists_eq_left', forall_eq', algebra, column]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro t
  exact iff_congr Iff.rfl
    (read_reindex (algebra M) partRen id (step g)
      (j :: t :: ns) (t :: j :: i :: ns) (H :: D :: R :: xs) (H :: D :: R :: xs)
      (partRen_getElem? i j t ns) (fun _ => rfl))

/-- Correctness of `negBit` for an arbitrary `sig`-structure `M`. -/
theorem read_negBit {M : Structure.{0, 0, 0, 0} sig}
    {D R H : Real M} {j t : Num M} {ns : List (Num M)} {xs : List (Real M)} (g : Gate) :
    (negBit g).read (algebra M) (j :: t :: ns) (H :: D :: R :: xs) ↔
      Sol M g D R ns xs H (some j) ∧ ¬ Bit M g D R ns xs H j t := by
  simp only [negBit, Gate.read_conj, Gate.read_neg, Bit]
  apply and_congr_left
  intro _
  exact (read_reindex (algebra M) (lift (· + 1)) id (part g)
    (j :: ns) (j :: t :: ns) (H :: D :: R :: xs) (H :: D :: R :: xs)
    (skip1_getElem? j t ns) (fun _ => rfl)).trans (read_part g)

/-- Combined immediate width bound covering `full`, `part`, and `negBit`. -/
def width (g : Gate) : Nat :=
  1 + (full g).width + (part g).width + (negBit g).width

/-- `width g` is always positive. -/
theorem width_pos (g : Gate) : 0 < width g := by
  unfold width
  omega

/-- `(full g).width` is strictly bounded by `width g`. -/
theorem full_width_lt (g : Gate) : (full g).width < width g := by
  unfold width
  omega

/-- `(part g).width` is strictly bounded by `width g`. -/
theorem part_width_lt (g : Gate) : (part g).width < width g := by
  unfold width
  omega

/-- `(negBit g).width` is strictly bounded by `width g`. -/
theorem negBit_width_lt (g : Gate) : (negBit g).width < width g := by
  unfold width
  omega

end TR0.Inline
