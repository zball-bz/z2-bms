import TR0.Theory.Scheme
import Z2BMS.Logic.Gate

/-!
# Inlining previous-history membership and reindexing gates

Compiles a `Gate` formula representing a recursion operator over number
context `j :: t :: ns` and set context `V :: xs` into a `Gate` formula of the
same block-quantifier depth over `j :: t :: ns` and `H :: D :: R :: xs`,
assuming `Previous D R H j V`.

Also provides number and set variable reindexing (`reindex`) preserving depth
and semantics under binder lifting.
-/

set_option autoImplicit false

namespace TR0.Inline

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real member pair column)
open Z2BMS.Logic

/-- Shift a de Bruijn variable map under one new binder. -/
def lift (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Shift a de Bruijn variable map under `m` new binders. -/
def liftN (m : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i < m then i else ρ (i - m) + m

/-- Reindex number variables in an arithmetic expression. -/
def reindexExpr (ρ : Nat → Nat) : Expr → Expr
  | .var i => .var (ρ i)
  | .zero => .zero
  | .succ x => .succ (reindexExpr ρ x)
  | .add x y => .add (reindexExpr ρ x) (reindexExpr ρ y)
  | .mul x y => .mul (reindexExpr ρ x) (reindexExpr ρ y)

/-- Reindex number variables by `ρ` and set variables by `σ` in a gate
formula, lifting through `negNum` and `negBlock` binders. -/
def reindex (ρ σ : Nat → Nat) : Gate → Gate
  | .eq x y => .eq (reindexExpr ρ x) (reindexExpr ρ y)
  | .mem x i => .mem (reindexExpr ρ x) (σ i)
  | .nand p q => .nand (reindex ρ σ p) (reindex ρ σ q)
  | .negNum p => .negNum (reindex (lift ρ) σ p)
  | .negBlock m p => .negBlock m (reindex ρ (liftN m σ) p)

private theorem lift_getElem? {α : Type} {xs xs' : List α} {ρ : Nat → Nat}
    (hρ : ∀ i, xs[i]? = xs'[ρ i]?) (a : α) :
    ∀ i, (a :: xs)[i]? = (a :: xs')[lift ρ i]?
  | 0 => rfl
  | i + 1 => hρ i

private theorem liftN_getElem? {α : Type} {xs xs' : List α} {σ : Nat → Nat}
    (hσ : ∀ i, xs[i]? = xs'[σ i]?) {m : Nat} {ys : List α} (hlen : ys.length = m) :
    ∀ i, (ys ++ xs)[i]? = (ys ++ xs')[liftN m σ i]? := by
  intro i
  unfold liftN
  by_cases hi : i < m
  · have hlt : i < ys.length := hlen ▸ hi
    simp only [hi, ↓reduceIte]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hle : ys.length ≤ i := hlen ▸ Nat.le_of_not_lt hi
    have hle' : ys.length ≤ σ (i - m) + m := by omega
    simp only [hi, ↓reduceIte]
    rw [List.getElem?_append_right hle, List.getElem?_append_right hle']
    simp only [hlen, Nat.add_sub_cancel]
    exact hσ (i - m)

/-- Reindexing preserves block-quantifier depth. -/
theorem depth_reindex (ρ σ : Nat → Nat) (g : Gate) :
    (reindex ρ σ g).depth = g.depth := by
  induction g generalizing ρ σ with
  | eq _ _ => rfl
  | mem _ _ => rfl
  | nand _ _ ihp ihq => simp [reindex, Gate.depth, ihp, ihq]
  | negNum _ ih => simp [reindex, Gate.depth, ih]
  | negBlock _ _ ih => simp [reindex, Gate.depth, ih]

/-- Reindexing preserves expression evaluation whenever `ns[i]? = ns'[ρ i]?`. -/
theorem read_reindexExpr {I S : Type} (A : Algebra I S) (ρ : Nat → Nat) (e : Expr)
    (ns ns' : List I) (hρ : ∀ i, ns[i]? = ns'[ρ i]?) :
    (reindexExpr ρ e).read A ns' = e.read A ns := by
  induction e with
  | var i => simp [reindexExpr, Expr.read, hρ i]
  | zero => rfl
  | succ _ ih => simp [reindexExpr, Expr.read, ih]
  | add _ _ ihx ihy => simp [reindexExpr, Expr.read, ihx, ihy]
  | mul _ _ ihx ihy => simp [reindexExpr, Expr.read, ihx, ihy]

/-- Reindexing preserves gate truth whenever `ns[i]? = ns'[ρ i]?` and
`xs[i]? = xs'[σ i]?` for all indices. -/
theorem read_reindex {I S : Type} (A : Algebra I S) (ρ σ : Nat → Nat) (g : Gate)
    (ns ns' : List I) (xs xs' : List S)
    (hρ : ∀ i, ns[i]? = ns'[ρ i]?) (hσ : ∀ i, xs[i]? = xs'[σ i]?) :
    (reindex ρ σ g).read A ns' xs' ↔ g.read A ns xs := by
  induction g generalizing ρ σ ns ns' xs xs' with
  | eq x y =>
    simp [reindex, Gate.read, read_reindexExpr A ρ x ns ns' hρ,
      read_reindexExpr A ρ y ns ns' hρ]
  | mem x i =>
    simp [reindex, Gate.read, read_reindexExpr A ρ x ns ns' hρ, hσ i]
  | nand p q ihp ihq =>
    simp [reindex, Gate.read, ihp _ _ _ _ _ _ hρ hσ, ihq _ _ _ _ _ _ hρ hσ]
  | negNum p ih =>
    simp only [reindex, Gate.read]
    apply not_congr
    apply exists_congr
    intro a
    exact ih (lift ρ) σ (a :: ns) (a :: ns') xs xs' (lift_getElem? hρ a) hσ
  | negBlock m p ih =>
    simp only [reindex, Gate.read]
    apply not_congr
    apply exists_congr
    intro ys
    apply and_congr_right
    intro hlen
    exact ih ρ (liftN m σ) ns ns' (ys ++ xs) (ys ++ xs') hρ (liftN_getElem? hσ hlen)

/-- Quadratic pairing polynomial `(x + y) * (x + y) + x`, matching
`Z2BM4.DiagramColumns.pair`. -/
def pairExpr (x y : Expr) : Expr :=
  .add (.mul (.add x y) (.add x y)) x

private theorem read_pairExpr {M : Structure.{0, 0, 0, 0} sig}
    (ns : List (Num M)) (x y : Expr) :
    (pairExpr x y).read (algebra M) ns =
      pair (x.read (algebra M) ns) (y.read (algebra M) ns) :=
  rfl

/-- Replace membership in `V` (at set index `sIdx`) by
`∃ a b, a ∈ D ∧ pair(a, j) ∈ R ∧ x = pair(a, b) ∧ pair(a, b) ∈ H`, reading
`H, D, R` at set indices `sIdx, sIdx + 1, sIdx + 2` and `j` at number index
`nIdx`. -/
def memPrev (nIdx sIdx : Nat) (x : Expr) : Gate :=
  .exNum <| .exNum <|
    .conj (.mem (.var 1) (sIdx + 1)) <|
    .conj (.mem (pairExpr (.var 1) (.var (nIdx + 2))) (sIdx + 2)) <|
    .conj (.eq (reindexExpr (· + 2) x) (pairExpr (.var 1) (.var 0)))
          (.mem (pairExpr (.var 1) (.var 0)) sIdx)

/-- Replace references to `V` at set index `sIdx` using `H, D, R` at
`sIdx, sIdx + 1, sIdx + 2` and stage `j` at number index `nIdx`, shifting set
indices strictly above `sIdx` by `+2`. -/
def stepAt (nIdx sIdx : Nat) : Gate → Gate
  | .eq x y => .eq x y
  | .mem x i =>
      if i < sIdx then .mem x i
      else if i = sIdx then memPrev nIdx sIdx x
      else .mem x (i + 2)
  | .nand p q => .nand (stepAt nIdx sIdx p) (stepAt nIdx sIdx q)
  | .negNum p => .negNum (stepAt (nIdx + 1) sIdx p)
  | .negBlock m p => .negBlock m (stepAt nIdx (sIdx + m) p)

/-- Inline the previous-history set `V` in an operator gate evaluated in
number context `j :: t :: ns` and set context `V :: xs` into the expanded set
context `H :: D :: R :: xs`. -/
def step (g : Gate) : Gate :=
  stepAt 0 0 g

private theorem depth_memPrev (nIdx sIdx : Nat) (x : Expr) :
    (memPrev nIdx sIdx x).depth = 0 := by
  simp [memPrev, Gate.depth]

/-- `stepAt` preserves block-quantifier depth. -/
theorem depth_stepAt (nIdx sIdx : Nat) (g : Gate) :
    (stepAt nIdx sIdx g).depth = g.depth := by
  induction g generalizing nIdx sIdx with
  | eq _ _ => rfl
  | mem x i =>
    unfold stepAt
    split_ifs <;> simp [Gate.depth, depth_memPrev]
  | nand _ _ ihp ihq => simp [stepAt, Gate.depth, ihp, ihq]
  | negNum _ ih => simp [stepAt, Gate.depth, ih]
  | negBlock _ _ ih => simp [stepAt, Gate.depth, ih]

/-- `step` preserves block-quantifier depth. -/
theorem depth_step (g : Gate) :
    (step g).depth = g.depth :=
  depth_stepAt 0 0 g

private theorem getElem?_append_at {α : Type} (ys zs : List α) (k : Nat) :
    (ys ++ zs)[ys.length + k]? = zs[k]? := by
  rw [List.getElem?_append_right (Nat.le_add_right ys.length k)]
  simp

private theorem read_memPrev {M : Structure.{0, 0, 0, 0} sig}
    {D R H V : Real M} {j t : Num M} {ns : List (Num M)} {xs : List (Real M)}
    (hp : Previous D R H j V) (x : Expr) (vs : List (Num M)) (ys : List (Real M)) :
    (memPrev vs.length ys.length x).read (algebra M)
        (vs ++ j :: t :: ns) (ys ++ H :: D :: R :: xs) ↔
      member (x.read (algebra M) (vs ++ j :: t :: ns)) V := by
  have hH : (ys ++ H :: D :: R :: xs)[ys.length]? = some H := by
    simp
  have hD : (ys ++ H :: D :: R :: xs)[ys.length + 1]? = some D :=
    getElem?_append_at ys (H :: D :: R :: xs) 1
  have hR : (ys ++ H :: D :: R :: xs)[ys.length + 2]? = some R :=
    getElem?_append_at ys (H :: D :: R :: xs) 2
  have hj : ∀ a b : Num M, (b :: a :: (vs ++ j :: t :: ns))[vs.length + 2]? = some j := by
    intro a b
    simp
  have hx : ∀ a b : Num M,
      (reindexExpr (· + 2) x).read (algebra M) (b :: a :: (vs ++ j :: t :: ns)) =
        x.read (algebra M) (vs ++ j :: t :: ns) := by
    intro a b
    exact read_reindexExpr (algebra M) (· + 2) x
      (vs ++ j :: t :: ns) (b :: a :: (vs ++ j :: t :: ns)) (fun _ => rfl)
  rw [hp]
  simp only [memPrev, Gate.read_exNum, Gate.read_conj, Gate.read,
    read_pairExpr, Expr.read, hH, hD, hR, hj, hx,
    List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, exists_eq_left', Option.getD_some, column]
  rfl

/-- Generalized correctness of `stepAt` under leading number binders `vs` and
leading set binders `ys`. -/
theorem read_stepAt {M : Structure.{0, 0, 0, 0} sig}
    {D R H V : Real M} {j t : Num M} {ns : List (Num M)} {xs : List (Real M)}
    (hp : Previous D R H j V) (g : Gate) (vs : List (Num M)) (ys : List (Real M)) :
    (stepAt vs.length ys.length g).read (algebra M)
        (vs ++ j :: t :: ns) (ys ++ H :: D :: R :: xs) ↔
      g.read (algebra M) (vs ++ j :: t :: ns) (ys ++ V :: xs) := by
  induction g generalizing vs ys with
  | eq x y => rfl
  | mem x i =>
    unfold stepAt
    split_ifs with hlt heq
    · simp only [Gate.read]
      rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · subst heq
      have hV : (ys ++ V :: xs)[ys.length]? = some V := by
        simp
      simpa [Gate.read, hV, algebra] using read_memPrev hp x vs ys
    · have hgt : ys.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
      subst hk
      have h1 : (ys ++ H :: D :: R :: xs)[ys.length + k + 1 + 2]? = xs[k]? := by
        have := getElem?_append_at ys (H :: D :: R :: xs) (k + 3)
        simpa [Nat.add_assoc] using this
      have h2 : (ys ++ V :: xs)[ys.length + k + 1]? = xs[k]? := by
        have := getElem?_append_at ys (V :: xs) (k + 1)
        simpa [Nat.add_assoc] using this
      simp only [Gate.read, h1, h2]
  | nand p q ihp ihq =>
    simp only [stepAt, Gate.read, ihp vs ys, ihq vs ys]
  | negNum p ih =>
    simp only [stepAt, Gate.read]
    apply not_congr
    apply exists_congr
    intro a
    exact ih (a :: vs) ys
  | negBlock m p ih =>
    simp only [stepAt, Gate.read]
    apply not_congr
    apply exists_congr
    intro zs
    apply and_congr_right
    intro hlen
    have h := ih vs (zs ++ ys)
    rw [List.length_append, hlen, Nat.add_comm] at h
    simpa [List.append_assoc] using h

/-- Correctness of `step` for an arbitrary `sig`-structure `M` and any
`D, R, H, V` satisfying `Previous D R H j V`. -/
theorem read_step {M : Structure.{0, 0, 0, 0} sig}
    {D R H V : Real M} {j t : Num M} {ns : List (Num M)} {xs : List (Real M)}
    (hp : Previous D R H j V) (g : Gate) :
    (step g).read (algebra M) (j :: t :: ns) (H :: D :: R :: xs) ↔
      g.read (algebra M) (j :: t :: ns) (V :: xs) :=
  read_stepAt hp g [] []

end TR0.Inline
