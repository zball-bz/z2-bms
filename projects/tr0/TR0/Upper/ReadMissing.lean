import TR0.Upper.EarlyTruth
import TR0.Upper.PairRead

/-!
# Limit readings for `Pool.missingP` and `EarlierBit`

- `missing_read_generic`: generically over `Pool.basis Tag k`, `L (Pool.missingP E g ns D R xs u i)`
  is equivalent to the absence of a solution `H` in `Pool.Domain E L (Inline.width g) u (D :: R :: xs)`
  satisfying `Inline.Sol` in `Universe.model E L cl` (at `i.map (Universe.num L)`).
- `earlier_read`: `L`-truth of `EarlierBit` at register `R`, optional index `i`, and stage `j`
  is equivalent to the corresponding `DiagramColumns.column` relation in `Universe.model E L cl`.
-/

set_option autoImplicit false

open Z2BMS.Logic

namespace TR0.Upper

/-- Generically over `Pool.basis Tag k`, for every closed limit model
`M = Universe.model (rules r).eval L cl`, every gate `g` of depth at most `k + 1`,
and every row-`(k + 1)` live anchor `u`, `L (Pool.missingP E g ns D R xs u i)` holds
iff no `H` in `Pool.Domain E L (Inline.width g) u (D :: R :: xs)` satisfies
`Inline.Sol` at `i.map (Universe.num L)`. -/
theorem missing_read_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    let E := (rules r).eval
    (Pool.basis Tag k).Generic (fun L =>
      ∀ (cl : Universe.Closed L) (g : Gate) (ns : List Nat) (D R : Nat) (xs : List Nat)
        (u : Nat) (i : Option Nat),
        g.depth ≤ k + 1 →
        L (fun p => p.F.live (k + 1) (p.reg u).key) →
        (L (Pool.missingP E g ns D R xs u i) ↔
          ¬ ∃ H, Pool.Domain E L (Inline.width g) u (D :: R :: xs) H ∧
            Inline.Sol (Universe.model E L cl) g (Universe.real E L D) (Universe.real E L R)
              (ns.map (Universe.num L)) (xs.map (Universe.real E L)) H
              (i.map (Universe.num L)))) := by
  dsimp only
  let E := (rules r).eval
  refine (Pool.gap_generic (T := Tag) (k := k) E (rules r).persistent).imp ?_
  intro L hgap cl g ns D R xs u i hgd hlive
  cases i with
  | none =>
    have hfd : (Inline.full g).depth ≤ k + 1 := by
      rw [Inline.depth_full]
      exact hgd
    have hg := hgap cl (Inline.width g) u (Inline.full g) ns (D :: R :: xs)
      (Inline.width_pos g) (Nat.le_of_lt (Inline.full_width_lt g)) hfd hlive
    change L (fun p => Gap E p.F.s (k + 1) (Inline.width g) (p.reg u).key
      (Inline.full g) (p.nums ns) (p.names (D :: R :: xs))) ↔ _
    rw [hg]
    refine not_congr (exists_congr fun H => and_congr_right fun _ => ?_)
    exact Inline.read_full g
  | some b =>
    have hpd : (Inline.part g).depth ≤ k + 1 := by
      rw [Inline.depth_part]
      exact hgd
    have hg := hgap cl (Inline.width g) u (Inline.part g) (b :: ns) (D :: R :: xs)
      (Inline.width_pos g) (Nat.le_of_lt (Inline.part_width_lt g)) hpd hlive
    change L (fun p => Gap E p.F.s (k + 1) (Inline.width g) (p.reg u).key
      (Inline.part g) (p.nums (b :: ns)) (p.names (D :: R :: xs))) ↔ _
    rw [hg]
    refine not_congr (exists_congr fun H => and_congr_right fun _ => ?_)
    exact Inline.read_part g

/-- `L`-truth of `EarlierBit` at register `R`, optional index `i`, and stage `j`
equals the corresponding `DiagramColumns.column` condition in `Universe.model E L cl`. -/
theorem earlier_read {k : Nat} (E : Eval Tag) (L : SSO.Limit (Pool Tag k))
    (cl : Universe.Closed L) (R : Nat) (i : Option Nat) (j : Nat) :
    L (fun p => EarlierBit E p.F.s (p.reg R).name (i.map (fun b => (p.reg b).num)) (p.reg j).num) ↔
      ∀ t, i.map (Universe.num L) = some t →
        Z2BM4.DiagramColumns.column (M := Universe.model E L cl)
          (Universe.real E L R) (Universe.num L j) t := by
  cases i with
  | none =>
    simp only [Option.map_none, EarlierBit, reduceCtorEq, false_implies]
    exact iff_of_true (SSO.Limit.all fun _ => trivial) (fun _ => trivial)
  | some b =>
    simp only [Option.map_some, EarlierBit, Option.some.injEq]
    constructor
    · intro h t ht
      rw [← ht]
      exact (column_read_limit E L cl j b R).mpr h
    · intro h
      exact (column_read_limit E L cl j b R).mp (h (Universe.num L b) rfl)

end TR0.Upper
