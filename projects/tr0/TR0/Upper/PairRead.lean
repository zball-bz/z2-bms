import TR0.Upper.GapTruth
import TR0.Theory.Tests

/-!
# Limit column reading and generic `pairGap` truth characterization

- `column_read_limit`: reads `DiagramColumns.column` on `Universe.real E L x` at
  limit numbers `Universe.num L i`, `Universe.num L j` as `L`-truth of `E` at
  the Cantor-like quadratic pair code `(i + j) * (i + j) + i`.
- `member_gap_limit`: for a register `x` holding `.app (.gap d w g) (p.nums ns)
  [(p.reg u).key] (p.names xs)` `L`-a.e., relates membership of `Universe.num L i`
  in `Universe.real (rules r).eval L x` to `L`-truth of `Gap`.
- `pair_read_generic`: generically over `Pool.basis Tag k`, for a row-`(k + 1)`
  live anchor `u` and a register `J` holding `.app (.pairGap (k + 1) (Inline.width g)
  (Inline.negBit g)) (p.nums ns) [(p.reg u).key] (p.names (D :: R :: xs))` `L`-a.e.,
  every column bit `column (real J) j t` in `Universe.model (rules r).eval L cl`
  matches the exact exclusion hypothesis of `Inline.exclusion_sol` for
  `Pool.Domain E L (Inline.width g) u (D :: R :: xs)`.
-/

set_option autoImplicit false

open Z2BMS.Logic

namespace TR0.Upper

/-- Reading a column bit of `Universe.real E L x` at limit numbers `num L i` and
`num L j` reduces to `L`-truth of `E` evaluated at the paired value
`(val p i + val p j) * (val p i + val p j) + val p i`. -/
theorem column_read_limit {T : Type} {k : Nat} (E : Eval T) (L : SSO.Limit (Pool T k))
    (cl : Universe.Closed L) (i j x : Nat) :
    Z2BM4.DiagramColumns.column (M := Universe.model E L cl)
      (Universe.real E L x) (Universe.num L i) (Universe.num L j) ↔
    L (fun p => E p.F.s (p.reg x).name
      ((Universe.val p i + Universe.val p j) * (Universe.val p i + Universe.val p j) +
        Universe.val p i)) := by
  obtain ⟨s, hs, hvs⟩ := Universe.exists_add_num E L cl i j
  obtain ⟨m, hm, hvm⟩ := Universe.exists_mul_num E L cl s s
  obtain ⟨q, hq, hvq⟩ := Universe.exists_add_num E L cl m i
  have hpair :
      Z2BM4.DiagramColumns.pair (M := Universe.model E L cl)
        (Universe.num L i) (Universe.num L j) = Universe.num L q := by
    change (Universe.model E L cl).funcInterp .add
      (.cons ((Universe.model E L cl).funcInterp .mul
        (.cons ((Universe.model E L cl).funcInterp .add
          (.cons (Universe.num L i) (.cons (Universe.num L j) .nil)))
        (.cons ((Universe.model E L cl).funcInterp .add
          (.cons (Universe.num L i) (.cons (Universe.num L j) .nil))) .nil)))
      (.cons (Universe.num L i) .nil)) = Universe.num L q
    rw [hs, hm, hq]
  change Z2BM4.DiagramColumns.member (M := Universe.model E L cl)
    (Z2BM4.DiagramColumns.pair (M := Universe.model E L cl)
      (Universe.num L i) (Universe.num L j))
    (Universe.real E L x) ↔ _
  rw [hpair, Universe.member_num_real E L cl q x]
  refine SSO.Limit.congr (L.imp (L.both hvs (L.both hvm hvq)) fun p ⟨h1, h2, h3⟩ => ?_)
  have hv : Universe.val p q =
      (Universe.val p i + Universe.val p j) * (Universe.val p i + Universe.val p j) +
        Universe.val p i := by
    rw [h3, h2, h1]
  rw [hv]

/-- For a register `x` holding `.app (.gap d w g) (p.nums ns) [(p.reg u).key] (p.names xs)`
`L`-almost everywhere, membership of `Universe.num L i` in
`Universe.real (rules r).eval L x` is equivalent to `L`-truth of `Gap` with `i`
prepended to `ns`. -/
theorem member_gap_limit {k : Nat} (r : Nat → Ordinal.{0}) (L : SSO.Limit (Pool Tag k))
    (cl : Universe.Closed L) (d w u x i : Nat) (g : Gate) (ns xs : List Nat)
    (hx : L (fun p => (p.reg x).name =
      .app (.gap d w g) (p.nums ns) [(p.reg u).key] (p.names xs))) :
    Z2BM4.DiagramColumns.member (M := Universe.model (rules r).eval L cl)
      (Universe.num L i) (Universe.real (rules r).eval L x) ↔
    L (fun p => Gap (rules r).eval p.F.s d w (p.reg u).key g
      (p.nums (i :: ns)) (p.names xs)) := by
  rw [Universe.member_num_real (rules r).eval L cl i x]
  refine SSO.Limit.congr (L.imp hx fun p hp => ?_)
  rw [hp, rules_eval_gap]
  rfl

/-- Generically over `Pool.basis Tag k`, for every closed limit model
`M = Universe.model (rules r).eval L cl`, every gate `g` of depth at most `k + 1`,
every row-`(k + 1)` live anchor `u`, and every register `J` registered `L`-a.e. as
`.app (.pairGap (k + 1) (Inline.width g) (Inline.negBit g)) (p.nums ns) [(p.reg u).key]
(p.names (D :: R :: xs))`, every column bit of `real J` matches the exclusion
specification of `Inline.exclusion_sol` for `Pool.Domain E L (Inline.width g) u (D :: R :: xs)`. -/
theorem pair_read_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    (Pool.basis Tag k).Generic (fun L =>
      let E := (rules r).eval
      ∀ (cl : Universe.Closed L) (g : Gate) (D R J u : Nat) (ns xs : List Nat),
        g.depth ≤ k + 1 →
        L (fun p => p.F.live (k + 1) (p.reg u).key) →
        L (fun p => (p.reg J).name =
          .app (.pairGap (k + 1) (Inline.width g) (Inline.negBit g))
            (p.nums ns) [(p.reg u).key] (p.names (D :: R :: xs))) →
        let M := Universe.model E L cl
        ∀ j t : Z2BM4.DiagramColumns.Num M,
          Z2BM4.DiagramColumns.column (M := M) (Universe.real E L J) j t ↔
          ¬ ∃ H : Z2BM4.DiagramColumns.Real M,
            Pool.Domain E L (Inline.width g) u (D :: R :: xs) H ∧
            Inline.Sol M g (Universe.real E L D) (Universe.real E L R)
              (ns.map (Universe.num L)) (xs.map (Universe.real E L)) H (some j) ∧
            ¬ Inline.Bit M g (Universe.real E L D) (Universe.real E L R)
              (ns.map (Universe.num L)) (xs.map (Universe.real E L)) H j t) := by
  let E := (rules r).eval
  refine (Pool.gap_generic (T := Tag) (k := k) E (rules r).persistent).imp ?_
  intro L hgap
  dsimp only
  intro cl g D R J u ns xs hgd hlive hJ j t
  obtain ⟨a, rfl⟩ := Universe.num_surjective L j
  obtain ⟨b, rfl⟩ := Universe.num_surjective L t
  rw [column_read_limit E L cl a b J]
  have hcol :
      L (fun p => E p.F.s (p.reg J).name
        ((Universe.val p a + Universe.val p b) * (Universe.val p a + Universe.val p b) +
          Universe.val p a)) ↔
      L (fun p => Gap E p.F.s (k + 1) (Inline.width g) (p.reg u).key (Inline.negBit g)
        (p.nums (a :: b :: ns)) (p.names (D :: R :: xs))) := by
    refine SSO.Limit.congr (L.imp hJ fun p hp => ?_)
    rw [hp]
    change (rules r).eval _ _ _ ↔ _
    rw [rules_eval_pairGap]
    constructor
    · rintro ⟨j', t', heq, hg⟩
      have hinj := Z2BM4.DiagramPairing.injective
        (M := Item1SchemaChallenge.fullModel) Item1SchemaChallenge.fullModel_models
        (a := Universe.val p a) (b := Universe.val p b) (c := j') (d := t') heq
      obtain ⟨rfl, rfl⟩ := hinj
      exact hg
    · intro hg
      exact ⟨Universe.val p a, Universe.val p b, rfl, hg⟩
  have hnbw : (Inline.negBit g).width ≤ Inline.width g :=
    Nat.le_of_lt (Inline.negBit_width_lt g)
  have hnbd : (Inline.negBit g).depth ≤ k + 1 := by
    rw [Inline.depth_negBit]
    exact hgd
  rw [hcol, hgap cl (Inline.width g) u (Inline.negBit g) (a :: b :: ns) (D :: R :: xs)
    (Inline.width_pos g) hnbw hnbd hlive]
  refine not_congr (exists_congr fun H => and_congr_right fun _ => ?_)
  exact Inline.read_negBit (M := Universe.model E L cl)
    (D := Universe.real E L D) (R := Universe.real E L R) (H := H)
    (j := Universe.num L a) (t := Universe.num L b)
    (ns := ns.map (Universe.num L)) (xs := xs.map (Universe.real E L)) g

end TR0.Upper
