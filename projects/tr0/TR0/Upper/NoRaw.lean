import TR0.Upper.EarlyTruth
import TR0.Upper.PairRead
import TR0.Upper.Comprehension

/-!
# Generic elimination of `Raw` outcomes in `TR0.Upper.Pool`

- `no_raw_generic`: generically over `Pool.basis Tag k`, no closed limit model
  whose `(D, R)` is an `InternalWO` admits a `Raw`-like configuration: `Prereq D R xs u x`,
  `(reg x).key < (reg z).key`, row-`0` liveness of `(reg z).key`, full-solution
  `Pool.missingP` at `none`, and a `Ban` at `(u, x, z)` at row `k + 1`.
-/

set_option autoImplicit false

open Z2BMS.Logic

namespace TR0.Upper

/-- Generically over `Pool.basis Tag k`, no closed limit model with an internal strict
well-order `(real D, real R)` satisfies `Prereq D R xs u x`, `(reg x).key < (reg z).key`,
row-`0` liveness of `(reg z).key`, `Pool.missingP ... none`, and `Ban ... u x z` at
row `k + 1`. -/
theorem no_raw_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    let E := (rules r).eval
    (Pool.basis Tag k).Generic (fun L =>
      ∀ (cl : Universe.Closed L) (g : Gate) (ns : List Nat) (D R : Nat)
        (xs : List Nat) (u x z : Nat),
        InternalWO (M := Universe.model E L cl) (Universe.real E L D) (Universe.real E L R) →
        L (fun p => p.Prereq D R xs u x) →
        L (fun p => (p.reg x).key < (p.reg z).key) →
        L (fun p => p.F.live 0 (p.reg z).key) →
        L (Pool.missingP E g ns D R xs u none) →
        L (fun p => Ban E p.F.s (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name
          (p.names xs) (p.reg u).key (p.reg x).key (p.reg z).key) →
        False) := by
  dsimp only
  let E := (rules r).eval
  refine ((app_generic (k := k)).both
    (Pool.early_generic (T := Tag) (k := k) E (rules r).persistent)).imp ?_
  intro L ⟨hA, hEr⟩ cl g ns D R xs u x z hwo hpre hxz hzlive hmiss0 hban
  let M := Universe.model E L cl
  obtain ⟨X, hX⟩ := hA (.gap (k + 1) (Inline.width g) (Inline.part g)) ns [u] (D :: R :: xs)
  have hmemX : ∀ j : Nat,
      Z2BM4.DiagramColumns.member (M := M) (Universe.num L j) (Universe.real E L X) ↔
      L (Pool.missingP E g ns D R xs u (some j)) := fun j =>
    member_gap_limit r L cl (k + 1) (Inline.width g) u X j (Inline.part g) ns (D :: R :: xs) hX
  have hcontra : ∀ (i : Option Nat),
      L (fun p => ValidIndex E p.F.s (p.reg D).name (i.map (fun b => (p.reg b).num))) →
      L (Pool.missingP E g ns D R xs u i) →
      L (Pool.earlyP E g ns D R xs u x i) →
      False := by
    intro i hval hmiss hearly
    obtain ⟨p, hp_pre, hp_xz, hp_zlive, hp_ban, hp_val, hp_miss, hp_early⟩ :=
      L.some (L.both hpre (L.both hxz (L.both hzlive
        (L.both hban (L.both hval (L.both hmiss hearly))))))
    have hp_bef : ∀ Y ∈ (p.reg D).name :: (p.reg R).name :: p.names xs,
        Y.Before (p.reg u).key := by
      simpa only [Pool.names, List.map_cons] using hp_pre.1
    have hp_live : p.F.s.e 0 (p.reg z).key p.F.s.a :=
      hp_zlive.trans (p.F.hi.lower (Nat.zero_lt_succ (k + 1)))
    have hp_bad : Bad E p.F.s (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name
        (p.names xs) (p.reg u).key (p.reg x).key :=
      ⟨i.map (fun b => (p.reg b).num), hp_val, hp_miss, hp_early⟩
    exact Ban.excludes (rules r).persistent hp_bef hp_pre.2.1 hp_xz hp_live hp_ban hp_bad
  by_cases hmeet : ∃ y, Z2BM4.DiagramColumns.member (M := M) y (Universe.real E L X) ∧
      Z2BM4.DiagramColumns.member (M := M) y (Universe.real E L D)
  · obtain ⟨y, hyX, hyD, hleast⟩ := hwo.2.2.2 (Universe.real E L X) hmeet
    obtain ⟨i, rfl⟩ := Universe.num_surjective L y
    have hval : L (fun p => ValidIndex E p.F.s (p.reg D).name
        ((some i).map (fun b => (p.reg b).num))) :=
      (Universe.member_num_real E L cl i D).mp hyD
    have hmiss : L (Pool.missingP E g ns D R xs u (some i)) :=
      (hmemX i).mp hyX
    have hearly : L (Pool.earlyP E g ns D R xs u x (some i)) := by
      refine (hEr g ns D R xs u x (some i) hpre).mpr ?_
      rintro ⟨j, hDj, hRji, hMj⟩
      have hjD : Z2BM4.DiagramColumns.member (M := M) (Universe.num L j) (Universe.real E L D) :=
        (Universe.member_num_real E L cl j D).mpr hDj
      have hjX : Z2BM4.DiagramColumns.member (M := M) (Universe.num L j) (Universe.real E L X) :=
        (hmemX j).mpr hMj
      have hcol : Z2BM4.DiagramColumns.column (M := M) (Universe.real E L R)
          (Universe.num L j) (Universe.num L i) :=
        (column_read_limit E L cl j i R).mpr hRji
      exact hleast (Universe.num L j) hjX hjD hcol
    exact hcontra (some i) hval hmiss hearly
  · have hval : L (fun p => ValidIndex E p.F.s (p.reg D).name
        ((none : Option Nat).map (fun b => (p.reg b).num))) :=
      L.full
    have hearly : L (Pool.earlyP E g ns D R xs u x none) := by
      refine (hEr g ns D R xs u x none hpre).mpr ?_
      rintro ⟨j, hDj, _, hMj⟩
      have hjD : Z2BM4.DiagramColumns.member (M := M) (Universe.num L j) (Universe.real E L D) :=
        (Universe.member_num_real E L cl j D).mpr hDj
      have hjX : Z2BM4.DiagramColumns.member (M := M) (Universe.num L j) (Universe.real E L X) :=
        (hmemX j).mpr hMj
      exact hmeet ⟨Universe.num L j, hjX, hjD⟩
    exact hcontra none hval hmiss0 hearly

end TR0.Upper
