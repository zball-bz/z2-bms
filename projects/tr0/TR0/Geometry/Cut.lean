import TR0.Geometry.Construction
import TR0.Geometry.Parents
import Z2BMS.Matrix.Rank

/-!
# Generated five-column cut arrays and their ordinal-rank limits

Combines the unconditional generation theorem `TR0.Five.generated`, the
expansion-series and active-row results from `TR0.Geometry.FirstStep` (re-exported
via `TR0.Geometry.Parents`), and the ordinal-rank interface in `Z2BMS.Matrix.Rank`.

For each `k : Nat`, `cut k` is a `GeneratedArray` with raw matrix `target k`,
whose `m`-th expansion has raw matrix `series k m`, strictly increasing ordinal
ranks, supremum equal to `rank (cut k)`, and limit characterization `lower_iff`.
No calibration theorem is asserted here.
-/

open YesMetaZFC.BMS StabilityFrame Z2BMS.Matrix

namespace TR0.Five

noncomputable def cut (k : Nat) : GeneratedArray :=
  ⟨Classical.choose (generated k), (Classical.choose_spec (generated k)).1⟩

theorem cut_raw (k : Nat) : (cut k).val.raw = target k :=
  (Classical.choose_spec (generated k)).2

theorem child_raw (k m : Nat) : (child (cut k) m).val.raw = series k m := by
  change ((cut k).val.expand m).raw = series k m
  rw [ValidArray.raw_expand, cut_raw k, expansion k m]

private theorem cut_active (k : Nat) : maximalParentRow (cut k).val.raw = some 0 := by
  rw [cut_raw k]
  exact active k

theorem strict (k : Nat) : StrictMono (fun m => rank (child (cut k) m)) :=
  strictMono_nat_of_lt_succ fun m => child_progress (cut_active k) m

theorem exact_sup (k : Nat) : rank (cut k) = ⨆ m, rank (child (cut k) m) :=
  child_sup (cut_active k)

theorem lower_iff (k : Nat) (o : Ordinal.{0}) :
    rank (cut k) ≤ o ↔ ∀ m, rank (child (cut k) m) < o :=
  limit_criterion (cut_active k)

theorem cut_raw_zero :
    (cut 0).val.raw = [[0, 0, 0], [1, 1, 1], [2, 1, 1], [3, 1, 0], [2, 0, 0]] := by
  rw [cut_raw]
  rfl

theorem cut_raw_one :
    (cut 1).val.raw = [[0, 0, 0, 0], [1, 1, 1, 1], [2, 1, 1, 1], [3, 1, 0, 0], [2, 0, 0, 0]] := by
  rw [cut_raw]
  rfl

end TR0.Five
