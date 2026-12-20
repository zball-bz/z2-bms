import TR0.Upper.Exact

/-!
# Ordinal consequences of `TR0.Upper.pto_le_cut`

Combines the unconditional upper bound `TR0.Upper.pto_le_cut` with the
comprehension-fragment bounds and geometric brackets to establish:
- `pto_lt_next_ca`: `pto (k + 1) < BMSBounds.pto (k + 2)`,
- `pto_strict_pos`: `StrictMono (fun k => pto (k + 1))`,
- `pto_lt_z2`: `pto n < Z2BM4.z2Ordinal`,
- `pto_one_lt_sso`: `pto 1 < SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive`,
- `sso_lt_later`: `SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive < pto (k + 2)`,
- `calibration_iff_lower`:
  `pto (k + 1) = Z2BMS.Matrix.rank (Five.cut k) ↔ Lower k`.

No pointwise equality `pto (k + 1) = Z2BMS.Matrix.rank (Five.cut k)` is claimed
unconditionally here.
-/

set_option autoImplicit false

namespace TR0

/-- Each shifted `TR₀` norm lies strictly below the next comprehension-fragment
ordinal. -/
theorem pto_lt_next_ca (k : Nat) : pto (k + 1) < BMSBounds.pto (k + 2) :=
  lt_of_le_of_lt (Upper.pto_le_cut k) (Five.between_ca k).2

/-- The shifted norms `k ↦ pto (k + 1)` are strictly increasing. -/
theorem pto_strict_pos : StrictMono (fun k => pto (k + 1)) :=
  strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (pto_lt_next_ca k) (ca_le_pto (k + 2))

/-- Every `TR0.pto n` (including `n = 0`) lies strictly below
`Z2BM4.z2Ordinal`. -/
theorem pto_lt_z2 (n : Nat) : pto n < Z2BM4.z2Ordinal :=
  calc
    pto n ≤ pto (n + 1) := pto_mono (Nat.le_succ n)
    _ < pto (n + 2) := pto_strict_pos (Nat.lt_succ_self n)
    _ ≤ Z2BM4.z2Ordinal := pto_le_z2 (n + 2)

/-- `TR0.pto 1` lies strictly below the small Stegert ordinal. -/
theorem pto_one_lt_sso :
    pto 1 < SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive :=
  lt_of_le_of_lt (Upper.pto_le_cut 0) Five.below_sso

open YesMetaZFC.BMS StabilityFrame in
/-- The small Stegert ordinal lies strictly below `TR0.pto (k + 2)` for every
`k`. -/
theorem sso_lt_later (k : Nat) :
    SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive < pto (k + 2) := by
  have hpiv_height : HeightDescent.height_l SSO.pivot.val = 3 := by
    unfold HeightDescent.height_l
    rw [SSO.pivot_raw]
    decide
  rw [show SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive = BMSBounds.matrixRank SSO.pivot
    from SSO.small_stegert_eq_bms]
  have hpiv_lt : BMSBounds.matrixRank SSO.pivot < BMSBounds.pto 2 := by
    rw [BMSBounds.matrixRank_lt_pto_iff, hpiv_height]
  have hmono : BMSBounds.pto 2 ≤ BMSBounds.pto (k + 2) :=
    BMSBounds.pto_strictMono.monotone (by omega)
  exact lt_of_lt_of_le hpiv_lt (hmono.trans (ca_le_pto (k + 2)))

/-- Given the unconditional upper bound `Upper.upperBound k`, pointwise
calibration reduces to `Lower k`. -/
theorem calibration_iff_lower (k : Nat) :
    pto (k + 1) = Z2BMS.Matrix.rank (Five.cut k) ↔ Lower k := by
  rw [calibration_iff]
  exact ⟨And.left, fun h => ⟨h, Upper.upperBound k⟩⟩

end TR0
