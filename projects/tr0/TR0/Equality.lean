import TR0.Higher.Chain

/-!
# Exact ordinal calibration of `TR₀` at every positive level

Combines the unconditional upper bound `TR0.Upper.upperBound` (via
`TR0.calibration_iff_lower`) with the uniform tower supply
`TR0.Higher.supplied` (via `TR0.LowerBound.lower_of_supply`) to calibrate
`TR0.pto (k + 1)` unconditionally at every positive level `n = k + 1`:
- `lower`: `TR0.Lower k` for every `k : Nat`,
- `pto_eq_cut`: `pto (k + 1) = Z2BMS.Matrix.rank (Five.cut k)`,
- `pi1_tr0_eq_bms`: for every `n > 0`, `pto n` equals the `GeneratedStrictDescent`
  order type of the explicit five-column generated BM4 matrix of height `n + 2`,
- `ca_lt_tr`: `BMSBounds.pto (k + 1) < pto (k + 1)`,
- `interleaving`: for every `n > 0`, `BMSBounds.pto n < pto n < BMSBounds.pto (n + 1)`,
- `pto_eq_rank_iff`: `pto (k + 1) = rank A ↔ A = Five.cut k`,
- `rank_lt_pto_iff`: `rank A < pto (k + 1) ↔ GeneratedStrictDescent A (Five.cut k)`.

All calibration results apply strictly to positive levels `n = k + 1 ≥ 1`;
no zero-level calibration claim is made here.
-/

set_option autoImplicit false

namespace TR0

open YesMetaZFC.BMS StabilityFrame Z2BMS.Matrix

/-- Unconditional lower bound `Lower k` for every `k`, from uniform tower
supply `Higher.supplied k`. -/
theorem lower (k : Nat) : Lower k :=
  LowerBound.lower_of_supply k (Higher.supplied k)

/-- Unconditional ordinal calibration of `TR₀` at every positive level `k + 1`:
`pto (k + 1)` equals the ordinal rank of the five-column cut `Five.cut k`. -/
theorem pto_eq_cut (k : Nat) : pto (k + 1) = Z2BMS.Matrix.rank (Five.cut k) :=
  (calibration_iff_lower k).mpr (lower k)

section
attribute [local instance] Z2BMS.Matrix.wo

/-- Explicit five-column BM4 matrix calibration of `TR0.pto n` for every
positive `n`: there exists a generated BM4 array `A` with the displayed five
columns (height `n + 2`) whose `GeneratedStrictDescent` order type equals
`pto n`. -/
theorem pi1_tr0_eq_bms (n : Nat) (hn : 0 < n) :
    ∃ A : GeneratedArray,
      A.val.raw =
        [List.replicate (n + 2) 0,
         List.replicate (n + 2) 1,
         2 :: List.replicate (n + 1) 1,
         3 :: 1 :: List.replicate n 0,
         2 :: List.replicate (n + 1) 0] ∧
      pto n = Ordinal.typein GeneratedStrictDescent A := by
  cases n with
  | zero => omega
  | succ k =>
      refine ⟨Five.cut k, ?_, ?_⟩
      · rw [Five.cut_raw]
        rfl
      · exact pto_eq_cut k

end

/-- Strict separation of `TR0.pto (k + 1)` above the comprehension-fragment
ordinal `BMSBounds.pto (k + 1)` for every `k`. -/
theorem ca_lt_tr (k : Nat) : BMSBounds.pto (k + 1) < pto (k + 1) := by
  rw [pto_eq_cut k]
  exact (Five.between_ca k).1

/-- Strict interleaving of `TR0.pto n` between consecutive
comprehension-fragment ordinals for every positive `n`. -/
theorem interleaving (n : Nat) (hn : 0 < n) :
    BMSBounds.pto n < pto n ∧ pto n < BMSBounds.pto (n + 1) := by
  cases n with
  | zero => omega
  | succ k => exact ⟨ca_lt_tr k, pto_lt_next_ca k⟩

/-- Uniqueness of the generated BM4 cut achieving `TR0.pto (k + 1)`. -/
theorem pto_eq_rank_iff (k : Nat) (A : GeneratedArray) :
    pto (k + 1) = rank A ↔ A = Five.cut k := by
  rw [pto_eq_cut k]
  exact ⟨fun h => rank_injective h.symm, fun h => h ▸ rfl⟩

/-- Characterization of generated BM4 arrays with rank strictly below
`TR0.pto (k + 1)` as the strict descendants of `Five.cut k`. -/
theorem rank_lt_pto_iff (k : Nat) (A : GeneratedArray) :
    rank A < pto (k + 1) ↔ GeneratedStrictDescent A (Five.cut k) := by
  rw [pto_eq_cut k]
  exact rank_lt

end TR0
