import TR0.Geometry.Cut
import Forest
import Primitive.Lex
import SmallStegert

/-!
# Geometric ordinal brackets for the five-column cut arrays

Places the unconditional generated arrays `TR0.Five.cut k` strictly between the
comprehension-fragment proof-theoretic ordinals `BMSBounds.pto (k+1)` and
`BMSBounds.pto (k+2)`, brackets the small Stegert ordinal
`SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive` between `cut 0` and every
`cut (k+1)`, shows strict monotonicity in `k`, and proves cofinality in
`Z2BM4.z2Ordinal`. No calibration against `TR₀` is assumed here.
-/

open YesMetaZFC.BMS StabilityFrame Z2BMS.Matrix

namespace TR0.Five

attribute [local instance] Z2BMS.Matrix.wo

private theorem rank_eq_matrixRank (a : GeneratedArray) :
    rank a = BMSBounds.matrixRank a := rfl

private theorem height_cut (k : Nat) :
    HeightDescent.height_l (cut k).val = k + 3 := by
  unfold HeightDescent.height_l
  rw [cut_raw k]
  have hu : UniformHeight (k + 3) (target k) := by
    intro col hcol
    simp only [target, group, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hcol
    rcases hcol with rfl | rfl | rfl | rfl | rfl <;>
      simp [List.length_replicate]
  apply le_antisymm (trimHeight_le_of_uniform hu)
  have hmem : List.replicate (k + 3) 1 ∈ target k := by
    simp [target, group]
  calc
    k + 3 = supportHeight (List.replicate (k + 3) 1) := by
      simp [supportHeight_replicate_one]
    _ ≤ trimHeight (target k) := supportHeight_le_trimHeight_of_mem hmem

private theorem height_pivot : HeightDescent.height_l SSO.pivot.val = 3 := by
  unfold HeightDescent.height_l
  rw [SSO.pivot_raw]
  decide

private theorem rank_pivot_eq_sso :
    SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive = rank SSO.pivot := by
  simpa [rank] using SSO.small_stegert_eq_bms

theorem between_ca (k : Nat) :
    BMSBounds.pto (k + 1) < rank (cut k) ∧ rank (cut k) < BMSBounds.pto (k + 2) := by
  have hh : HeightDescent.height_l (cut k).val = k + 3 := height_cut k
  constructor
  · have hle : BMSBounds.pto (k + 1) ≤ rank (cut k) := by
      by_contra hlt
      have hbad : HeightDescent.height_l (cut k).val ≤ k + 1 + 1 :=
        (BMSBounds.matrixRank_lt_pto_iff (k + 1) (cut k)).mp
          (by simpa [rank_eq_matrixRank] using lt_of_not_ge hlt)
      omega
    have hne : BMSBounds.pto (k + 1) ≠ rank (cut k) := by
      intro heq
      have hseed : cut k = Item1Reduction.Oracle.seedMatrix (k + 1 + 2) :=
        (BMSBounds.matrixRank_eq_pto_iff (k + 1) (cut k)).mp
          (by simpa [rank_eq_matrixRank] using heq.symm)
      have hlen : (cut k).val.raw.length =
          (Item1Reduction.Oracle.seedMatrix (k + 1 + 2)).val.raw.length :=
        congrArg (fun a : GeneratedArray => a.val.raw.length) hseed
      rw [cut_raw k] at hlen
      simp [target, group, Item1Reduction.Oracle.seedMatrix, raw_validSeed, seed] at hlen
    exact lt_of_le_of_ne hle hne
  · rw [rank_eq_matrixRank, BMSBounds.matrixRank_lt_pto_iff]
    omega

theorem below_sso :
    rank (cut 0) < SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive := by
  rw [rank_pivot_eq_sso, rank_lt]
  refine (BMSBounds.Primitive.descent_iff (h := 3) (by rw [height_cut]) (by rw [height_pivot])).mpr ?_
  rw [cut_raw_zero, SSO.pivot_raw]
  refine ⟨2, by decide, ?_, 1, by decide, ?_, ?_⟩
  · intro i hi r hr
    match i, hi, r, hr with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ => rfl
  · intro r hr
    match r, hr with
    | 0, _ => rfl
  · decide

theorem sso_lt_later (k : Nat) :
    SSO.Pure.norm SSO.Pure.PiOmega SSO.Pure.Recursive < rank (cut (k + 1)) := by
  rw [rank_pivot_eq_sso]
  have hpiv : rank SSO.pivot < BMSBounds.pto 2 := by
    rw [rank_eq_matrixRank, BMSBounds.matrixRank_lt_pto_iff, height_pivot]
  have hmono : BMSBounds.pto 2 ≤ BMSBounds.pto (k + 2) :=
    BMSBounds.pto_strictMono.monotone (by omega)
  exact lt_of_lt_of_le hpiv (hmono.trans (between_ca (k + 1)).1.le)

theorem cuts_strict : StrictMono (fun k => rank (cut k)) :=
  strictMono_nat_of_lt_succ fun k =>
    (between_ca k).2.trans (between_ca (k + 1)).1

theorem cuts_cofinal : (⨆ k, rank (cut k)) = Z2BM4.z2Ordinal := by
  rw [Z2BM4.z2_eq_bm4]
  change (⨆ k, rank (cut k)) = Ordinal.type GeneratedStrictDescent
  apply le_antisymm
  · exact Ordinal.iSup_le fun k => (Ordinal.typein_lt_type GeneratedStrictDescent (cut k)).le
  · by_contra hlt
    have hsmall : (⨆ k, rank (cut k)) < Ordinal.type GeneratedStrictDescent := lt_of_not_ge hlt
    obtain ⟨a, ha⟩ := Ordinal.typein_surj GeneratedStrictDescent hsmall
    let h := HeightDescent.height_l a.val
    have hlt_pto : rank a < BMSBounds.pto h := by
      rw [rank_eq_matrixRank, BMSBounds.matrixRank_lt_pto_iff]
      omega
    have hmono : BMSBounds.pto h ≤ BMSBounds.pto (h + 1) :=
      BMSBounds.pto_strictMono.monotone (Nat.le_succ h)
    have hlt_cut : rank a < rank (cut h) :=
      lt_of_lt_of_le hlt_pto (hmono.trans (between_ca h).1.le)
    have hle_sup : rank (cut h) ≤ ⨆ k, rank (cut k) :=
      Ordinal.le_iSup (fun k => rank (cut k)) h
    have : rank a < rank a :=
      lt_of_lt_of_le hlt_cut (hle_sup.trans_eq ha.symm)
    exact lt_irrefl _ this

end TR0.Five
