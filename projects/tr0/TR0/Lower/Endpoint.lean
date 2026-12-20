import TR0.Lower.Main
import TR0.Consequences

/-!
# Lower-bound endpoint from supply and unconditional first-level calibration

Packages the uniform supply hypothesis `Supplied h`, proves
`lower_of_supply : Supplied (k + 1) → TR0.Lower k` by wiring `lower_of_sharp`,
`kits`, `stem_guard_sharp`, `header_scoped_guard`, `Forest.diagonal`, and
`root_closed`, and discharges the first level unconditionally via
`first_supply`:
- `TR0.LowerBound.first_supplied : Supplied 1`
- `TR0.LowerBound.first_lower : TR0.Lower 0`
- `TR0.pi11_tr0_eq_cut : TR0.pto 1 = Z2BMS.Matrix.rank (TR0.Five.cut 0)`
- `TR0.ca_one_lt_tr_one : BMSBounds.pto 1 < TR0.pto 1`
-/

set_option autoImplicit false

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Present)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)

/-- Uniform supply of a tower domain `Ω` for every model of `TR0.theory h`,
parameter real `X`, readable forest algebra `D`, readable tree tape `t`, and
solved diagonal call oracle `P`. -/
def Supplied (h : Nat) : Prop :=
  ∀ (M : Uniform.Model) (hm : Theory.Models M (TR0.theory h)) (X : Real M)
    (D : Ops M) (t : TR0.Order.Tape M) (P : Calls M),
    Forest.Readable D → TR0.Order.Readable t → TR0.Order.Tree t →
    System D (RelativeChains.language (TR0.models_ca hm) X h) P →
    ∃ Ω, Supply D (RelativeChains.language (TR0.models_ca hm) X h) P t Ω

/-- Per-child guarded stopping certificate at level `k` from uniform tower
supply at height `k + 1`. -/
theorem stops_of_supply (k : Nat) (sp : Supplied (k + 1)) :
    ∃ g : Nat → Sentence sig,
      (∀ m, Item1IntrinsicArithmeticLeaves.Arithmetic (g m)) ∧
      (∀ m, (g m).TrueIn fullModel) ∧
      ∀ m, GuardedStops (k + 1) (k + 3) (Z2BMS.Matrix.child (Five.cut k) m) (g m) := by
  apply guarded_stops_of_closed k sharpAction
  obtain ⟨J, N, T, j, a, t, hJ, hN, hT, hkit⟩ := kits (k + 1)
  intro m
  rw [render_series k m]
  have hcomb := hkit.both
    ((stem_guard_sharp (k := k) (m := m) j hJ).both (header_scoped_guard (k + 1)))
  refine (Guard.ofTrue ?_).apply hcomb
  intro M ⟨kit, hroot, hsc⟩ hm X hclosed
  letI : Forest.Readable (sharpOps M) := sharp_effective.readable M
  letI : Gear.Readable (J M) := j.readable M
  letI : Nest.Readable (N M) := a.readable M
  letI : TR0.Order.Readable (T M) := t.readable M
  let L := RelativeChains.language (TR0.models_ca hm) X (k + 1)
  have pos : DiagramColumns.below (zero M) (FormalEndpoint.number M (k + 1)) :=
    (FiniteLabels.number_lt (TR0.models_ca hm) 0 (k + 1)).mpr (Nat.succ_pos k)
  obtain ⟨P, ar, sol⟩ := Forest.diagonal (TR0.models_ca hm) X (sharpOps M) pos
  let E : System (sharpOps M) L P := ⟨TR0.models_ca hm, kit.laws, fun g => g, ar, sol⟩
  obtain ⟨Ω, supply⟩ :=
    sp M hm X (sharpOps M) (T M) P (sharp_effective.readable M) (t.readable M) kit.tr E
  have hmem := root_closed E kit supply (m + 1) hsc hclosed
  rwa [hroot] at hmem

/-- Conditional lower bound at level `k` from uniform tower supply at height
`k + 1`. -/
theorem lower_of_supply (k : Nat) (sp : Supplied (k + 1)) : TR0.Lower k := by
  obtain ⟨g, ag, hg, hstop⟩ := stops_of_supply k sp
  exact lower_of_guarded_stops k g ag hg hstop

/-- Unconditional tower supply at height `1` from `first_supply`. -/
theorem first_supplied : Supplied 1 := by
  intro M hm X D t P hD ht tr E
  letI : Forest.Readable D := hD
  letI : TR0.Order.Readable t := ht
  exact ⟨Present, first_supply hm X tr E⟩

/-- Unconditional lower bound at level `0`. -/
theorem first_lower : TR0.Lower 0 :=
  lower_of_supply 0 first_supplied

end TR0.LowerBound

namespace TR0

/-- Unconditional calibration of `TR₀` at level `1`: `TR0.pto 1` equals the
rank of the five-column cut `TR0.Five.cut 0`. -/
theorem pi11_tr0_eq_cut : TR0.pto 1 = Z2BMS.Matrix.rank (TR0.Five.cut 0) :=
  (calibration_iff_lower 0).mpr LowerBound.first_lower

/-- Strict separation of the first level of `TR₀` above the first level of
comprehension. -/
theorem ca_one_lt_tr_one : BMSBounds.pto 1 < TR0.pto 1 := by
  rw [pi11_tr0_eq_cut]
  exact (Five.between_ca 0).1

end TR0
