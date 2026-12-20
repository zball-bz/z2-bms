import TR0.Upper.Complete
import TR0.Upper.NoRaw
import TR0.Upper.SplitLimit
import TR0.Upper.RegisterOutcome

/-!
# Exact upper-bound calibration for `TR0.theory (k + 1)`

- `complete_generic`: generically over `Pool.basis Tag k`, every closed limit
  model of `(rules r).eval` satisfies `Complete` up to block depth `k + 1`.
- `models_generic`: generically over `Pool.basis Tag k`, every closed limit
  model of `(rules r).eval` models `TR0.theory (k + 1)`.
- `presentation_lt_cut`: every `TR0.theory (k + 1)` presentation has order type
  strictly below `Z2BMS.Matrix.rank (TR0.Five.cut k)`.
- `upperBound`, `pto_le_cut`: establish `TR0.UpperBound k` and
  `TR0.pto (k + 1) ≤ Z2BMS.Matrix.rank (TR0.Five.cut k)`.
-/

set_option autoImplicit false

open Z2BMS.Logic
open YesMetaZFC.Logic FirstOrder

namespace TR0.Upper

private theorem list_exists_rep {α β : Type} {f : α → β}
    (hf : Function.Surjective f) (ys : List β) :
    ∃ xs : List α, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y t ih =>
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨xs, rfl⟩ := ih
    exact ⟨x :: xs, rfl⟩

/-- Generically over `Pool.basis Tag k`, every closed limit model of
`(rules r).eval` satisfies `Complete` at depth `k + 1`. -/
theorem complete_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        Complete (Universe.model (rules r).eval L cl) (k + 1)) := by
  let E := (rules r).eval
  refine ((outcome_generic (k := k) E (rules r).persistent).both
    ((direct_generic (k := k) r).both
    ((no_split_generic (k := k) r).both
      (no_raw_generic (k := k) r)))).imp ?_
  intro L ⟨hOut, hDir, hSplit, hRaw⟩ cl g hg D R Ns Xs hwo
  obtain ⟨d, rfl⟩ := Universe.real_surjective E L D
  obtain ⟨r0, rfl⟩ := Universe.real_surjective E L R
  obtain ⟨ns, rfl⟩ := list_exists_rep (Universe.num_surjective L) Ns
  obtain ⟨xs, rfl⟩ := list_exists_rep (Universe.real_surjective E L) Xs
  rcases hOut g ns d r0 xs with ⟨Y, us, hD⟩ | ⟨u, x, U, J, i, us, hS⟩ | ⟨u, x, z, hR⟩
  · refine ⟨Universe.real E L Y, hDir cl g d r0 Y ns xs us hg ?_⟩
    exact L.imp hD fun p hp =>
      ⟨⟨by simpa only [Pool.names, List.map_cons] using hp.1.1,
        hp.1.2⟩,
       by simpa only [Pool.Evidence, Pool.names, Pool.keys, List.map_cons, List.map_take] using hp.2⟩
  · exact False.elim (hSplit cl g ns d r0 xs u x U J i us hg hwo hS)
  · exact False.elim (hRaw cl g ns d r0 xs u x z hwo
      (L.imp hR fun _ hp =>
        ⟨by simpa only [Pool.names, List.map_cons] using hp.2.2.2.1,
         hp.2.2.2.2.1,
         hp.2.1⟩)
      (L.imp hR fun _ hp => hp.2.2.2.2.2.1)
      (L.imp hR fun _ hp => hp.2.2.1)
      (L.imp hR fun _ hp => hp.2.2.2.2.2.2.1)
      (L.imp hR fun _ hp => hp.2.2.2.2.2.2.2))

/-- Generically over `Pool.basis Tag k`, every closed limit model of
`(rules r).eval` models `TR0.theory (k + 1)`. -/
theorem models_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        Theory.Models (Universe.model (rules r).eval L cl) (TR0.theory (k + 1))) :=
  ((gateCA_generic (k := k) r).both
    ((ca_models_generic (k := k) r).both (complete_generic (k := k) r))).imp
    fun _ ⟨hgate, hbase, hcompL⟩ cl =>
      theory_of_complete (hgate cl) (hbase cl) (hcompL cl)

/-- Every `TR0.theory (k + 1)` presentation has order type strictly below
`Z2BMS.Matrix.rank (TR0.Five.cut k)`. -/
theorem presentation_lt_cut (k : Nat)
    (p : Z2BMS.Logic.Presentation (TR0.theory (k + 1))) :
    p.type (TR0.full_models (k + 1)) < Z2BMS.Matrix.rank (TR0.Five.cut k) :=
  presentation_lt_of_models k (fun r => (rules r).eval) rules_eval_seed
    (fun r => models_generic (k := k) r) p

/-- Upper-bound calibration obligation `TR0.UpperBound k`. -/
theorem upperBound (k : Nat) : TR0.UpperBound k :=
  fun p => (presentation_lt_cut k p).le

/-- Proof-theoretic ordinal upper bound `TR0.pto (k + 1) ≤ rank (TR0.Five.cut k)`. -/
theorem pto_le_cut (k : Nat) :
    TR0.pto (k + 1) ≤ Z2BMS.Matrix.rank (TR0.Five.cut k) :=
  (TR0.upper_iff k).mpr (upperBound k)

end TR0.Upper
