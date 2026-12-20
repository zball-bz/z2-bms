import Z2BMS.Logic.Norm
import TR0.Theory.FromZ2
import TR0.Theory.Singleton
import TR0.Geometry.Bracket

/-!
# Ordinal norm, proof translations, cofinality, and exact cut criteria for `TR₀`

Defines the proof-theoretic ordinal norm `TR0.pto n` of `TR0.theory n` via
`Z2BMS.Logic.norm`, derives comprehension inside every model of `TR0.theory n`
(`models_ca`), builds genuine Hilbert derivation translations
`BMSBounds.theory n → TR0.theory n → Z2` via soundness and Henkin completeness
(`Z2BMS.Logic.derive`), and proves:
- `ca_le_pto`: `BMSBounds.pto n ≤ pto n`,
- `pto_le_z2`: `pto n ≤ Z2BM4.z2Ordinal`,
- `pto_mono`: `Monotone pto`,
- `pto_cofinal`: `(⨆ k, pto (k + 1)) = Z2BM4.z2Ordinal`.

No pointwise equality `pto (k + 1) = rank (Five.cut k)` is derived from
cofinality; instead, the exact remaining obligations are isolated as `Lower k`
and `UpperBound k` and characterized by `lower_iff`, `upper_iff`, and
`calibration_iff`.
-/

namespace TR0

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BMS.Matrix

/-- The proof-theoretic ordinal norm of `TR0.theory n`, measuring order types
of `TR0.theory n`-provable recursive arithmetic linear-order presentations on
`ℕ` interpreted in `fullModel`. -/
noncomputable def pto (n : Nat) : Ordinal.{0} :=
  Z2BMS.Logic.norm (theory n) (full_models n)

/-- Every model of `TR0.theory n` satisfies parameterized prenex `Π¹ₙ`
comprehension (`BMSBounds.theory n`), via singleton recursion. -/
theorem models_ca {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hm : Theory.Models M (theory n)) :
    Theory.Models M (BMSBounds.theory n) :=
  ca_of_recursion
    (fun _ hs => hm _ (.base hs))
    (fun a ok => hm _ (.recursion a ok))

/-- Genuine Hilbert derivation translation from `BMSBounds.theory n` to
`TR0.theory n`, by soundness, `models_ca`, and Henkin completeness. -/
noncomputable def caToTR {n : Nat} {s : Sentence sig}
    (d : HilbertDerivation (BMSBounds.theory n) [] s) :
    HilbertDerivation (theory n) [] s :=
  Z2BMS.Logic.derive fun _ hm => d.sound (models_ca hm) Env.empty

/-- Genuine Hilbert derivation translation from `TR0.theory n` to `Z2`, by
soundness, `z2_models_tr`, and Henkin completeness. -/
noncomputable def trToZ2 {n : Nat} {s : Sentence sig}
    (d : HilbertDerivation (theory n) [] s) :
    HilbertDerivation Z2 [] s :=
  Z2BMS.Logic.derive fun _ hm => d.sound (z2_models_tr hm n) Env.empty

/-- Map a `BMSBounds.FragmentPresentation n` witness into a
`Z2BMS.Logic.Presentation (theory n)`, reusing the same formula and standard
relation. -/
noncomputable def caPresentationToTR {n : Nat}
    (p : BMSBounds.FragmentPresentation n) :
    Z2BMS.Logic.Presentation (theory n) where
  formula := p.formula
  arithmetic := p.arithmetic
  recursive := p.recursive
  transitive := p.transitive
  comparable := p.comparable
  derivation := caToTR p.proof

/-- Every comprehension-fragment ordinal lies at or below `TR0.pto n`. -/
theorem ca_le_pto (n : Nat) : BMSBounds.pto n ≤ pto n := by
  apply Ordinal.iSup_le
  intro p
  have hle := Z2BMS.Logic.presentation_le (caPresentationToTR p) (full_models n)
  have heq : Ordinal.type p.toPresentation.lt = (caPresentationToTR p).type (full_models n) := by
    unfold Z2BMS.Logic.Presentation.type
    rfl
  exact heq.trans_le hle

/-- Every `TR0.pto n` lies at or below `Z2BM4.z2Ordinal`. -/
theorem pto_le_z2 (n : Nat) : pto n ≤ Z2BM4.z2Ordinal := by
  rw [← Z2BMS.Logic.norm_z2]
  exact Z2BMS.Logic.norm_mono_of_map (full_models n) fullModel_models trToZ2

/-- `TR0.pto` is monotone in the operator prefix complexity bound. -/
theorem pto_mono : Monotone pto :=
  fun n m hnm =>
    Z2BMS.Logic.norm_mono (theory_mono hnm) (full_models n) (full_models m)

/-- The shifted norms `TR0.pto (k + 1)` are cofinal in `Z2BM4.z2Ordinal`. -/
theorem pto_cofinal : (⨆ k, pto (k + 1)) = Z2BM4.z2Ordinal := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun k => pto_le_z2 (k + 1)
  · rw [← Five.cuts_cofinal]
    apply Ordinal.iSup_le
    intro k
    calc
      rank (Five.cut k) ≤ BMSBounds.pto (k + 2) := (Five.between_ca k).2.le
      _ ≤ pto (k + 2) := ca_le_pto (k + 2)
      _ ≤ ⨆ j, pto (j + 1) := Ordinal.le_iSup (fun j => pto (j + 1)) (k + 1)

/-- Remaining lower-bound obligation for calibrating `pto (k + 1)` at
`rank (Five.cut k)`. -/
def Lower (k : Nat) : Prop :=
  ∀ m, ∃ p : Z2BMS.Logic.Presentation (theory (k + 1)),
    rank (child (Five.cut k) m) < p.type (full_models (k + 1))

/-- Remaining upper-bound obligation for calibrating `pto (k + 1)` at
`rank (Five.cut k)`. -/
def UpperBound (k : Nat) : Prop :=
  ∀ p : Z2BMS.Logic.Presentation (theory (k + 1)),
    p.type (full_models (k + 1)) ≤ rank (Five.cut k)

/-- Exact characterization of the lower bound `rank (Five.cut k) ≤ pto (k + 1)`. -/
theorem lower_iff (k : Nat) : rank (Five.cut k) ≤ pto (k + 1) ↔ Lower k := by
  rw [Five.lower_iff]
  constructor
  · intro h m
    by_contra hno
    push Not at hno
    exact not_le_of_gt (h m) (Ordinal.iSup_le hno)
  · intro h m
    obtain ⟨p, hp⟩ := h m
    exact lt_of_lt_of_le hp (Z2BMS.Logic.presentation_le p (full_models (k + 1)))

/-- Exact characterization of the upper bound `pto (k + 1) ≤ rank (Five.cut k)`. -/
theorem upper_iff (k : Nat) : pto (k + 1) ≤ rank (Five.cut k) ↔ UpperBound k :=
  Z2BMS.Logic.norm_le_iff (full_models (k + 1))

/-- Exact pointwise calibration criterion for `pto (k + 1) = rank (Five.cut k)`. -/
theorem calibration_iff (k : Nat) :
    pto (k + 1) = rank (Five.cut k) ↔ Lower k ∧ UpperBound k := by
  rw [le_antisymm_iff, and_comm, lower_iff, upper_iff]

end TR0
