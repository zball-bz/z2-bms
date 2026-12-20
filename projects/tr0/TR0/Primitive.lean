import TR0.Equality

/-!
# Primitive-recursive cofinality and norm equality for `TR₀`

Defines the primitive-recursive proof-theoretic ordinal norm `TR0.primitivePto`
and proves unconditionally at every positive level `n = k + 1`:
- `primitive_family`: a sequence of primitive-recursive
  `Z2BMS.Logic.Presentation (TR0.theory (k + 1))` witnesses strictly dominating
  every child `child (Five.cut k) m` and with supremum `rank (Five.cut k)`,
- `primitivePto_le_pto`: `primitivePto n ≤ pto n` for all `n`,
- `primitivePto_eq_pto`: `primitivePto n = pto n` for all `n > 0`,
- `primitive_cofinal`: `α < rank (Five.cut k)` iff some primitive-recursive
  `TR0.theory (k + 1)` presentation has order type strictly above `α`.

No uniform computable extraction of the family and no `n = 0` equality are
claimed here.
-/

set_option autoImplicit false

namespace TR0

open Z2BMS.Matrix

/-- Supremum of order types of primitive-recursive
`Z2BMS.Logic.Presentation (TR0.theory n)` witnesses interpreted in `fullModel`. -/
noncomputable def primitivePto (n : Nat) : Ordinal.{0} :=
  ⨆ p : {p : Z2BMS.Logic.Presentation (TR0.theory n) // PrimrecRel p.lt},
    p.val.type (full_models n)

/-- At every positive level `k + 1`, there exists a sequence of
primitive-recursive `TR0.theory (k + 1)` presentations strictly above every
child of `Five.cut k` whose order-type supremum equals `rank (Five.cut k)`. -/
theorem primitive_family (k : Nat) :
    ∃ p : Nat → Z2BMS.Logic.Presentation (theory (k + 1)),
      (∀ m, PrimrecRel (p m).lt) ∧
      (∀ m, rank (child (Five.cut k) m) < (p m).type (full_models (k + 1))) ∧
      (⨆ m, (p m).type (full_models (k + 1))) = rank (Five.cut k) := by
  obtain ⟨g, ag, hg, hstop⟩ := LowerBound.stops_of_supply k (Higher.supplied k)
  have hex : ∀ m : Nat,
      ∃ p : Z2BMS.Logic.Presentation (theory (k + 1)),
        PrimrecRel p.lt ∧ rank (child (Five.cut k) m) < p.type (full_models (k + 1)) :=
    fun m =>
      LowerBound.exists_primitive_of_guarded_stops
        (LowerBound.height_child_cut k m) (g m) (ag m) (hg m) (hstop m)
  choose p hp_pr hp_gt using hex
  refine ⟨p, hp_pr, hp_gt, le_antisymm ?_ ?_⟩
  · exact Ordinal.iSup_le fun m => (Upper.presentation_lt_cut k (p m)).le
  · rw [Five.lower_iff]
    intro m
    exact lt_of_lt_of_le (hp_gt m)
      (Ordinal.le_iSup (fun i => (p i).type (full_models (k + 1))) m)

/-- Every primitive-recursive presentation is a presentation, so
`primitivePto n ≤ pto n` at every level `n`. -/
theorem primitivePto_le_pto (n : Nat) : primitivePto n ≤ pto n :=
  Ordinal.iSup_le fun p => Z2BMS.Logic.presentation_le p.val (full_models n)

/-- At every positive level `n > 0`, the primitive-recursive norm agrees with
the recursive norm `pto n`. -/
theorem primitivePto_eq_pto (n : Nat) (hn : 0 < n) : primitivePto n = pto n := by
  cases n with
  | zero => omega
  | succ k =>
      apply le_antisymm (primitivePto_le_pto (k + 1))
      rw [pto_eq_cut k]
      obtain ⟨p, hp_pr, _, hp_sup⟩ := primitive_family k
      rw [← hp_sup]
      exact Ordinal.iSup_le fun m =>
        Ordinal.le_iSup
          (fun q : {q : Z2BMS.Logic.Presentation (theory (k + 1)) // PrimrecRel q.lt} =>
            q.val.type (full_models (k + 1)))
          ⟨p m, hp_pr m⟩

/-- Cofinality of primitive-recursive `TR0.theory (k + 1)` presentations in
`rank (Five.cut k)`. -/
theorem primitive_cofinal (k : Nat) (α : Ordinal.{0}) :
    α < rank (Five.cut k) ↔
      ∃ p : Z2BMS.Logic.Presentation (theory (k + 1)),
        PrimrecRel p.lt ∧ α < p.type (full_models (k + 1)) := by
  constructor
  · intro hα
    obtain ⟨p, hp_pr, _, hp_sup⟩ := primitive_family k
    by_contra hno
    push Not at hno
    have hle : (⨆ m, (p m).type (full_models (k + 1))) ≤ α :=
      Ordinal.iSup_le fun m => hno (p m) (hp_pr m)
    rw [hp_sup] at hle
    exact not_le_of_gt hα hle
  · rintro ⟨p, _, hp⟩
    exact lt_trans hp (Upper.presentation_lt_cut k p)

end TR0
