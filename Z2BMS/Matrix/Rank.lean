import Z2BM4.Equality

/-!
# Ordinal ranks of generated BM4 arrays

Generic ordinal-rank interface over `Z2BM4.bm4WellOrdered`:
- `wo`: a named, non-global `IsWellOrder` instance on `GeneratedArray`.
- `rank A`: the order type `Ordinal.typein GeneratedStrictDescent A` below `Z2BM4.bm4Ordinal`.
- `child A m`: the `m`-th expansion of `A` as a `GeneratedArray`.
- `rank_lt`, `rank_injective`, `rank_child_le`.
- `rank_eq_iSup_succ`: for any nonempty array `A`, `rank A = ⨆ m, Order.succ (rank (child A m))`.
- `child_progress`, `child_sup`, `limit_criterion`: strict monotonicity and limit behavior
  when `maximalParentRow A.val.raw = some r`.
-/

open YesMetaZFC.BMS StabilityFrame

namespace Z2BMS.Matrix

/-- Named non-global strict well-order on generated BM4 arrays derived from
`Z2BM4.bm4WellOrdered`. -/
theorem wo : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := Z2BM4.bm4WellOrdered.wellFounded
  trichotomous := fun a b hab hba => by
    rcases Z2BM4.bm4WellOrdered.trichotomy a b with h | h | h
    · exact h
    · exact False.elim (hab h)
    · exact False.elim (hba h)

attribute [local instance] wo

/-- The ordinal rank of a generated BM4 array under `GeneratedStrictDescent`. -/
noncomputable def rank (A : GeneratedArray) : Ordinal.{0} :=
  Ordinal.typein GeneratedStrictDescent A

/-- The `m`-th BM4 expansion of a generated array. -/
def child (A : GeneratedArray) (m : Nat) : GeneratedArray :=
  ⟨A.val.expand m, .expand A.property m⟩

/-- Strict order on ranks coincides with `GeneratedStrictDescent`. -/
theorem rank_lt {A B : GeneratedArray} :
    rank A < rank B ↔ GeneratedStrictDescent A B :=
  Ordinal.typein_lt_typein GeneratedStrictDescent

/-- Distinct generated arrays have distinct ranks. -/
theorem rank_injective : Function.Injective rank :=
  Ordinal.typein_injective GeneratedStrictDescent

/-- When `A` has a maximal parent row, expanding `A` is strictly monotone in the
expansion index: deleting one nonempty copy block takes `child A (m + 1)` to `child A m`. -/
theorem child_strictDescent_succ {A : GeneratedArray} {r : Nat}
    (hr : maximalParentRow A.val.raw = some r) (m : Nat) :
    GeneratedStrictDescent (child A m) (child A (m + 1)) := by
  let context := Classical.choice (exists_expansionContext_of_maximalParentRow_eq_some hr)
  have hLen : context.blockLength ≤ (A.val.expand (m + 1)).raw.length := by
    rw [context.length_expand (m + 1)]
    have hMul : context.blockLength ≤ (m + 1 + 1) * context.blockLength := by
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hDescent : StrictDescent (A.val.expand m) (A.val.expand (m + 1)) := by
    rw [← context.zeroIterate_expand_succ m]
    exact zeroIterate_strictDescent context.blockLength_pos hLen
  simpa [child] using
    RepresentationDescentSystem.generatedStrictDescent_of_strictDescent
      (child A (m + 1)).property hDescent

/-- Every expansion of a nonempty generated array strictly descends from it. -/
theorem child_strictDescent {A : GeneratedArray} (hne : A.val.raw ≠ []) (m : Nat) :
    GeneratedStrictDescent (child A m) A := by
  cases hr : maximalParentRow A.val.raw with
  | none =>
      have hStep : Step (A.val.expand m) A.val := by
        refine ⟨⟨m, rfl⟩, ?_⟩
        intro hEq
        have hLenEq : (A.val.expand m).raw.length = A.val.raw.length :=
          congrArg (fun x : ValidArray => x.raw.length) hEq
        rw [ValidArray.raw_expand, YesMetaZFC.BMS.length_expand] at hLenEq
        have hPos : 0 < A.val.raw.length := List.length_pos_of_ne_nil hne
        obtain ⟨lastIndex, hLast⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
        unfold expandRaw at hLenEq
        rw [hLast, hr] at hLenEq
        simp only [List.length_take] at hLenEq
        omega
      exact Relation.TransGen.single hStep
  | some r =>
      have hStepSucc := child_strictDescent_succ hr m
      rcases descentOrEqual_of_expansionEdge (larger := A.val) ⟨m + 1, rfl⟩ with hEq | hDesc
      · have hChildEq : child A (m + 1) = A := Subtype.ext hEq
        rwa [hChildEq] at hStepSucc
      · have hChildDesc : GeneratedStrictDescent (child A (m + 1)) A := by
          simpa [child] using
            RepresentationDescentSystem.generatedStrictDescent_of_strictDescent
              A.property hDesc
        exact Relation.TransGen.trans hStepSucc hChildDesc

/-- Every expansion of a generated array has rank at most that of the array. -/
theorem rank_child_le (A : GeneratedArray) (m : Nat) :
    rank (child A m) ≤ rank A := by
  by_cases hne : A.val.raw = []
  · have hEq : child A m = A := by
      apply Subtype.ext
      apply ValidArray.ext
      simp [child, ValidArray.raw_expand, YesMetaZFC.BMS.expand, expandRaw, hne, trimZeroRows]
    simp [hEq]
  · exact le_of_lt (rank_lt.mpr (child_strictDescent hne m))

/-- The rank of any nonempty generated array is the supremum of the successors of its
children's ranks. -/
theorem rank_eq_iSup_succ {A : GeneratedArray} (hne : A.val.raw ≠ []) :
    rank A = ⨆ m : Nat, Order.succ (rank (child A m)) := by
  have hBdd : BddAbove (Set.range fun m : Nat => Order.succ (rank (child A m))) :=
    ⟨rank A, by
      rintro _ ⟨m, rfl⟩
      exact Order.succ_le_of_lt (rank_lt.mpr (child_strictDescent hne m))⟩
  apply le_antisymm
  · by_contra hNotLe
    have hLt : (⨆ m : Nat, Order.succ (rank (child A m))) < rank A := lt_of_not_ge hNotLe
    have hLtType : (⨆ m : Nat, Order.succ (rank (child A m))) <
        Ordinal.type GeneratedStrictDescent :=
      lt_trans hLt (Ordinal.typein_lt_type GeneratedStrictDescent A)
    obtain ⟨B, hB⟩ := Ordinal.typein_surj GeneratedStrictDescent hLtType
    have hRankB : rank B = ⨆ m : Nat, Order.succ (rank (child A m)) := hB
    have hDesc : GeneratedStrictDescent B A := rank_lt.mp (hRankB.symm ▸ hLt)
    have hChildLe : ∃ m : Nat, rank B ≤ rank (child A m) := by
      cases hDesc with
      | single hSingle =>
          rcases hSingle.1 with ⟨m, hm⟩
          exact ⟨m, le_of_eq (congrArg rank (Subtype.ext hm))⟩
      | tail hBC hCA =>
          rcases hCA.1 with ⟨m, hm⟩
          have hC : _ = child A m := Subtype.ext hm
          rw [hC] at hBC
          exact ⟨m, le_of_lt (rank_lt.mpr hBC)⟩
    rcases hChildLe with ⟨m, hm⟩
    have hSelfLt : rank B < rank B :=
      lt_of_le_of_lt hm (lt_of_lt_of_le (Order.lt_succ _) (hRankB.symm ▸ le_ciSup hBdd m))
    exact lt_irrefl _ hSelfLt
  · exact ciSup_le fun m => Order.succ_le_of_lt (rank_lt.mpr (child_strictDescent hne m))

/-- When `A` has a maximal parent row, the ranks of its children are strictly increasing. -/
theorem child_progress {A : GeneratedArray} {r : Nat}
    (hr : maximalParentRow A.val.raw = some r) (m : Nat) :
    rank (child A m) < rank (child A (m + 1)) :=
  rank_lt.mpr (child_strictDescent_succ hr m)

/-- When `A` has a maximal parent row, its rank is the supremum of its children's ranks. -/
theorem child_sup {A : GeneratedArray} {r : Nat}
    (hr : maximalParentRow A.val.raw = some r) :
    rank A = ⨆ m : Nat, rank (child A m) := by
  have hne : A.val.raw ≠ [] := by
    intro hEmpty
    simp [maximalParentRow, hEmpty] at hr
  have hBddChild : BddAbove (Set.range fun m : Nat => rank (child A m)) :=
    ⟨rank A, by
      rintro _ ⟨m, rfl⟩
      exact rank_child_le A m⟩
  have hBddSucc : BddAbove (Set.range fun m : Nat => Order.succ (rank (child A m))) :=
    ⟨rank A, by
      rintro _ ⟨m, rfl⟩
      exact Order.succ_le_of_lt (rank_lt.mpr (child_strictDescent hne m))⟩
  rw [rank_eq_iSup_succ hne]
  apply le_antisymm
  · exact ciSup_le fun m =>
      (Order.succ_le_of_lt (child_progress hr m)).trans (le_ciSup hBddChild (m + 1))
  · exact ciSup_le fun m =>
      (Order.le_succ (rank (child A m))).trans (le_ciSup hBddSucc m)

/-- Limit criterion: when `A` has a maximal parent row, `rank A ≤ o` iff every child
has rank strictly below `o`. -/
theorem limit_criterion {A : GeneratedArray} {r : Nat}
    (hr : maximalParentRow A.val.raw = some r) {o : Ordinal.{0}} :
    rank A ≤ o ↔ ∀ m : Nat, rank (child A m) < o := by
  have hne : A.val.raw ≠ [] := by
    intro hEmpty
    simp [maximalParentRow, hEmpty] at hr
  constructor
  · intro hLe m
    exact lt_of_lt_of_le (rank_lt.mpr (child_strictDescent hne m)) hLe
  · intro hLt
    rw [child_sup hr]
    exact ciSup_le fun m => le_of_lt (hLt m)

end Z2BMS.Matrix
