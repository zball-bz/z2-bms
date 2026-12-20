import TR0.Geometry.Shape
import Z2BM4.Source.Foundation.BMS.Expansion

namespace TR0.Five

open YesMetaZFC.BMS

theorem series_succ (k m : Nat) : series k (m + 1) = series k m ++ group k := by
  simp [series, List.replicate_succ', List.flatten_append]

theorem series_length (k m : Nat) : (series k m).length = 3 * m + 4 := by
  induction m with
  | zero =>
      simp [series, group]
  | succ m ih =>
      rw [series_succ, List.length_append, ih]
      simp [group]
      omega

theorem root (k : Nat) : parent 0 (target k) 4 = some 1 := by
  rw [parent]
  have hlen : 4 < (target k).length := by
    simp [target, group]
  rw [if_pos hlen]
  apply greatestBelow?_eq_some_iff.mpr
  refine ⟨by omega, ?_, ?_⟩
  · simp [target, group, entry?]
  · intro j hjlt hpred
    by_cases hle : j ≤ 1
    · exact hle
    · have hcases : j = 2 ∨ j = 3 := by omega
      rcases hcases with rfl | rfl <;> simp [target, group, entry?] at hpred

private theorem parent_succ_eq_none (k r : Nat) : parent (r + 1) (target k) 4 = none := by
  apply parent_eq_none_iff.mpr
  right
  intro c _
  simp only [parentEligible, Bool.and_eq_false_iff]
  right
  have h4 : entry? (target k) 4 (r + 1) = if r < k + 2 then some 0 else none := by
    by_cases hr : r < k + 2 <;> simp [target, group, entry?, hr]
  rw [h4]
  by_cases hr : r < k + 2
  · simp only [hr, ↓reduceIte]
    cases entry? (target k) c (r + 1) <;> simp
  · simp [hr]

theorem active (k : Nat) : maximalParentRow (target k) = some 0 := by
  have hlen : (target k).length = 5 := by
    simp [target, group]
  have hheight : ((target k)[4]?.map List.length).getD 0 = k + 3 := by
    simp [target, group]
  rw [maximalParentRow, hlen]
  dsimp only
  rw [hheight]
  apply greatestBelow?_eq_some_iff.mpr
  refine ⟨by omega, ?_, ?_⟩
  · simp [root k]
  · intro j _ hpred
    cases j with
    | zero => omega
    | succ r =>
        simp [parent_succ_eq_none k r] at hpred

private theorem mapIdx_id_aux {α : Type} (l : List α) :
    l.mapIdx (fun _ x => x) = l := by
  apply List.ext_getElem?
  intro i
  simp [List.getElem?_mapIdx]

private theorem copyBlock_zero_eq (array block : BMSArray) (parentColumn copyNumber : Nat)
    (lastColumn : List Nat) :
    copyBlock array block 0 parentColumn copyNumber lastColumn = block := by
  unfold copyBlock
  calc
    block.mapIdx (fun localColumn column =>
        column.mapIdx (fun row value =>
          if ascending array 0 parentColumn localColumn row then
            match (block.head?.getD [])[row]?, lastColumn[row]? with
            | some firstValue, some lastValue =>
                value + copyNumber * (lastValue - firstValue)
            | _, _ => value
          else
            value))
        = block.mapIdx (fun _ column => column) := by
          apply List.ext_getElem?
          intro i
          simp [ascending, mapIdx_id_aux]
    _ = block := mapIdx_id_aux block

private theorem flatMap_const_range {β : Type} (n : Nat) (ys : List β) :
    (List.range n).flatMap (fun _ => ys) = (List.replicate n ys).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', List.flatten_append]
      simp

private theorem expandRaw_target (k m : Nat) :
    expandRaw (target k) m = series k m := by
  have hlen : (target k).length = 5 := by
    simp [target, group]
  have htake : (target k).take 1 = [List.replicate (k + 3) 0] := by
    simp [target, group]
  have hslice : slice (target k) 1 3 = group k := by
    simp [slice, target, group]
  unfold expandRaw
  rw [hlen]
  dsimp only
  rw [active k]
  dsimp only
  rw [root k]
  dsimp only
  rw [htake, hslice]
  have hcopy : ∀ c : Nat,
      copyBlock (target k) (group k) 0 1 c ((target k)[4]?.getD []) = group k :=
    fun c => copyBlock_zero_eq (target k) (group k) 1 c ((target k)[4]?.getD [])
  simp only [hcopy, flatMap_const_range, series, List.singleton_append]

private theorem uniformHeight_series (k m : Nat) :
    UniformHeight (k + 3) (series k m) := by
  intro col hcol
  simp only [series, List.mem_cons] at hcol
  rcases hcol with rfl | hmem
  · simp
  · rcases List.mem_flatten.mp hmem with ⟨blk, hblk, hcolBlk⟩
    have hEq : blk = group k := List.eq_of_mem_replicate hblk
    subst blk
    simp only [group, List.mem_cons, List.not_mem_nil, or_false] at hcolBlk
    rcases hcolBlk with rfl | rfl | rfl <;> simp <;> omega

private theorem trimHeight_series (k m : Nat) :
    trimHeight (series k m) = k + 3 := by
  have hle : trimHeight (series k m) ≤ k + 3 :=
    trimHeight_le_of_uniform (uniformHeight_series k m)
  have hmem : List.replicate (k + 3) 1 ∈ series k m := by
    simp only [series, List.mem_cons]
    right
    apply List.mem_flatten.mpr
    refine ⟨group k, ?_, ?_⟩
    · exact List.mem_replicate.mpr ⟨Nat.succ_ne_zero m, rfl⟩
    · simp [group]
  have hge : k + 3 ≤ trimHeight (series k m) := by
    calc
      k + 3 = supportHeight (List.replicate (k + 3) 1) :=
        (supportHeight_replicate_one (k + 3)).symm
      _ ≤ trimHeight (series k m) :=
        supportHeight_le_trimHeight_of_mem hmem
  omega

private theorem trimZeroRows_series (k m : Nat) :
    trimZeroRows (series k m) = series k m := by
  unfold trimZeroRows
  rw [trimHeight_series k m]
  calc
    (series k m).map (fun col => col.take (k + 3))
        = (series k m).map id := by
          apply List.map_congr_left
          intro col hcol
          have hlen : col.length = k + 3 := uniformHeight_series k m col hcol
          exact List.take_of_length_le (Nat.le_of_eq hlen)
    _ = series k m := List.map_id _

theorem expansion (k m : Nat) : YesMetaZFC.BMS.expand (target k) m = series k m := by
  rw [YesMetaZFC.BMS.expand, expandRaw_target, trimZeroRows_series]

end TR0.Five
