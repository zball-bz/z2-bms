import TR0.Geometry.FirstStep
import Z2BM4.Source.Foundation.BMS.Ancestor

namespace TR0.Five

open YesMetaZFC.BMS

private theorem series_getElem?_zero (k m : Nat) :
    (series k m)[0]? = some (List.replicate (k + 3) 0) := by
  simp [series]

theorem series_group_getElem? (k m i d : Nat) (hi : i ≤ m) (hd : d < 3) :
    (series k m)[3 * i + 1 + d]? = (group k)[d]? := by
  induction m with
  | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hd_cases with rfl | rfl | rfl <;> simp [series, group]
  | succ m ih =>
      rw [series_succ]
      by_cases hle : i ≤ m
      · have hlt : 3 * i + 1 + d < (series k m).length := by
          rw [series_length]
          omega
        rw [List.getElem?_append_left hlt]
        exact ih hle
      · have heq : i = m + 1 := by omega
        subst heq
        have hge : (series k m).length ≤ 3 * (m + 1) + 1 + d := by
          rw [series_length]
          omega
        rw [List.getElem?_append_right hge, series_length]
        have hsub : 3 * (m + 1) + 1 + d - (3 * m + 4) = d := by omega
        rw [hsub]

theorem series_entry_root (k m r : Nat) :
    entry? (series k m) 0 r = if r < k + 3 then some 0 else none := by
  unfold entry?
  rw [series_getElem?_zero]
  by_cases hr : r < k + 3 <;> simp [hr]

theorem series_entry_x (k m i r : Nat) (hi : i ≤ m) :
    entry? (series k m) (3 * i + 1) r = if r < k + 3 then some 1 else none := by
  unfold entry?
  have hcol := series_group_getElem? k m i 0 hi (by omega)
  simp only [Nat.add_zero] at hcol
  rw [hcol]
  by_cases hr : r < k + 3 <;> simp [group, hr]

theorem series_entry_z (k m i r : Nat) (hi : i ≤ m) :
    entry? (series k m) (3 * i + 2) r =
      if r = 0 then some 2 else if r < k + 3 then some 1 else none := by
  unfold entry?
  have hcol := series_group_getElem? k m i 1 hi (by omega)
  have hidx : 3 * i + 1 + 1 = 3 * i + 2 := by omega
  rw [hidx] at hcol
  rw [hcol]
  cases r with
  | zero => simp [group]
  | succ r =>
      by_cases hr : r + 1 < k + 3
      · have hr' : r < k + 2 := by omega
        simp [group, hr']
      · simp [group, hr]

theorem series_entry_v (k m i r : Nat) (hi : i ≤ m) :
    entry? (series k m) (3 * i + 3) r =
      if r = 0 then some 3 else if r = 1 then some 1 else if r < k + 3 then some 0 else none := by
  unfold entry?
  have hcol := series_group_getElem? k m i 2 hi (by omega)
  have hidx : 3 * i + 1 + 2 = 3 * i + 3 := by omega
  rw [hidx] at hcol
  rw [hcol]
  cases r with
  | zero => simp [group]
  | succ r =>
      cases r with
      | zero => simp [group]
      | succ r =>
          by_cases hr : r + 2 < k + 3
          · have hr' : r < k + 1 := by omega
            simp [group, hr']
          · simp [group, hr]

private theorem series_entry_none_of_height_le (k m c r : Nat) (hr : k + 3 ≤ r) :
    entry? (series k m) c r = none := by
  by_cases hc : c = 0
  · subst hc
    rw [series_entry_root]
    have hnot : ¬ r < k + 3 := by omega
    simp [hnot]
  · by_cases hlt : c < (series k m).length
    · rw [series_length] at hlt
      let i := (c - 1) / 3
      let d := (c - 1) % 3
      have hi : i ≤ m := by omega
      have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      have hnot : ¬ r < k + 3 := by omega
      rcases hd with hd0 | hd1 | hd2
      · have hceq : c = 3 * i + 1 := by omega
        rw [hceq, series_entry_x k m i r hi]
        simp [hnot]
      · have hceq : c = 3 * i + 2 := by omega
        rw [hceq, series_entry_z k m i r hi]
        have hr0 : r ≠ 0 := by omega
        simp [hr0, hnot]
      · have hceq : c = 3 * i + 3 := by omega
        rw [hceq, series_entry_v k m i r hi]
        have hr0 : r ≠ 0 := by omega
        have hr1 : r ≠ 1 := by omega
        simp [hr0, hr1, hnot]
    · unfold entry?
      have hnone : (series k m)[c]? = none := List.getElem?_eq_none (by omega)
      simp [hnone]

private theorem series_entry_zero_pos (k m c : Nat) (hpos : 0 < c)
    (hlt : c < (series k m).length) :
    ∃ v, entry? (series k m) c 0 = some v ∧ 0 < v := by
  rw [series_length] at hlt
  let i := (c - 1) / 3
  let d := (c - 1) % 3
  have hi : i ≤ m := by omega
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd with hd0 | hd1 | hd2
  · have hceq : c = 3 * i + 1 := by omega
    refine ⟨1, ?_, by omega⟩
    rw [hceq, series_entry_x k m i 0 hi]
    simp
  · have hceq : c = 3 * i + 2 := by omega
    refine ⟨2, ?_, by omega⟩
    rw [hceq, series_entry_z k m i 0 hi]
    simp
  · have hceq : c = 3 * i + 3 := by omega
    refine ⟨3, ?_, by omega⟩
    rw [hceq, series_entry_v k m i 0 hi]
    simp

theorem parent_root (k m r : Nat) : parent r (series k m) 0 = none := by
  apply parent_eq_none_iff.mpr
  right
  intro c hc
  omega

theorem parent_of_height_le (k m r c : Nat) (hr : k + 3 ≤ r) :
    parent r (series k m) c = none := by
  apply parent_eq_none_iff.mpr
  right
  intro j _
  have htarget : entry? (series k m) c r = none := series_entry_none_of_height_le k m c r hr
  cases r with
  | zero => simp [parentEligible, htarget]
  | succ r =>
      simp only [parentEligible_succ_eq_entryLess, entryLess, htarget]
      cases entry? (series k m) j (r + 1) <;> simp

theorem parent_zero_x (k m i : Nat) (hi : i ≤ m) :
    parent 0 (series k m) (3 * i + 1) = some 0 := by
  apply parent_eq_some_iff.mpr
  have hlen : 3 * i + 1 < (series k m).length := by
    rw [series_length]
    omega
  refine ⟨hlen, by omega, ?_, ?_⟩
  · simp [parentEligible, series_entry_root, series_entry_x k m i 0 hi]
  · intro c hc helig
    by_cases hc0 : c = 0
    · omega
    · have hclt : c < (series k m).length := Nat.lt_trans hc hlen
      rcases series_entry_zero_pos k m c (by omega) hclt with ⟨v, hv, hvpos⟩
      simp only [parentEligible, hv, series_entry_x k m i 0 hi] at helig
      simp only [Nat.zero_lt_succ, ↓reduceIte, decide_eq_true_eq] at helig
      omega

theorem parent_zero_z (k m i : Nat) (hi : i ≤ m) :
    parent 0 (series k m) (3 * i + 2) = some (3 * i + 1) := by
  apply parent_eq_some_iff.mpr
  have hlen : 3 * i + 2 < (series k m).length := by
    rw [series_length]
    omega
  refine ⟨hlen, by omega, ?_, ?_⟩
  · simp [parentEligible, series_entry_x k m i 0 hi, series_entry_z k m i 0 hi]
  · intro c hc _
    omega

theorem parent_zero_v (k m i : Nat) (hi : i ≤ m) :
    parent 0 (series k m) (3 * i + 3) = some (3 * i + 2) := by
  apply parent_eq_some_iff.mpr
  have hlen : 3 * i + 3 < (series k m).length := by
    rw [series_length]
    omega
  refine ⟨hlen, by omega, ?_, ?_⟩
  · simp [parentEligible, series_entry_z k m i 0 hi, series_entry_v k m i 0 hi]
  · intro c hc _
    omega

private theorem parent_succ_eq_zero_of_prev_zero {k m r c : Nat}
    (hprev : parent r (series k m) c = some 0)
    (hlen : c < (series k m).length)
    (hval : entry? (series k m) c (r + 1) = some 1)
    (hr : r + 1 < k + 3) :
    parent (r + 1) (series k m) c = some 0 := by
  have hpos : 0 < c := Nat.zero_lt_of_lt (parent_some_lt hprev)
  apply parent_eq_some_iff.mpr
  refine ⟨hlen, hpos, ?_, ?_⟩
  · simp only [parentEligible_succ_eq_entryLess, Bool.and_eq_true]
    refine ⟨direct_parent_isAncestor hprev, ?_⟩
    simp [entryLess, series_entry_root, hr, hval]
  · intro j _ hj
    have hanc : isAncestor (series k m) r j c = true :=
      parentEligible_succ_isAncestor hj
    rcases (isAncestor_iff_of_parent_some hprev).mp hanc with rfl | hanc0
    · exact Nat.le_refl 0
    · rw [isAncestor_eq_false_of_parent_none (parent_root k m r)] at hanc0
      simp at hanc0

theorem parent_pos_x (k m i r : Nat) (hi : i ≤ m) (hpos : 0 < r) (hr : r < k + 3) :
    parent r (series k m) (3 * i + 1) = some 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
      have hlen : 3 * i + 1 < (series k m).length := by
        rw [series_length]
        omega
      have hval : entry? (series k m) (3 * i + 1) (r + 1) = some 1 := by
        rw [series_entry_x k m i (r + 1) hi, if_pos hr]
      have hprev : parent r (series k m) (3 * i + 1) = some 0 := by
        cases r with
        | zero => exact parent_zero_x k m i hi
        | succ s => exact ih (by omega) (by omega)
      exact parent_succ_eq_zero_of_prev_zero hprev hlen hval hr

theorem parent_one_z (k m i : Nat) (hi : i ≤ m) :
    parent 1 (series k m) (3 * i + 2) = some 0 := by
  have hlen : 3 * i + 2 < (series k m).length := by
    rw [series_length]
    omega
  have hx : parent 0 (series k m) (3 * i + 1) = some 0 := parent_zero_x k m i hi
  have hz : parent 0 (series k m) (3 * i + 2) = some (3 * i + 1) := parent_zero_z k m i hi
  have hanc0 : isAncestor (series k m) 0 0 (3 * i + 2) = true :=
    (isAncestor_iff_of_parent_some hz).mpr (Or.inr (direct_parent_isAncestor hx))
  apply parent_eq_some_iff.mpr
  refine ⟨hlen, by omega, ?_, ?_⟩
  · simp only [parentEligible_succ_eq_entryLess, Bool.and_eq_true]
    refine ⟨hanc0, ?_⟩
    simp [entryLess, series_entry_root, series_entry_z k m i 1 hi]
  · intro j _ hj
    have hanc : isAncestor (series k m) 0 j (3 * i + 2) = true :=
      parentEligible_succ_isAncestor hj
    rcases (isAncestor_iff_of_parent_some hz).mp hanc with rfl | hancx
    · simp [parentEligible_succ_eq_entryLess, entryLess,
        series_entry_x k m i 1 hi, series_entry_z k m i 1 hi] at hj
    · rcases (isAncestor_iff_of_parent_some hx).mp hancx with rfl | hanc0'
      · exact Nat.le_refl 0
      · rw [isAncestor_eq_false_of_parent_none (parent_root k m 0)] at hanc0'
        simp at hanc0'

theorem parent_pos_z (k m i r : Nat) (hi : i ≤ m) (hpos : 0 < r) (hr : r < k + 3) :
    parent r (series k m) (3 * i + 2) = some 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
      cases r with
      | zero => exact parent_one_z k m i hi
      | succ s =>
          have hlen : 3 * i + 2 < (series k m).length := by
            rw [series_length]
            omega
          have hval : entry? (series k m) (3 * i + 2) (s + 2) = some 1 := by
            rw [series_entry_z k m i (s + 2) hi]
            simp [hr]
          have hprev : parent (s + 1) (series k m) (3 * i + 2) = some 0 :=
            ih (by omega) (by omega)
          exact parent_succ_eq_zero_of_prev_zero hprev hlen hval hr

theorem parent_one_v (k m i : Nat) (hi : i ≤ m) :
    parent 1 (series k m) (3 * i + 3) = some 0 := by
  have hlen : 3 * i + 3 < (series k m).length := by
    rw [series_length]
    omega
  have hx : parent 0 (series k m) (3 * i + 1) = some 0 := parent_zero_x k m i hi
  have hz : parent 0 (series k m) (3 * i + 2) = some (3 * i + 1) := parent_zero_z k m i hi
  have hv : parent 0 (series k m) (3 * i + 3) = some (3 * i + 2) := parent_zero_v k m i hi
  have hanc0z : isAncestor (series k m) 0 0 (3 * i + 2) = true :=
    (isAncestor_iff_of_parent_some hz).mpr (Or.inr (direct_parent_isAncestor hx))
  have hanc0v : isAncestor (series k m) 0 0 (3 * i + 3) = true :=
    (isAncestor_iff_of_parent_some hv).mpr (Or.inr hanc0z)
  apply parent_eq_some_iff.mpr
  refine ⟨hlen, by omega, ?_, ?_⟩
  · simp only [parentEligible_succ_eq_entryLess, Bool.and_eq_true]
    refine ⟨hanc0v, ?_⟩
    simp [entryLess, series_entry_root, series_entry_v k m i 1 hi]
  · intro j _ hj
    have hanc : isAncestor (series k m) 0 j (3 * i + 3) = true :=
      parentEligible_succ_isAncestor hj
    rcases (isAncestor_iff_of_parent_some hv).mp hanc with rfl | hancz
    · simp [parentEligible_succ_eq_entryLess, entryLess,
        series_entry_z k m i 1 hi, series_entry_v k m i 1 hi] at hj
    · rcases (isAncestor_iff_of_parent_some hz).mp hancz with rfl | hancx
      · simp [parentEligible_succ_eq_entryLess, entryLess,
          series_entry_x k m i 1 hi, series_entry_v k m i 1 hi] at hj
      · rcases (isAncestor_iff_of_parent_some hx).mp hancx with rfl | hanc0'
        · exact Nat.le_refl 0
        · rw [isAncestor_eq_false_of_parent_none (parent_root k m 0)] at hanc0'
          simp at hanc0'

theorem parent_ge_two_v (k m i r : Nat) (hi : i ≤ m) (hr : 2 ≤ r) :
    parent r (series k m) (3 * i + 3) = none := by
  by_cases hlt : r < k + 3
  · apply parent_eq_none_iff.mpr
    right
    intro j _
    cases r with
    | zero => omega
    | succ s =>
        have hv : entry? (series k m) (3 * i + 3) (s + 1) = some 0 := by
          rw [series_entry_v k m i (s + 1) hi]
          have hs : s ≠ 0 := by omega
          simp [hs, hlt]
        simp only [parentEligible_succ_eq_entryLess, entryLess, hv]
        cases entry? (series k m) j (s + 1) <;> simp
  · exact parent_of_height_le k m r (3 * i + 3) (by omega)

theorem parents (k m : Nat) :
    (∀ r, parent r (series k m) 0 = none) ∧
    (∀ r c, k + 3 ≤ r → parent r (series k m) c = none) ∧
    (∀ i, i ≤ m →
      let x := 3 * i + 1
      let A := series k m
      parent 0 A x = some 0 ∧
      parent 0 A (x + 1) = some x ∧
      parent 0 A (x + 2) = some (x + 1) ∧
      (∀ r, 0 < r → r < k + 3 →
        parent r A x = some 0 ∧ parent r A (x + 1) = some 0) ∧
      parent 1 A (x + 2) = some 0 ∧
      (∀ r, 2 ≤ r → parent r A (x + 2) = none)) := by
  refine ⟨parent_root k m, parent_of_height_le k m, ?_⟩
  intro i hi
  refine ⟨parent_zero_x k m i hi,
    parent_zero_z k m i hi,
    parent_zero_v k m i hi,
    ?_,
    parent_one_v k m i hi,
    fun r hr => parent_ge_two_v k m i r hi hr⟩
  intro r hpos hr
  exact ⟨parent_pos_x k m i r hi hpos hr, parent_pos_z k m i r hi hpos hr⟩

end TR0.Five
