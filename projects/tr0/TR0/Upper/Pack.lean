import TR0.Upper.Addresses

/-!
# Register-block slicing and packing helpers for TR₀ upper bounds

- `listBound`: strict upper bound for all natural numbers in a list.
- `slice a n`: consecutive register indices `[a, a + n)`.
- `defaultBlock w`: width-`w` block of seed default cells, valid whenever `0 < b`.
- `packNamesKeys m w ys us`: packs `m` finite-support names followed by `w` address
  keys into a width-`(m + w)` register block (handling `m = 0` and `w = 0`), with
  validity (`packNamesKeys_before`) and projection lemmas (`names_slice_packNamesKeys`,
  `keys_slice_packNamesKeys`).
-/

set_option autoImplicit false

namespace TR0.Upper.Pool

/-- Strict upper bound for every index appearing in `is`. -/
def listBound (is : List Nat) : Nat :=
  is.foldr max 0 + 1

/-- Every element of `is` lies strictly below `listBound is`. -/
theorem lt_listBound {is : List Nat} {i : Nat} (hi : i ∈ is) : i < listBound is := by
  have hle : i ≤ is.foldr max 0 := by
    induction is with
    | nil => cases hi
    | cons x t ih =>
      rcases List.mem_cons.mp hi with rfl | ht
      · exact Nat.le_max_left i (t.foldr max 0)
      · exact Nat.le_trans (ih ht) (Nat.le_max_right x (t.foldr max 0))
  exact Nat.lt_succ_of_le hle

/-- Consecutive register indices `a, a + 1, ..., a + n - 1`. -/
def slice (a n : Nat) : List Nat :=
  (List.range n).map (a + ·)

@[simp] theorem slice_length (a n : Nat) : (slice a n).length = n := by
  simp [slice]

/-- A width-`w` block of default seed cells. -/
def defaultBlock {Tag : Type} (w : Nat) : Fin w → Z2BMS.Model.Cell Tag :=
  fun _ => ⟨0, 0, .seed⟩

/-- Every cell of `defaultBlock w` is `Before b` whenever `0 < b`. -/
theorem defaultBlock_before {Tag : Type} {w b : Nat} (hb : 0 < b) :
    ∀ i : Fin w, (defaultBlock (Tag := Tag) w i).Before b :=
  fun _ => ⟨hb, Z2BMS.Model.Name.before_seed b⟩

/-- Pack `m` names followed by `w` keys into consecutive slots of a width-`(m + w)` block.
Out-of-bounds entries fall back to default seed cells / zero keys, so exact lengths are
only required by the projection lemmas. -/
def packNamesKeys {Tag : Type} (m w : Nat)
    (ys : List (Z2BMS.Model.Name Tag)) (us : List Nat)
    (i : Fin (m + w)) : Z2BMS.Model.Cell Tag :=
  if i.val < m then
    ⟨0, 0, ys[i.val]?.getD .seed⟩
  else
    ⟨0, us[i.val - m]?.getD 0, .seed⟩

/-- Every cell in `packNamesKeys m w ys us` is `Before b` whenever `0 < b`,
every name in `ys` is `Before b`, and every key in `us` lies below `b`. -/
theorem packNamesKeys_before {Tag : Type} {m w b : Nat}
    {ys : List (Z2BMS.Model.Name Tag)} {us : List Nat}
    (hb : 0 < b)
    (hys : ∀ Y ∈ ys, Y.Before b)
    (hus : ∀ u ∈ us, u < b) :
    ∀ i : Fin (m + w), (packNamesKeys m w ys us i).Before b := by
  intro i
  unfold packNamesKeys
  split
  · refine ⟨hb, ?_⟩
    cases hget : ys[i.val]? with
    | none => exact Z2BMS.Model.Name.before_seed b
    | some Y => exact hys Y (List.mem_of_getElem? hget)
  · refine ⟨?_, Z2BMS.Model.Name.before_seed b⟩
    cases hget : us[i.val - m]? with
    | none => exact hb
    | some u => exact hus u (List.mem_of_getElem? hget)

/-- Reading names from `slice a m` after installing `packNamesKeys m w ys us` at `a`
under renaming `g` recovers `ys.map (Name.rename g)`. -/
theorem names_slice_packNamesKeys {Tag : Type} {k a m w : Nat}
    {r : Pool Tag k} {g : Nat → Nat}
    {ys : List (Z2BMS.Model.Name Tag)} {us : List Nat}
    (hys : ys.length = m)
    (hblk : ∀ i : Fin (m + w), r.reg (a + i.val) = (packNamesKeys m w ys us i).rename g) :
    names r (slice a m) = ys.map (Z2BMS.Model.Name.rename g) := by
  apply List.ext_getElem
  · simp [names, hys]
  · intro i hi1 hi2
    have him : i < m := by simpa [names] using hi1
    have hhi : i < m + w := Nat.lt_of_lt_of_le him (Nat.le_add_right m w)
    have hbi := hblk ⟨i, hhi⟩
    have hget : ys[i]? = some (ys[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [names, slice, List.getElem_map, List.getElem_range]
    rw [hbi]
    simp [packNamesKeys, him, hget]

/-- Reading keys from `slice (a + m) w` after installing `packNamesKeys m w ys us` at `a`
under renaming `g` recovers `us.map g`. -/
theorem keys_slice_packNamesKeys {Tag : Type} {k a m w : Nat}
    {r : Pool Tag k} {g : Nat → Nat}
    {ys : List (Z2BMS.Model.Name Tag)} {us : List Nat}
    (hus : us.length = w)
    (hblk : ∀ i : Fin (m + w), r.reg (a + i.val) = (packNamesKeys m w ys us i).rename g) :
    keys r (slice (a + m) w) = us.map g := by
  apply List.ext_getElem
  · simp [keys, hus]
  · intro i hi1 hi2
    have hiw : i < w := by simpa [keys] using hi1
    have hhi : m + i < m + w := Nat.add_lt_add_left hiw m
    have hbi := hblk ⟨m + i, hhi⟩
    have hnot : ¬ (m + i < m) := by omega
    have hsub : m + i - m = i := Nat.add_sub_cancel_left m i
    have hget : us[i]? = some (us[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [keys, slice, List.getElem_map, List.getElem_range]
    have hidx : a + m + i = a + (m + i) := Nat.add_assoc a m i
    rw [hidx, hbi]
    simp [packNamesKeys, hnot, hsub, hget]

end TR0.Upper.Pool
