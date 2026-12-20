import Forest.Simulation
import TR0.Geometry.Cut

/-!
# Sharpened numeric forest simulation and exact TR0 series rendering

Adapts the upstream simulation proof in `BMSBounds.Forest.Picture.simulate`
(from `bms_row_bounds`: `Forest/Words.lean`, `Forest/Picture.lean`,
`Forest/Depth.lean`, `Forest/Parents.lean`, `Forest/Pointers.lean`,
`Forest/Blocks.lean`, `Forest/Simulation.lean`) by strengthening the
target relation to `SharpStep`:

- Delete last column: unchanged (`∃ x, g = z ++ [x]`).
- Parallel repeat (`maximalRow = 0`): requires `l = i + 1`,
  `∀ k, Word.get v k = 0` (no higher-row parent on the last column),
  and `∃ m, 0 < m ∧ ...`.
- Nested branch (`maximalRow > 0`): requires `mark v r i` and
  `∀ k, r < k → Word.get v k = 0` (highest active pointer on the last column).

The `l = i + 1` clause fails for arbitrary non-generated `ValidArray`s; here
we prove `DepthConsistent` for every `Generated` array by induction on
generation using the direct-parent transport lemmas, and derive `simulate`
under `(hg : Generated a)` and `(ht : HeightDescent.height_l a ≤ h + 1)`.
-/

namespace TR0.LowerBound

open Encodable (encode)
open YesMetaZFC.BMS
open BMSBounds.Forest Word Picture

/-- Every column with a row-0 parent sits at depth exactly one above that parent. -/
def DepthConsistent (a : ValidArray) : Prop :=
  ∀ j i, parent 0 a.raw j = some i → depth a.raw j = depth a.raw i + 1

private theorem parent_zero_of_length_le {A : BMSArray} {j : Nat}
    (hle : A.length ≤ j) : parent 0 A j = none := by
  simp [parent, Nat.not_lt.mpr hle]

theorem depthConsistent_validSeed (height : Nat) :
    DepthConsistent (validSeed height) := by
  intro j i hp
  rw [raw_validSeed] at hp ⊢
  cases height with
  | zero =>
      have hlen : (YesMetaZFC.BMS.seed 0).length = 2 := by simp [YesMetaZFC.BMS.seed]
      have hj : j < 2 := by
        by_contra h
        rw [parent_zero_of_length_le (by omega)] at hp
        cases hp
      have hnone : parent 0 (YesMetaZFC.BMS.seed 0) j = none := by
        apply parent_eq_none_iff.mpr
        right
        intro c _
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> simp [parentEligible, entry?, YesMetaZFC.BMS.seed]
      rw [hnone] at hp
      cases hp
  | succ h =>
      have hlen : (YesMetaZFC.BMS.seed (h + 1)).length = 2 := by simp [YesMetaZFC.BMS.seed]
      have hj : j < 2 := by
        by_contra hge
        rw [parent_zero_of_length_le (by omega)] at hp
        cases hp
      have hi : i < j := parent_some_lt hp
      have hji : j = 1 ∧ i = 0 := by omega
      rcases hji with ⟨rfl, rfl⟩
      simp [depth, entry?, YesMetaZFC.BMS.seed]

private theorem parent_earlier {a : ValidArray} (c : ExpansionContext a) {k m j r : Nat}
    (km : k ≤ m) (b : j < (a.expand k).raw.length) :
    parent r (a.expand k).raw j = parent r (a.expand m).raw j := by
  have bm := lt_of_lt_of_le b (c.length_expand_mono km)
  rw [ValidArray.raw_expand, ValidArray.raw_expand, expand, expand, parent_trim, parent_trim]
  apply parent_eq_of_entry?_eq_below
  · rwa [ValidArray.raw_expand, expand, length_trimZeroRows] at b
  · rwa [ValidArray.raw_expand, expand, length_trimZeroRows] at bm
  · intro i le s
    exact c.entry?_expandRaw_indices_eq_of_lt_length km (lt_of_le_of_lt le b)

private theorem depthConsistent_expand {a : ValidArray}
    (ha : DepthConsistent a) (n : Nat) : DepthConsistent (a.expand n) := by
  intro j i hp
  cases v : maximalParentRow a.raw with
  | none =>
      cases len : a.raw.length with
      | zero =>
          have hraw : (a.expand n).raw = [] := by
            rw [ValidArray.raw_expand, expand, expandRaw, len]
            rfl
          rw [hraw] at hp
          simp [parent] at hp
      | succ l =>
          have heq : expandRaw a.raw n = a.raw.take l := by
            simp [expandRaw, len, v]
          rw [ValidArray.raw_expand, expand, parent_trim, heq] at hp
          have hj : j < l := by
            by_contra hge
            have htl : (a.raw.take l).length ≤ j := by
              rw [List.length_take]
              omega
            rw [parent_zero_of_length_le htl] at hp
            cases hp
          have hi : i < j := parent_some_lt hp
          have hpeq : parent 0 (a.raw.take l) j = parent 0 a.raw j := by
            apply parent_eq_of_entry?_eq_below
            · rw [List.length_take]; omega
            · omega
            · intro b hb r
              unfold entry?
              rw [List.getElem?_take_of_lt (by omega)]
          rw [hpeq] at hp
          have hd_eq : ∀ x, x < l → depth (a.expand n).raw x = depth a.raw x := by
            intro x hx
            rw [ValidArray.raw_expand, expand, depth_trim, heq]
            unfold depth entry?
            rw [List.getElem?_take_of_lt hx]
          rw [hd_eq j hj, hd_eq i (by omega)]
          exact ha j i hp
  | some mr =>
      obtain ⟨c⟩ := exists_expansionContext_of_maximalParentRow_eq_some v
      have hjlen : j < c.copyStart (n + 1) := by
        have hlt : j < (a.expand n).raw.length := by
          by_contra hge
          rw [parent_zero_of_length_le (Nat.le_of_not_lt hge)] at hp
          cases hp
        rwa [c.length_expand n] at hlt
      by_cases hpre : j < c.lastIndex
      · have hi : i < c.lastIndex := lt_trans (parent_some_lt hp) hpre
        rw [ValidArray.raw_expand, expand, parent_trim,
          c.parent_expandRaw_eq_of_lt_lastIndex n 0 hpre] at hp
        rw [depth_before c n hpre, depth_before c n hi]
        exact ha j i hp
      · have hge_last : c.lastIndex ≤ j := Nat.le_of_not_lt hpre
        have hbend : c.parentColumn + c.blockLength = c.lastIndex := block_end c
        have hblpos : 0 < c.blockLength := c.blockLength_pos
        have hkt : ∃ k t, t < c.blockLength ∧ j = c.copyPosition k t ∧ 1 ≤ k ∧ k ≤ n := by
          refine ⟨(j - c.parentColumn) / c.blockLength, (j - c.parentColumn) % c.blockLength,
            Nat.mod_lt _ hblpos, ?_, ?_, ?_⟩
          · unfold ExpansionContext.copyPosition ExpansionContext.copyStart
            have hdiv := Nat.div_add_mod (j - c.parentColumn) c.blockLength
            rw [Nat.mul_comm ((j - c.parentColumn) / c.blockLength) c.blockLength]
            omega
          · exact (Nat.le_div_iff_mul_le hblpos).mpr (by omega)
          · unfold ExpansionContext.copyStart at hjlen
            have hdiv := Nat.div_add_mod (j - c.parentColumn) c.blockLength
            have hmul_lt : ((j - c.parentColumn) / c.blockLength) * c.blockLength <
                (n + 1) * c.blockLength := by
              rw [Nat.mul_comm ((j - c.parentColumn) / c.blockLength) c.blockLength]
              omega
            have hlt : (j - c.parentColumn) / c.blockLength < n + 1 :=
              Nat.lt_of_mul_lt_mul_right hmul_lt
            omega
        obtain ⟨k, t, ht, hj_eq, hk_pos, hkn⟩ := hkt
        have hkt_len : c.copyPosition k t < (a.expand k).raw.length := by
          rw [c.length_expand k]
          unfold ExpansionContext.copyPosition ExpansionContext.copyStart
          have : (k + 1) * c.blockLength = k * c.blockLength + c.blockLength := by
            rw [Nat.succ_mul]
          omega
        have hp_k : parent 0 (a.expand k).raw (c.copyPosition k t) = some i := by
          rw [parent_earlier c hkn hkt_len, ← hj_eq]
          exact hp
        rcases Nat.eq_zero_or_pos t with ht0 | htpos
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hj_eq' : j = c.copyPosition (k' + 1) 0 := by simpa [ht0] using hj_eq
          have hp_k' : parent 0 (a.expand (k' + 1)).raw (c.copyPosition (k' + 1) 0) = some i := by
            simpa [ht0] using hp_k
          rcases Nat.eq_zero_or_pos c.maximalRow with hmz | hmpos
          · rw [parent_high c (k' + 1) (by omega)] at hp_k'
            have hi : i < c.lastIndex :=
              lt_trans (parent_some_lt hp_k') c.parentColumn_lt_lastIndex
            rw [hj_eq', depth_copy c hkn hblpos, depth_before c n hi]
            simpa [delta, hmz] using ha c.parentColumn i hp_k'
          · obtain ⟨u, hu, hlast, hprev⟩ := parent_low c k' hmpos
            rw [hprev] at hp_k'
            have hi_eq : i = c.copyPosition k' u := Option.some.inj hp_k'.symm
            rw [hj_eq', hi_eq, depth_copy c hkn hblpos,
              depth_copy c (by omega : k' ≤ n) hu]
            have hstep := ha c.lastIndex (c.parentColumn + u) hlast
            have hrise : baseDepth c < endDepth c := rise c
            change depth a.raw c.lastIndex = depth a.raw (c.parentColumn + u) + 1 at hstep
            simp only [Nat.add_zero, delta, if_neg hmpos.ne', Nat.succ_mul]
            change baseDepth c + (k' * (endDepth c - baseDepth c) + (endDepth c - baseDepth c)) =
              depth a.raw (c.parentColumn + u) + k' * (endDepth c - baseDepth c) + 1
            change endDepth c = depth a.raw (c.parentColumn + u) + 1 at hstep
            omega
        · rw [parent_local c k 0 ht htpos] at hp_k
          cases hpy : parent 0 a.raw (c.parentColumn + t) with
          | none => simp [hpy] at hp_k
          | some y =>
              rw [hpy, Option.map_some] at hp_k
              have hi_rel : relocate c k y = i := Option.some.inj hp_k
              have hge_p : c.parentColumn ≤ y :=
                ancestor_le_parent hpy (interior c ht htpos)
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hge_p
              have hu : u < c.blockLength := by
                have := parent_some_lt hpy
                omega
              have hi_eq : i = c.copyPosition k u := by
                rw [← hi_rel, relocate_local]
              rw [hj_eq, hi_eq, depth_copy c hkn ht, depth_copy c hkn hu]
              have hstep := ha (c.parentColumn + t) (c.parentColumn + u) hpy
              omega

theorem depthConsistent_generated {a : ValidArray} (hg : Generated a) :
    DepthConsistent a := by
  induction hg with
  | seed height => exact depthConsistent_validSeed height
  | expand _ n ih => exact depthConsistent_expand ih n

private theorem parent_gt_maximalRow_eq_none {a : ValidArray} (c : ExpansionContext a)
    {s : Nat} (hs : c.maximalRow < s) : parent s a.raw c.lastIndex = none := by
  have hmax := c.maximal_row_eq
  unfold maximalParentRow at hmax
  rw [c.array_length] at hmax
  dsimp only at hmax
  set height := (a.raw[c.lastIndex]?.map List.length).getD 0
  by_cases hlt : s < height
  · have hspec := greatestBelow?_eq_some_iff.mp hmax
    cases hp : parent s a.raw c.lastIndex with
    | none => rfl
    | some p =>
        have hle := hspec.2.2 s hlt (by simp [hp])
        omega
  · cases s with
    | zero => omega
    | succ r =>
        apply parent_eq_none_iff.mpr
        right
        intro b _
        simp only [parentEligible_succ_eq_entryLess]
        have hentry : entry? a.raw c.lastIndex (r + 1) = none := by
          unfold entry?
          cases hcol : a.raw[c.lastIndex]? with
          | none => rfl
          | some col =>
              have hlen_col : col.length = height := by simp [height, hcol]
              simp only [Option.bind_some]
              exact List.getElem?_eq_none (by omega)
        simp only [entryLess, hentry]
        cases entry? a.raw b (r + 1) <;> simp

private theorem header_high_zero {a : ValidArray} (c : ExpansionContext a)
    {h k : Nat} (hk : c.maximalRow < k + 1) :
    Word.get (header h a.raw c.lastIndex) k = 0 := by
  rw [get_header]
  split
  · rw [tip_none (parent_gt_maximalRow_eq_none c hk)]
  · rfl

/-- Sharpened numeric forest step matching `BMSBounds.Forest.Word.step` with:
- parallel repeats requiring `l = i + 1`, `∀ k, Word.get v k = 0`, and `0 < m`;
- nested branches requiring `mark v r i` and `∀ k, r < k → Word.get v k = 0`;
- deletion of the last column unchanged. -/
def SharpStep (d : Nat) (g z : Text) : Prop :=
  (∃ x, g = z ++ [x]) ∨
  ∃ p i e w l v, g = p ++ (i, e) :: (w ++ [(l, v)]) ∧ d ≤ i ∧ i < l ∧ high (i + 1) w ∧
    ((l = i + 1 ∧ (∀ k, Word.get v k = 0) ∧ ∃ m, 0 < m ∧ z = p ++ copies ((i, e) :: w) m) ∨
     ∃ r m, mark v r i ∧ (∀ k, r < k → Word.get v k = 0) ∧
       z = p ++ (i, e) :: branches w i l (mix r e v) m)

theorem SharpStep.toStep {d : Nat} {g z : Text} (s : SharpStep d g z) :
    Word.step d g z := by
  rcases s with hdel | ⟨p, i, e, w, l, v, hg, hdi, hil, hw, hbr⟩
  · exact .inl hdel
  · refine .inr ⟨p, i, e, w, l, v, hg, hdi, hil, hw, ?_⟩
    rcases hbr with ⟨_, _, m, _, hz⟩ | ⟨r, m, hmark, _, hz⟩
    · exact .inl ⟨m, hz⟩
    · exact .inr ⟨r, m, hmark, hz⟩

theorem SharpStep.valid {d : Nat} {g z : Text} (s : SharpStep d g z) (h : ok d g) :
    ok d z :=
  s.toStep.valid h

/-- Sharpened simulation for one expansion context, adapted from
`BMSBounds.Forest.Picture.expanding`. -/
theorem expanding {h : Nat} {a : ValidArray} (c : ExpansionContext a)
    (hd : DepthConsistent a) (ht : HeightDescent.height_l a ≤ h + 1) (n : Nat) :
    SharpStep 0 (render h a.raw) (render h (a.expand n).raw) := by
  right
  refine ⟨front h c, baseDepth c, header h a.raw c.parentColumn, tail h c, endDepth c,
    header h a.raw c.lastIndex, split_input c h, Nat.zero_le _, rise c, tail_high c h, ?_⟩
  rcases Nat.eq_zero_or_pos c.maximalRow with z | pos
  · have hparent : parent 0 a.raw c.lastIndex = some c.parentColumn := by
      simpa [z] using c.parent_eq
    have hl : endDepth c = baseDepth c + 1 :=
      hd c.lastIndex c.parentColumn hparent
    exact .inl ⟨hl, fun k => header_high_zero c (by omega), n + 1, Nat.succ_pos n, flat c z h n⟩
  · have lt := lt_of_lt_of_le (has_row c) ht
    exact .inr ⟨c.maximalRow - 1, n, last_mark c lt pos,
      fun k hk => header_high_zero c (by omega), raised c lt pos n⟩

/-- Sharpened numeric forest simulation for any strict step from a generated array,
adapted from `BMSBounds.Forest.Picture.simulate`. -/
theorem simulate {h : Nat} {a b : ValidArray} (hg : Generated a)
    (ht : HeightDescent.height_l a ≤ h + 1) (e : Step b a) :
    SharpStep 0 (render h a.raw) (render h b.raw) := by
  obtain ⟨⟨n, rfl⟩, ne⟩ := e
  cases v : maximalParentRow a.raw with
  | some r =>
      obtain ⟨c⟩ := exists_expansionContext_of_maximalParentRow_eq_some v
      exact expanding c (depthConsistent_generated hg) ht n
  | none =>
      cases len : a.raw.length with
      | zero =>
          exfalso
          apply ne
          apply ValidArray.ext
          rw [ValidArray.raw_expand, expand, expandRaw, len]
          have hnil := List.length_eq_zero_iff.mp len
          rw [hnil]
          rfl
      | succ l =>
          have eq : expandRaw a.raw n = a.raw.take l := by simp [expandRaw, len, v]
          left
          refine ⟨point h a.raw l, ?_⟩
          rw [ValidArray.raw_expand, expand, eq, render_take _ _ _ (by omega),
            render, len, span_cat, zero_add, span_one]

/-! ### Exact forest rendering of `TR0.Five.series k m` -/

private theorem header_eq_encode {h : Nat} {A : BMSArray} {j : Nat} {L : List Nat}
    (hlen : L.length = h)
    (htip : ∀ r, r < h → tip A j (r + 1) = (L[r]?).getD 0) :
    header h A j = encode L := by
  apply digits_ext
  · rw [header_length, digits_code, hlen]
  · intro r hr
    rw [header_length] at hr
    rw [get_header, if_pos hr, htip r hr]
    simp [Word.get]

private theorem depth_series_zero (k m : Nat) :
    depth (Five.series k m) 0 = 0 := by
  simp [depth, entry?, Five.series]

private theorem depth_series_group (k m i d : Nat) (hi : i ≤ m) (hd : d < 3) :
    depth (Five.series k m) (3 * i + 1 + d) = d + 1 := by
  unfold depth entry?
  rw [Five.series_group_getElem? k m i d hi hd]
  have hdc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hdc with rfl | rfl | rfl <;> simp [Five.group]

private theorem point_series_root (k m : Nat) :
    point (k + 2) (Five.series k m) 0 = (0, encode (List.replicate (k + 2) 0)) := by
  have hp := (Five.parents k m).1
  apply Prod.ext
  · exact depth_series_zero k m
  · apply header_eq_encode (by simp)
    intro r hr
    rw [tip_none (hp (r + 1))]
    simp [hr]

private theorem point_series_x (k m i : Nat) (hi : i ≤ m) :
    point (k + 2) (Five.series k m) (3 * i + 1) = (1, encode (List.replicate (k + 2) 1)) := by
  have hpi := (Five.parents k m).2.2 i hi
  apply Prod.ext
  · change depth (Five.series k m) (3 * i + 1) = 1
    simpa using depth_series_group k m i 0 hi (by omega)
  · apply header_eq_encode (by simp)
    intro r hr
    rw [tip_eq (hpi.2.2.2.1 (r + 1) (by omega) (by omega)).1, depth_series_zero]
    simp [hr]

private theorem point_series_z (k m i : Nat) (hi : i ≤ m) :
    point (k + 2) (Five.series k m) (3 * i + 2) = (2, encode (List.replicate (k + 2) 1)) := by
  have hpi := (Five.parents k m).2.2 i hi
  have hidx : 3 * i + 1 + 1 = 3 * i + 2 := by omega
  apply Prod.ext
  · change depth (Five.series k m) (3 * i + 2) = 2
    simpa [hidx] using depth_series_group k m i 1 hi (by omega)
  · apply header_eq_encode (by simp)
    intro r hr
    rw [tip_eq (hpi.2.2.2.1 (r + 1) (by omega) (by omega)).2, depth_series_zero]
    simp [hr]

private theorem point_series_v (k m i : Nat) (hi : i ≤ m) :
    point (k + 2) (Five.series k m) (3 * i + 3) =
      (3, encode (1 :: List.replicate (k + 1) 0)) := by
  have hpi := (Five.parents k m).2.2 i hi
  have hidx : 3 * i + 1 + 2 = 3 * i + 3 := by omega
  apply Prod.ext
  · change depth (Five.series k m) (3 * i + 3) = 3
    simpa [hidx] using depth_series_group k m i 2 hi (by omega)
  · apply header_eq_encode (by simp)
    intro r hr
    cases r with
    | zero =>
        rw [tip_eq hpi.2.2.2.2.1, depth_series_zero]
        simp
    | succ s =>
        rw [tip_none (hpi.2.2.2.2.2 (s + 2) (by omega))]
        have hs : s < k + 1 := by omega
        simp [hs]

private theorem span_series_blocks (k m n : Nat) (hn : n ≤ m + 1) :
    span (k + 2) (Five.series k m) 1 (3 * n) =
      (List.replicate n
        [(1, encode (List.replicate (k + 2) 1)),
         (2, encode (List.replicate (k + 2) 1)),
         (3, encode (1 :: List.replicate (k + 1) 0))]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlen : 3 * (n + 1) = 3 * n + 3 := by omega
      rw [hlen, span_cat, ih (by omega)]
      conv_rhs => rw [List.replicate_succ', List.flatten_append]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      congr 1
      have hle : n ≤ m := by omega
      rw [span_succ, span_succ, span_one]
      have h1 : 1 + 3 * n = 3 * n + 1 := by omega
      have h2 : 3 * n + 1 + 1 = 3 * n + 2 := by omega
      have h3 : 3 * n + 2 + 1 = 3 * n + 3 := by omega
      rw [h1, h2, h3, point_series_x k m n hle, point_series_z k m n hle,
        point_series_v k m n hle]

/-- Exact forest rendering of `TR0.Five.series k m` at header height `k + 2`. -/
theorem render_series (k m : Nat) :
    render (k + 2) (Five.series k m) =
      [(0, encode (List.replicate (k + 2) 0))] ++
        (List.replicate (m + 1)
          [(1, encode (List.replicate (k + 2) 1)),
           (2, encode (List.replicate (k + 2) 1)),
           (3, encode (1 :: List.replicate (k + 1) 0))]).flatten := by
  rw [render, Five.series_length, show 3 * m + 4 = 1 + 3 * (m + 1) by omega,
    span_cat, span_one, point_series_root, span_series_blocks k m (m + 1) le_rfl]

theorem render_cut_child (k m : Nat) :
    render (k + 2) (Z2BMS.Matrix.child (Five.cut k) m).val.raw =
      [(0, encode (List.replicate (k + 2) 0))] ++
        (List.replicate (m + 1)
          [(1, encode (List.replicate (k + 2) 1)),
           (2, encode (List.replicate (k + 2) 1)),
           (3, encode (1 :: List.replicate (k + 1) 0))]).flatten := by
  rw [Five.child_raw, render_series]

end TR0.LowerBound
