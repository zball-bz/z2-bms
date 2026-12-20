import TR0.Geometry.Cut
import Z2BMS.Matrix.Transport

/-!
# Working frames for TR₀ upper bounds

- `Frame n`: a site `s` with anchor `w`, `size` separated blocks `(x i, z i, v i)`
  below `s.a`, and an edge `s.e (n + 1) w s.a` (actual TR₀ cuts take `n = k + 1`).
- `Frame.live`: row-`j` edges from a key into the frame anchor `w`.
- `Move`: full-prefix `Carry` transport preserving live edges at rows `j ≤ n`,
  with identity `Move.id` and composition `Move.comp`.
- `initial`: constructs a `Frame (k + 1)` of size `m` on `child (TR0.Five.cut k) m`
  with rank strictly below `rank (TR0.Five.cut k)`.
- `Frame.rebase`: transports the first `m` blocks across a `Visit` ending at a
  stopping point `d` above them.
- `high_refresh`: given `0 < F.size` and `b : Nat`, forks at row `n + 1` with `b`
  earlier copies to drop the last block, preserve `Move F G id`, place all old file
  columns below `G.w`, expose `b` fresh row-`n` keys chained into `G.w`, and return
  a stopping point `d' < G.s.a` above all retained blocks.
-/

set_option autoImplicit false

open Z2BMS.Matrix

namespace TR0.Upper

/-- A working frame at level `n` (with actual TR₀ cuts taking `n = k + 1`). -/
structure Frame (n : Nat) where
  s : Site
  w : Nat
  size : Nat
  x : Nat → Nat
  z : Nat → Nat
  v : Nat → Nat
  hi : s.e (n + 1) w s.a
  wx : ∀ {i}, i < size → s.e (n + 1) w (x i)
  wz : ∀ {i}, i < size → s.e (n + 1) w (z i)
  wv : ∀ {i}, i < size → s.e 1 w (v i)
  xz : ∀ {i}, i < size → s.e 0 (x i) (z i)
  zv : ∀ {i}, i < size → s.e 0 (z i) (v i)
  v_lt : ∀ {i}, i < size → v i < s.a
  sep : ∀ {i j}, i < j → j < size → v i < x j

/-- A key `q` is live at row `j` in `F` if it is a row-`j` ancestor of `F.w`. -/
def Frame.live {n : Nat} (F : Frame n) (j q : Nat) : Prop :=
  F.s.e j q F.w

/-- A frame transport preserving the full prefix file and live edges up to row `n`. -/
structure Move {n : Nat} (F G : Frame n) (f : Nat → Nat) : Prop where
  file : Carry F.s G.s F.s.a f
  live : ∀ {j q}, j ≤ n → F.live j q → G.live j (f q)

/-- Identity move on a frame. -/
theorem Move.id {n : Nat} (F : Frame n) : Move F F id where
  file :=
    { mono := strictMono_id
      room := fun _ hx => hx
      edge := fun _ e => e
      le := le_refl _ }
  live := fun _ h => h

/-- Composition of two frame moves. -/
theorem Move.comp {n : Nat} {F G H : Frame n} {f g : Nat → Nat}
    (hfg : Move F G f) (hgh : Move G H g) : Move F H (g ∘ f) where
  file := hfg.file.comp hgh.file
  live := fun hj hq => hgh.live hj (hfg.live hj hq)

/-- Initial working frame of size `m` on `Z2BMS.Matrix.child (TR0.Five.cut k) m`,
strictly below `rank (TR0.Five.cut k)`. -/
theorem initial (k m : Nat) :
    ∃ F : Frame (k + 1),
      F.size = m ∧
      F.s.A = Z2BMS.Matrix.child (TR0.Five.cut k) m ∧
      rank F.s.A < rank (TR0.Five.cut k) := by
  let A := Z2BMS.Matrix.child (TR0.Five.cut k) m
  have hraw : A.val.raw = TR0.Five.series k m := TR0.Five.child_raw k m
  have hlen : 3 * m + 2 < A.val.raw.length := by
    rw [hraw, TR0.Five.series_length]
    omega
  let s : Site := ⟨A, 3 * m + 2, hlen⟩
  have hparent : ∀ {r u v : Nat}, YesMetaZFC.BMS.parent r (TR0.Five.series k m) v = some u →
      s.e r u v := by
    intro r u v hp
    change YesMetaZFC.BMS.isAncestor A.val.raw r u v = true
    rw [hraw]
    exact YesMetaZFC.BMS.direct_parent_isAncestor hp
  refine ⟨{
    s := s
    w := 0
    size := m
    x := fun i => 3 * i + 1
    z := fun i => 3 * i + 2
    v := fun i => 3 * i + 3
    hi := hparent (TR0.Five.parent_pos_z k m m (k + 2) (Nat.le_refl m) (by omega) (by omega))
    wx := fun hi => hparent (TR0.Five.parent_pos_x k m _ (k + 2) (by omega) (by omega) (by omega))
    wz := fun hi => hparent (TR0.Five.parent_pos_z k m _ (k + 2) (by omega) (by omega) (by omega))
    wv := fun hi => hparent (TR0.Five.parent_one_v k m _ (by omega))
    xz := fun hi => hparent (TR0.Five.parent_zero_z k m _ (by omega))
    zv := fun hi => hparent (TR0.Five.parent_zero_v k m _ (by omega))
    v_lt := fun hi => by
      change 3 * _ + 3 < 3 * m + 2
      omega
    sep := fun hij _ => by omega
  }, rfl, rfl, (TR0.Five.lower_iff k (rank (TR0.Five.cut k))).mp (le_refl _) m⟩

/-- Rebase the first `m` blocks of `F` onto `t` across a `Visit` ending at a
stopping point `d` above them. -/
def Frame.rebase {n : Nat} (F : Frame n) {m d : Nat} {t : Site} {f : Nat → Nat}
    (hm : m ≤ F.size)
    (hd : F.s.e (n + 1) F.w d)
    (hv : ∀ {i}, i < m → F.v i < d)
    (_hd_lt : d < F.s.a)
    (hvis : Visit F.s t d f) : Frame n where
  s := t
  w := f F.w
  size := m
  x := fun i => f (F.x i)
  z := fun i => f (F.z i)
  v := fun i => f (F.v i)
  hi := hvis.enter hd
  wx := fun hi =>
    have hlt := lt_of_lt_of_le hi hm
    hvis.edge (lt_trans (lt_trans (F.xz hlt).lt (F.zv hlt).lt) (hv hi)) (F.wx hlt)
  wz := fun hi =>
    have hlt := lt_of_lt_of_le hi hm
    hvis.edge (lt_trans (F.zv hlt).lt (hv hi)) (F.wz hlt)
  wv := fun hi =>
    hvis.edge (hv hi) (F.wv (lt_of_lt_of_le hi hm))
  xz := fun hi =>
    have hlt := lt_of_lt_of_le hi hm
    hvis.edge (lt_trans (F.zv hlt).lt (hv hi)) (F.xz hlt)
  zv := fun hi =>
    hvis.edge (hv hi) (F.zv (lt_of_lt_of_le hi hm))
  v_lt := fun hi => hvis.room (F.v _) (hv hi)
  sep := fun hij hj => hvis.mono (F.sep hij (lt_of_lt_of_le hj hm))

/-- High refresh: drop the last block of `F` and expose `b` fresh row-`n` keys
chained into `G.w`, preserving `Move F G id`, keeping all old file columns below
`G.w`, and returning a stopping point `d' < G.s.a` above all retained blocks. -/
theorem high_refresh {n : Nat} (F : Frame n) (hpos : 0 < F.size) (b : Nat) :
    ∃ (G : Frame n) (k : Nat → Nat) (d' : Nat),
      Move F G id ∧
      G.size = F.size - 1 ∧
      rank G.s.A < rank F.s.A ∧
      (∀ q, q < F.s.a → q < G.w) ∧
      (∀ i, i < b → F.s.a ≤ k i) ∧
      (∀ {i j}, i < j → j < b → G.s.e n (k i) (k j)) ∧
      (∀ i, i < b → G.live n (k i)) ∧
      G.s.e (n + 1) G.w d' ∧
      d' < G.s.a ∧
      ∀ i, i < G.size → G.v i < d' := by
  let m := F.size - 1
  have hm : m < F.size := by omega
  obtain ⟨B, hf, _⟩ := fork_all F.s.inside F.hi b
  let f : Nat → Nat := SSO.shift F.w F.s.a b
  let k : Nat → Nat := fun i => SSO.shift F.w F.s.a i F.w
  have hmono : StrictMono f := SSO.shift_mono hf.lt
  have hzm_lt : F.z m < F.s.a := lt_trans (F.zv hm).lt (F.v_lt hm)
  have hxm_lt : F.x m < F.s.a := lt_trans (F.xz hm).lt hzm_lt
  have hwm_lt : F.w < F.z m := (F.wz hm).lt
  let t : Site := ⟨B, f (F.z m), hf.fit hzm_lt⟩
  have hvis : Visit F.s t (F.z m) f :=
    { mono := hmono
      room := fun _ hx => hmono hx
      edge := fun hy e => hf.map (lt_trans hy hzm_lt) e
      le := le_of_lt hf.down
      down := hf.down
      enter := fun e => hf.map hzm_lt e }
  let G : Frame n :=
    F.rebase (m := m) (d := F.z m) (le_of_lt hm) (F.wz hm)
      (fun hi => lt_trans (F.sep hi hm) (F.xz hm).lt) hzm_lt hvis
  have ha_le : F.s.a ≤ G.w := by
    simp [G, Frame.rebase, f, SSO.shift_head]
  have hmove : Move F G id :=
    { file :=
        { mono := strictMono_id
          room := fun _ hx => lt_of_lt_of_le hx (le_trans ha_le (le_of_lt (hmono hwm_lt)))
          edge := fun hy e => hf.old hy e
          le := le_of_lt hf.down }
      live := fun hj hq =>
        hf.feed (Nat.le_refl b) (Nat.lt_succ_of_le hj)
          (hq.trans (F.hi.lower (Nat.lt_succ_of_le hj))) }
  refine ⟨G, k, f (F.x m), hmove, rfl, hf.down,
    fun _ hq => lt_of_lt_of_le hq ha_le,
    fun _ _ => by simp [k, SSO.shift_head],
    fun hij hj => hf.chain hij (le_of_lt hj) (Nat.lt_succ_self n),
    fun _ hi => hf.chain hi (Nat.le_refl b) (Nat.lt_succ_self n),
    hf.map hxm_lt (F.wx hm),
    hmono (F.xz hm).lt,
    fun _ hi => hmono (F.sep hi hm)⟩

end TR0.Upper
