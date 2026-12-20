import TR0.Upper.Frame

/-!
# Window preparation and refill transport for TR₀ upper bounds

- `Window n`: a two-block tail window `(u, d, x, z)` at site `s` with
  `s.e 1 u s.a`, `s.e (n + 1) u d`, `s.e (n + 1) u z`, `d < x`, `s.e 0 x z`,
  and `s.e 0 z s.a`.
- `prepare_window`: from a `Frame n` with `2 ≤ F.size`, jumps on `F.hi` with
  pivot `F.w` to the last `v` to obtain a `Window n` whose anchor `W.u` sits
  above all old file columns, and from any subsequent `Visit W.s t W.d f`
  rebases the first `F.size - 2` blocks with `Move F G f`.
- `Refill` and `refill`: after `Visit W.s s W.z p`, runs `fork_all` at row
  `n + 1` on `p W.u` with `b + 1` copies, yielding the active copy `g` at
  `p W.d`, the penultimate copy `f` holding the full `s`-prefix below
  `g (p W.u)` with live links from `p W.u` and `p W.x`, and `b` strictly
  decreasing fresh row-`n` keys chained into `f (p W.u)`.
-/

set_option autoImplicit false

open Z2BMS.Matrix

namespace TR0.Upper

/-- A working window exposing anchor `u`, stopping point `d`, and tail `(x, z)`. -/
structure Window (n : Nat) where
  s : Site
  u : Nat
  d : Nat
  x : Nat
  z : Nat
  ua : s.e 1 u s.a
  ud : s.e (n + 1) u d
  uz : s.e (n + 1) u z
  dx : d < x
  xz : s.e 0 x z
  za : s.e 0 z s.a

/-- Prepare a `Window n` from the last two blocks of a `Frame n`. -/
theorem prepare_window {n : Nat} (F : Frame n) (h : 2 ≤ F.size) :
    ∃ W : Window n,
      (∀ q < F.s.a, q < W.u) ∧
      ∀ (t : Site) (f : Nat → Nat), Visit W.s t W.d f →
        ∃ G : Frame n, G.s = t ∧ G.w = f W.u ∧ G.size = F.size - 2 ∧ Move F G f := by
  let m := F.size - 2
  have hm : m < F.size := by omega
  have hm1 : m + 1 < F.size := by omega
  have hpd : F.w ≤ F.v (m + 1) := le_of_lt (F.wv hm1).lt
  have hvm1_lt : F.v (m + 1) < F.s.a := F.v_lt hm1
  obtain ⟨s₁, h₀, hj⟩ := jump F.hi hpd hvm1_lt
  have hzm_lt_xm1 : F.z m < F.x (m + 1) :=
    lt_trans (F.zv hm).lt (F.sep (Nat.lt_succ_self m) hm1)
  have hxm1_lt_zm1 : F.x (m + 1) < F.z (m + 1) := (F.xz hm1).lt
  have hzm1_lt_vm1 : F.z (m + 1) < F.v (m + 1) := (F.zv hm1).lt
  have hxm1_lt_vm1 : F.x (m + 1) < F.v (m + 1) := lt_trans hxm1_lt_zm1 hzm1_lt_vm1
  have hzm_lt_vm1 : F.z m < F.v (m + 1) := lt_trans hzm_lt_xm1 hxm1_lt_vm1
  let W : Window n :=
    { s := s₁
      u := h₀ F.w
      d := h₀ (F.z m)
      x := h₀ (F.x (m + 1))
      z := h₀ (F.z (m + 1))
      ua := hj.enter (F.wv hm1)
      ud := hj.edge hzm_lt_vm1 (F.wz hm)
      uz := hj.edge hzm1_lt_vm1 (F.wz hm1)
      dx := hj.mono hzm_lt_xm1
      xz := hj.edge hzm1_lt_vm1 (F.xz hm1)
      za := hj.enter (F.zv hm1) }
  refine ⟨W, fun _ hq => lt_of_lt_of_le hq hj.beyond, ?_⟩
  intro t f hvis
  have hcomp : Visit F.s t (F.z m) (f ∘ h₀) :=
    { mono := hvis.mono.comp hj.mono
      room := fun x hx => hvis.room (h₀ x) (hj.mono hx)
      edge := fun hy e => hvis.edge (hj.mono hy) (hj.edge (lt_trans hy hzm_lt_vm1) e)
      le := le_of_lt (lt_of_lt_of_le hvis.down hj.le)
      down := lt_of_lt_of_le hvis.down hj.le
      enter := fun e => hvis.enter (hj.edge hzm_lt_vm1 e) }
  have hzm_lt_a : F.z m < F.s.a := lt_trans (F.zv hm).lt (F.v_lt hm)
  let G : Frame n :=
    F.rebase (m := m) (d := F.z m) (le_of_lt hm) (F.wz hm)
      (fun hi => lt_trans (F.sep hi hm) (F.xz hm).lt) hzm_lt_a hcomp
  have hmove : Move F G f :=
    { file :=
        { mono := hvis.mono
          room := fun x hx => hvis.room x (lt_trans (lt_of_lt_of_le hx hj.beyond) W.ud.lt)
          edge := fun hy e =>
            hvis.edge (lt_trans (lt_of_lt_of_le hy hj.beyond) W.ud.lt) (hj.keep.edge hy e)
          le := hvis.le.trans hj.le }
      live := fun hj_le hq =>
        hvis.edge W.ud.lt
          (hj.feed (Nat.lt_succ_of_le hj_le)
            (hq.trans (F.hi.lower (Nat.lt_succ_of_le hj_le)))) }
  exact ⟨G, rfl, rfl, rfl, hmove⟩

/-- Effects of refilling after `Visit W.s s W.z p` via a top fork at `p W.u`. -/
structure Refill {n : Nat} (W : Window n) (s t : Site) (p : Nat → Nat) (b : Nat)
    (f g : Nat → Nat) (keys : List Nat) : Prop where
  keep : Carry s t s.a id
  second : Carry s t s.a f
  last : Visit s t (p W.d) g
  combined : Visit W.s t W.d (g ∘ p)
  fixF : ∀ q, q < p W.u → f q = q
  fixG : ∀ q, q < p W.u → g q = q
  liveU : t.e n (p W.u) (f (p W.u))
  liveX : t.e 0 (p W.x) (f (p W.u))
  high : t.e n (f (p W.u)) (g (p W.u))
  length : keys.length = b
  ordered : keys.Pairwise (· > ·)
  fresh : ∀ q ∈ keys, s.a ≤ q
  «protected» : ∀ q ∈ keys, t.e n q (f (p W.u))

/-- Execute a top fork at `p W.u` with `b + 1` copies after `Visit W.s s W.z p`. -/
theorem refill {n : Nat} (W : Window n) {s : Site} {p : Nat → Nat}
    (hvis : Visit W.s s W.z p) (b : Nat) :
    ∃ (t : Site) (f g : Nat → Nat) (keys : List Nat),
      Refill W s t p b f g keys := by
  have htop : s.e (n + 1) (p W.u) s.a := hvis.enter W.uz
  have hx_top : s.e 0 (p W.x) s.a := hvis.enter W.xz
  obtain ⟨B, hf, hall⟩ := fork_all s.inside htop (b + 1)
  let f : Nat → Nat := SSO.shift (p W.u) s.a b
  let g : Nat → Nat := SSO.shift (p W.u) s.a (b + 1)
  let head : Nat → Nat := fun i => SSO.shift (p W.u) s.a i (p W.u)
  let keys : List Nat := (List.range b).reverse.map head
  have hf_mono : StrictMono f := SSO.shift_mono hf.lt
  have hg_mono : StrictMono g := SSO.shift_mono hf.lt
  have hWdz : W.d < W.z := lt_trans W.dx W.xz.lt
  have hpu_lt_pd : p W.u < p W.d := hvis.mono W.ud.lt
  have hpd_lt_a : p W.d < s.a := hvis.room W.d hWdz
  let t : Site := ⟨B, g (p W.d), hf.fit hpd_lt_a⟩
  have hhead_ge : ∀ i, s.a ≤ head i := by
    intro i
    simp [head, SSO.shift_head]
  have hf_lt_g : ∀ {q}, q < s.a → f q < g (p W.u) := by
    intro q hq
    have hlt := hf.lt
    change SSO.shift (p W.u) s.a b q < SSO.shift (p W.u) s.a (b + 1) (p W.u)
    unfold SSO.shift
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_refl _)), Nat.succ_mul]
    split <;> omega
  have hg_u_lt_ta : g (p W.u) < t.a := hg_mono hpu_lt_pd
  have hkeep : Carry s t s.a id :=
    { mono := strictMono_id
      room := fun _ hx => lt_trans (lt_of_lt_of_le hx (hhead_ge (b + 1))) hg_u_lt_ta
      edge := fun hy e => hf.old hy e
      le := le_of_lt hf.down }
  have hsecond : Carry s t s.a f :=
    { mono := hf_mono
      room := fun _ hx => lt_trans (hf_lt_g hx) hg_u_lt_ta
      edge := fun hy e => hall (Nat.le_succ b) hy e
      le := le_of_lt hf.down }
  have hlast : Visit s t (p W.d) g :=
    { mono := hg_mono
      room := fun _ hx => hg_mono hx
      edge := fun hy e => hf.map (lt_trans hy hpd_lt_a) e
      le := le_of_lt hf.down
      down := hf.down
      enter := fun e => hf.map hpd_lt_a e }
  have hcombined : Visit W.s t W.d (g ∘ p) :=
    { mono := hg_mono.comp hvis.mono
      room := fun _ hx => hg_mono (hvis.mono hx)
      edge := fun hy e =>
        hf.map (lt_trans (hvis.mono hy) hpd_lt_a) (hvis.edge (lt_trans hy hWdz) e)
      le := le_of_lt (lt_trans hf.down hvis.down)
      down := lt_trans hf.down hvis.down
      enter := fun e => hf.map hpd_lt_a (hvis.edge hWdz e) }
  have hhead_mono : ∀ {i j}, i < j → head i < head j := by
    intro i j hij
    have hpos : 0 < s.a - p W.u := Nat.sub_pos_of_lt hf.lt
    have hmul : i * (s.a - p W.u) < j * (s.a - p W.u) := Nat.mul_lt_mul_of_pos_right hij hpos
    simp [head, SSO.shift_head]
    omega
  have hordered : keys.Pairwise (· > ·) := by
    have hrev : (List.range b).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr List.pairwise_lt_range
    exact hrev.map head (fun _ _ h => hhead_mono h)
  have hfresh : ∀ q ∈ keys, s.a ≤ q := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact hhead_ge i
  have hprot : ∀ q ∈ keys, t.e n q (f (p W.u)) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hib : i < b := List.mem_range.mp (List.mem_reverse.mp hi)
    exact hf.chain hib (Nat.le_succ b) (Nat.lt_succ_self n)
  refine ⟨t, f, g, keys, ?_⟩
  exact
    { keep := hkeep
      second := hsecond
      last := hlast
      combined := hcombined
      fixF := fun _ hq => SSO.shift_below hq
      fixG := fun _ hq => SSO.shift_below hq
      liveU := hf.feed (Nat.le_succ b) (Nat.lt_succ_self n) (htop.lower (Nat.lt_succ_self n))
      liveX := hf.feed (Nat.le_succ b) (Nat.zero_lt_succ n) hx_top
      high := hf.chain (Nat.lt_succ_self b) (Nat.le_refl (b + 1)) (Nat.lt_succ_self n)
      length := by simp [keys]
      ordered := hordered
      fresh := hfresh
      «protected» := hprot }

end TR0.Upper
