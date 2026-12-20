import TR0.Upper.Rules
import TR0.Upper.Truth

/-!
# Generic truth equivalence for `Gap` formulas in `TR0.Upper.Pool`

- `Domain E L w u xs Y`: `Y ∈ Universe.Real E L` is realized by a register `y` and
  a width-`w` key list `us` satisfying `Eligible` at row `k + 1` into `u` over `xs`.
- `eligible_fit`: from row-`(k + 1)` liveness of `u` and `Eligible` of `(y, us)` at
  width `w`, any prefix `us.take w'` with `w' ≤ w` satisfies `Fit` at depth `d ≤ k + 1`.
- `gap_generic`: generically over `Pool.basis T k`, for every `cl : Universe.Closed L`,
  `0 < w`, `g.width ≤ w`, and `g.depth ≤ k + 1`, above a row-`(k + 1)` live anchor `u`,
  `Gap` holds in `L` iff no `Y` in `Domain E L w u xs` satisfies `g` in
  `Universe.model E L cl`.
-/

set_option autoImplicit false

open Z2BMS.Logic

namespace TR0.Upper.Pool

/-- Elements of `Universe.Real E L` realized by some register `y` and key list `us`
that are eligible at `(k + 1, w, u, xs)` in the limit `L`. -/
def Domain {T : Type} {k : Nat} (E : Eval T) (L : SSO.Limit (Pool T k))
    (w u : Nat) (xs : List Nat) (Y : Universe.Real E L) : Prop :=
  ∃ (y : Nat) (us : List Nat),
    Universe.real E L y = Y ∧
    L (fun p => Eligible p.F.s (k + 1) w (p.reg u).key (p.names xs) (p.reg y).name (p.keys us))

/-- From a row-`(k + 1)` live anchor `u` and an eligible witness `(y, us)` of width `w`,
the prefix `us.take w'` satisfies `Fit` over `y :: xs` at any depth `d ≤ k + 1`
and width `w' ≤ w`. -/
theorem eligible_fit {T : Type} {k d w w' u y : Nat} {xs us : List Nat} {p : Pool T k}
    (hd : d ≤ k + 1) (hw : w' ≤ w)
    (hlive : p.F.live (k + 1) (p.reg u).key)
    (helig : Eligible p.F.s (k + 1) w (p.reg u).key (p.names xs) (p.reg y).name (p.keys us)) :
    Fit p d w' (y :: xs) (us.take w') := by
  obtain ⟨⟨hlen, hpair, hbef⟩, hprot⟩ := helig
  have hulen : us.length = w := by simpa only [keys, List.length_map] using hlen
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [keys, List.length_map, List.length_take, hulen]
    exact Nat.min_eq_left hw
  · simpa only [keys, List.map_take] using hpair.sublist (List.take_sublist w' (p.keys us))
  · intro q hq X hX
    have hq' : q ∈ p.keys us :=
      (List.take_sublist w' (p.keys us)).subset (by simpa only [keys, List.map_take] using hq)
    exact hbef q hq' X (by simpa only [names, List.map_cons] using hX)
  · intro v hv
    have hv' : v ∈ p.keys us :=
      (List.take_sublist w' (p.keys us)).subset (by simpa only [keys, List.map_take] using hv)
    have hedge : p.F.s.e (k + 1) v p.F.w := (hprot v hv').trans hlive
    rcases Nat.lt_or_eq_of_le hd with hlt | rfl
    · exact hedge.lower hlt
    · exact hedge

/-- Settle row `0` of a row-`(k + 1)` live anchor `u` against `Hit`, packing an
eligible witness `(Y, us)` of width `1 + w` when `Hit` occurs. -/
private theorem gap_decision {T : Type} {k : Nat} (E : Eval T) (hE : Persistent E)
    (w u : Nat) (g : Gate) (ns xs : List Nat)
    (hw : 0 < w) :
    (basis T k).Generic (fun L =>
      L (fun p => p.F.live (k + 1) (p.reg u).key) →
      ∃ a : Nat,
        L (fun p =>
          Gap E p.F.s (k + 1) w (p.reg u).key g (p.nums ns) (p.names xs) ∨
          (Eligible p.F.s (k + 1) w (p.reg u).key (p.names xs) (p.reg a).name
              (p.keys (slice (a + 1) w)) ∧
            Evidence E g ns (a :: xs) ((slice (a + 1) w).take g.width) p))) := by
  let bound := listBound (u :: (xs ++ ns))
  have hdem := demand
    (fun p : Pool T k => p.F.live (k + 1) (p.reg u).key)
    (fun a p =>
      Gap E p.F.s (k + 1) w (p.reg u).key g (p.nums ns) (p.names xs) ∨
      (Eligible p.F.s (k + 1) w (p.reg u).key (p.names xs) (p.reg a).name
          (p.keys (slice (a + 1) w)) ∧
        Evidence E g ns (a :: xs) ((slice (a + 1) w).take g.width) p))
    bound (1 + w) 1
    (by
      intro p a hcost hpre hbound
      have hu_a : u < a := lt_of_lt_of_le (lt_listBound (by simp)) hbound
      have hxs_a : ∀ i ∈ xs, i < a := fun i hi =>
        lt_of_lt_of_le (lt_listBound (by simp [hi])) hbound
      have hns_a : ∀ i ∈ ns, i < a := fun i hi =>
        lt_of_lt_of_le (lt_listBound (by simp [hi])) hbound
      have hu_live0 : p.F.live 0 (p.reg u).key := hpre.lower (Nat.zero_lt_succ k)
      let bad : Test := fun t f =>
        Hit E t (k + 1) w (f (p.reg u).key) g (p.nums ns)
          ((p.names xs).map (Z2BMS.Model.Name.rename f))
      obtain ⟨G, f, hmove, hGsz, _, hres⟩ :=
        settle p.F (by omega) 0 (p.reg u).key (Nat.zero_le _) hu_live0 bad
      have h0_lt : 0 < G.s.a := lt_of_le_of_lt (Nat.zero_le G.w) G.hi.lt
      rcases hres with hseal | hbad
      · refine ⟨G, f, defaultBlock (1 + w), hmove, by omega,
          defaultBlock_before h0_lt, ?_⟩
        intro r g' hGr hagree _
        left
        have hnums : r.nums ns = p.nums ns := nums_agree hagree hns_a
        have hnames : r.names xs = (p.names xs).map (Z2BMS.Model.Name.rename (g' ∘ f)) :=
          names_agree hagree hxs_a
        have hu_reg : (r.reg u).key = g' (f (p.reg u).key) := by
          rw [hagree u hu_a, Z2BMS.Model.Cell.rename_key]
          rfl
        rw [hnums, hnames, hu_reg]
        simpa only [Gap, bad, List.map_map, Function.comp_def, Z2BMS.Model.Name.rename_comp] using
          hseal.carry hGr.file
      · obtain ⟨Y, us, ⟨hlay, hprot⟩, hholds⟩ := hbad
        have hus_len : us.length = w := hlay.1
        have hfu_live : G.live (k + 1) (f (p.reg u).key) := hmove.live (le_refl _) hpre
        have hfu_lt : f (p.reg u).key < G.s.a :=
          (hfu_live.trans (G.hi.lower (Nat.lt_succ_self (k + 1)))).lt
        have hus_lt : ∀ v ∈ us, v < G.s.a := fun v hv =>
          lt_trans (hprot v hv).lt hfu_lt
        have hY_bef : Y.Before G.s.a := by
          have hne : us ≠ [] := List.ne_nil_of_length_pos (by omega)
          obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil us hne
          have hYv : Y.Before v := hlay.2.2 v hv Y (by simp)
          exact fun r hr => lt_trans (hYv r hr) (hus_lt v hv)
        refine ⟨G, f, packNamesKeys 1 w [Y] us, hmove, by omega,
          packNamesKeys_before h0_lt (fun Z hZ => by
            rcases List.mem_singleton.mp hZ with rfl; exact hY_bef) hus_lt, ?_⟩
        intro r g' hGr hagree hblk
        right
        have hnums : r.nums ns = p.nums ns := nums_agree hagree hns_a
        have hnames_xs : r.names xs =
            ((p.names xs).map (Z2BMS.Model.Name.rename f)).map (Z2BMS.Model.Name.rename g') := by
          rw [names_agree hagree hxs_a]
          simp only [List.map_map, Function.comp_def, Z2BMS.Model.Name.rename_comp]
        have hname_a : (r.reg a).name = Y.rename g' := by
          have hs := names_slice_packNamesKeys (m := 1) (w := w) (ys := [Y]) (us := us) rfl hblk
          simpa [names, slice] using hs
        have hkeys_us : r.keys (slice (a + 1) w) = us.map g' :=
          keys_slice_packNamesKeys (m := 1) (w := w) (ys := [Y]) (us := us) hus_len hblk
        have hu_reg : (r.reg u).key = g' (f (p.reg u).key) := by
          rw [hagree u hu_a, Z2BMS.Model.Cell.rename_key]
          rfl
        refine ⟨?_, ?_⟩
        · rw [hu_reg, hnames_xs, hname_a, hkeys_us]
          exact Eligible.carry ⟨hlay, hprot⟩ hGr.file hfu_lt
        · have hkeys_take :
              r.keys ((slice (a + 1) w).take g.width) = (us.take g.width).map g' := by
            rw [show r.keys ((slice (a + 1) w).take g.width) =
                (r.keys (slice (a + 1) w)).take g.width from List.map_take,
              hkeys_us, List.map_take]
          change Holds E g r.F.s (r.nums ns) ((r.reg a).name :: r.names xs)
            (r.keys ((slice (a + 1) w).take g.width))
          rw [hnums, hname_a, hnames_xs, hkeys_take]
          simpa only [List.map_cons] using Holds.carry hE hGr.file hholds)
  exact hdem.imp fun L hL hlive =>
    let ⟨a, _, ha⟩ := hL hlive
    ⟨a, ha⟩

/-- Generic truth equivalence for `Gap` formulas at row `k + 1` above a live anchor `u`:
for every `cl : Universe.Closed L`, `0 < w`, `g.width ≤ w`, and `g.depth ≤ k + 1`,
`Gap` holds in `L` iff no candidate `Y` in `Domain E L w u xs` satisfies `g` in
`Universe.model E L cl`. -/
theorem gap_generic {T : Type} {k : Nat} (E : Eval T) (hE : Persistent E) :
    (basis T k).Generic (fun L =>
      ∀ (cl : Universe.Closed L) (w u : Nat) (g : Gate) (ns xs : List Nat),
        0 < w → g.width ≤ w → g.depth ≤ k + 1 →
        L (fun p => p.F.live (k + 1) (p.reg u).key) →
        (L (fun p => Gap E p.F.s (k + 1) w (p.reg u).key g (p.nums ns) (p.names xs)) ↔
          ¬ ∃ Y, Domain E L w u xs Y ∧
            g.read (algebra (Universe.model E L cl))
              (ns.map (Universe.num L)) (Y :: xs.map (Universe.real E L)))) := by
  have hdec : (basis T k).Generic (fun L =>
      ∀ (w u : Nat) (g : Gate) (ns xs : List Nat),
        0 < w → g.width ≤ w → g.depth ≤ k + 1 →
        L (fun p => p.F.live (k + 1) (p.reg u).key) →
        ∃ a : Nat,
          L (fun p =>
            Gap E p.F.s (k + 1) w (p.reg u).key g (p.nums ns) (p.names xs) ∨
            (Eligible p.F.s (k + 1) w (p.reg u).key (p.names xs) (p.reg a).name
                (p.keys (slice (a + 1) w)) ∧
              Evidence E g ns (a :: xs) ((slice (a + 1) w).take g.width) p))) :=
    SSO.Forcing.Generic.forall' fun w =>
    SSO.Forcing.Generic.forall' fun u =>
    SSO.Forcing.Generic.forall' fun g =>
    SSO.Forcing.Generic.forall' fun ns =>
    SSO.Forcing.Generic.forall' fun xs =>
      if h : 0 < w then
        (gap_decision E hE w u g ns xs h).imp fun _ hL _ _ _ => hL
      else
        SSO.Forcing.Generic.every fun _ hw _ _ => absurd hw h
  refine (hdec.both (truth_generic E hE)).imp
    fun L ⟨hd, htruth⟩ cl w u g ns xs hw hgw hgd hlive => ?_
  constructor
  · intro hgap ⟨Y, ⟨y, us, hY, helig⟩, hread⟩
    have hfit : L (fun p => Fit p g.depth g.width (y :: xs) (us.take g.width)) :=
      L.imp (L.both hlive helig) fun _ ⟨hl, he⟩ => eligible_fit hgd hgw hl he
    have hread' : g.read (algebra (Universe.model E L cl))
        (ns.map (Universe.num L)) (Universe.real E L y :: xs.map (Universe.real E L)) :=
      hY.symm ▸ hread
    have hev : L (Evidence E g ns (y :: xs) (us.take g.width)) :=
      (htruth cl g hgd ns (y :: xs) (us.take g.width) hfit).mpr hread'
    obtain ⟨p, hp_live, hp_gap, hp_elig, hp_ev⟩ :=
      L.some (L.both hlive (L.both hgap (L.both helig hev)))
    have hp_live0 : p.F.s.e 0 (p.reg u).key p.F.s.a :=
      (hp_live.trans (p.F.hi.lower (Nat.lt_succ_self (k + 1)))).lower (Nat.zero_lt_succ k)
    have hp_holds : Holds E g p.F.s (p.nums ns) ((p.reg y).name :: p.names xs)
        ((p.keys us).take g.width) := by
      simpa only [Evidence, names, List.map_cons, keys, List.map_take] using hp_ev
    exact Gap.excludes hE hw hp_live0 hp_gap ⟨(p.reg y).name, p.keys us, hp_elig, hp_holds⟩
  · intro hno
    obtain ⟨a, ha⟩ := hd w u g ns xs hw hgw hgd hlive
    rcases SSO.Limit.or.mp ha with hgap | hwit
    · exact hgap
    · exfalso
      obtain ⟨helig, hev⟩ := SSO.Limit.and.mp hwit
      have hfit : L (fun p => Fit p g.depth g.width (a :: xs) ((slice (a + 1) w).take g.width)) :=
        L.imp (L.both hlive helig) fun _ ⟨hl, he⟩ => eligible_fit hgd hgw hl he
      have hread : g.read (algebra (Universe.model E L cl))
          (ns.map (Universe.num L)) (Universe.real E L a :: xs.map (Universe.real E L)) :=
        (htruth cl g hgd ns (a :: xs) ((slice (a + 1) w).take g.width) hfit).mp hev
      exact hno ⟨Universe.real E L a, ⟨a, slice (a + 1) w, rfl, helig⟩, hread⟩

end TR0.Upper.Pool
