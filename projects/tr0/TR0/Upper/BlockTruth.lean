import TR0.Upper.Addresses
import TR0.Upper.Pack

/-!
# Generic truth equivalence for `negBlock` gates

- `negBlock_generic`: for any persistent `E : Eval Tag`, gate `g`, block length `m`,
  parent key register `q`, and context lists `ns, xs, qs` with `g.depth + 1 ≤ k + 1`,
  generically whenever `Fit p (g.depth + 1) 1 xs (q :: qs)` holds,
  `Evidence E (.negBlock m g) ns xs (q :: qs)` holds iff no `m`-element name witness
  `ys` and child key list `us` satisfy `Fit p g.depth g.width (ys ++ xs) us` and
  `Evidence E g ns (ys ++ xs) us` in the limit.

Handles `m = 0`, `g.width = 0`, and places no ordering restriction between child keys
and the parent key `q`.
-/

set_option autoImplicit false

namespace TR0.Upper.Pool

/-- Forward direction of `negBlock_generic`: holds for every `SSO.Limit (Pool Tag k)`. -/
private theorem negBlock_forward {Tag : Type} {k : Nat}
    (E : Eval Tag) (hE : Persistent E)
    (g : Z2BMS.Logic.Gate) (m q : Nat) (ns xs qs : List Nat)
    (hd : g.depth + 1 ≤ k + 1)
    (L : SSO.Limit (Pool Tag k))
    (hfit : L (fun p => Fit p (g.depth + 1) 1 xs (q :: qs)))
    (hneg : L (Evidence E (.negBlock m g) ns xs (q :: qs))) :
    ¬∃ (ys us : List Nat), ys.length = m ∧
      L (fun p => Fit p g.depth g.width (ys ++ xs) us) ∧
      L (Evidence E g ns (ys ++ xs) us) := by
  rintro ⟨ys, us, hylen, hcf, hcev⟩
  obtain ⟨p, hpfit, hpneg, hpcf, hpcev⟩ := L.some (L.both hfit (L.both hneg (L.both hcf hcev)))
  have hq_live_w : p.F.s.e (g.depth + 1) (p.reg q).key p.F.w :=
    hpfit.2 (p.reg q).key (by simp [keys])
  have hq_live : p.F.s.e (g.depth + 1) (p.reg q).key p.F.s.a :=
    hq_live_w.trans (p.F.hi.lower (by omega))
  have hxs_before : ∀ X ∈ names p xs, X.Before (p.reg q).key := fun X hX =>
    hpfit.1.2.2 (p.reg q).key (by simp [keys]) X hX
  have hseal := (holds_negBlock_cons E m g p.F.s (nums p ns) (names p xs)
    (p.reg q).key (keys p qs)).mp (by simpa [Evidence, keys] using hpneg)
  have hclay : Layout (names p ys ++ names p xs) (keys p us) g.width := by
    simpa [names, List.map_append] using hpcf.1
  have hckeys : ∀ u ∈ keys p us, p.F.s.e g.depth u p.F.s.a := fun u hu =>
    (hpcf.2 u hu).trans (p.F.hi.lower (by omega))
  have hcev' : Holds E g p.F.s (nums p ns) (names p ys ++ names p xs) (keys p us) := by
    simpa [Evidence, names, List.map_append] using hpcev
  exact hseal.excludes hq_live fun {_ _ f} _ _ hj => by
    have hrid : ∀ l : List (Z2BMS.Model.Name Tag), l.map (Z2BMS.Model.Name.rename id) = l :=
      fun l => by
        rw [show (Z2BMS.Model.Name.rename (Tag := Tag) id) = id from
          funext Z2BMS.Model.Name.rename_id, List.map_id]
    have hxs_fix : (names p xs).map (Z2BMS.Model.Name.rename f) = names p xs := by
      calc (names p xs).map (Z2BMS.Model.Name.rename f)
          = (names p xs).map (Z2BMS.Model.Name.rename id) :=
            List.map_congr_left fun X hX =>
              Z2BMS.Model.Name.rename_congr_of_before hj.fix (hxs_before X hX)
        _ = names p xs := hrid (names p xs)
    refine ⟨names p ys, keys p us, by simp [names, hylen], ?_, ?_, ?_, ?_⟩
    · intro Y hY
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hY
      exact fun r hr => hj.keep.room r ((p.ok i).2 r hr)
    · rw [hxs_fix]
      exact hclay
    · intro u hu
      exact hj.feed (Nat.lt_succ_self g.depth) (hckeys u hu)
    · rw [hxs_fix]
      simpa only [hrid, List.map_id] using Holds.carry hE hj.keep hcev'

/-- Generic truth equivalence for `negBlock` gates under persistent `E`. -/
theorem negBlock_generic {Tag : Type} {k : Nat}
    (E : Eval Tag) (hE : Persistent E)
    (g : Z2BMS.Logic.Gate) (m q : Nat) (ns xs qs : List Nat)
    (hd : g.depth + 1 ≤ k + 1) :
    (basis Tag k).Generic (fun L =>
      L (fun p => Fit p (g.depth + 1) 1 xs (q :: qs)) →
      (L (Evidence E (.negBlock m g) ns xs (q :: qs)) ↔
        ¬∃ (ys us : List Nat), ys.length = m ∧
          L (fun p => Fit p g.depth g.width (ys ++ xs) us) ∧
          L (Evidence E g ns (ys ++ xs) us))) := by
  let bound := listBound (q :: (xs ++ ns))
  have hdem := demand
    (fun p : Pool Tag k => Fit p (g.depth + 1) 1 xs (q :: qs))
    (fun a p =>
      Evidence E (.negBlock m g) ns xs (q :: qs) p ∨
      (Fit p g.depth g.width (slice a m ++ xs) (slice (a + m) g.width) ∧
       Evidence E g ns (slice a m ++ xs) (slice (a + m) g.width) p))
    bound (m + g.width) 1
    (by
      intro p a hcost hpre hbound
      have hq_a : q < a := lt_of_lt_of_le (lt_listBound (by simp)) hbound
      have hxs_a : ∀ i ∈ xs, i < a := fun i hi =>
        lt_of_lt_of_le (lt_listBound (by simp [hi])) hbound
      have hns_a : ∀ i ∈ ns, i < a := fun i hi =>
        lt_of_lt_of_le (lt_listBound (by simp [hi])) hbound
      have hq_live : p.F.live (g.depth + 1) (p.reg q).key :=
        hpre.2 (p.reg q).key (by simp [keys])
      let bad : Test := fun t f =>
        ∃ (ys : List (Z2BMS.Model.Name Tag)) (us : List Nat),
          ys.length = m ∧
          (∀ Y ∈ ys, Y.Before t.a) ∧
          Layout (ys ++ (names p xs).map (Z2BMS.Model.Name.rename f)) us g.width ∧
          Protected t g.depth (f (p.reg q).key) us ∧
          Holds E g t (nums p ns) (ys ++ (names p xs).map (Z2BMS.Model.Name.rename f)) us
      obtain ⟨G, f, hmove, hGsz, _, hres⟩ :=
        settle p.F (by omega) (g.depth + 1) (p.reg q).key hd hq_live bad
      have h0_lt : 0 < G.s.a := lt_of_le_of_lt (Nat.zero_le G.w) G.hi.lt
      rcases hres with hseal | hbad
      · refine ⟨G, f, defaultBlock (m + g.width), hmove, by omega,
          defaultBlock_before h0_lt, ?_⟩
        intro r g' hGr hagree _
        left
        have hnums : nums r ns = nums p ns := nums_agree hagree hns_a
        have hnames : names r xs = (names p xs).map (Z2BMS.Model.Name.rename (g' ∘ f)) :=
          names_agree hagree hxs_a
        have hq_reg : (r.reg q).key = g' (f (p.reg q).key) := by
          rw [hagree q hq_a, Z2BMS.Model.Cell.rename_key]
          rfl
        change Holds E (.negBlock m g) r.F.s (nums r ns) (names r xs) ((r.reg q).key :: keys r qs)
        rw [holds_negBlock_cons, hnums, hnames, hq_reg]
        simpa only [bad, List.map_map, Function.comp_def, Z2BMS.Model.Name.rename_comp] using
          hseal.carry hGr.file
      · obtain ⟨ys, us, hys_len, hys_bef, hlay, hprot, hholds⟩ := hbad
        have hus_len : us.length = g.width := hlay.1
        have hfq_live : G.s.e g.depth (f (p.reg q).key) G.w :=
          (hmove.live hd hq_live).lower (Nat.lt_succ_self g.depth)
        have hus_live : ∀ u ∈ us, G.live g.depth u := fun u hu =>
          (hprot u hu).trans hfq_live
        have hus_lt : ∀ u ∈ us, u < G.s.a := fun u hu =>
          ((hus_live u hu).trans (G.hi.lower (by omega))).lt
        refine ⟨G, f, packNamesKeys m g.width ys us, hmove, by omega,
          packNamesKeys_before h0_lt hys_bef hus_lt, ?_⟩
        intro r g' hGr hagree hblk
        right
        have hnums : nums r ns = nums p ns := nums_agree hagree hns_a
        have hnames_xs : names r xs =
            ((names p xs).map (Z2BMS.Model.Name.rename f)).map (Z2BMS.Model.Name.rename g') := by
          rw [names_agree hagree hxs_a]
          simp only [List.map_map, Function.comp_def, Z2BMS.Model.Name.rename_comp]
        have hnames_ys : names r (slice a m) = ys.map (Z2BMS.Model.Name.rename g') :=
          names_slice_packNamesKeys hys_len hblk
        have hnames_all : names r (slice a m ++ xs) =
            (ys ++ (names p xs).map (Z2BMS.Model.Name.rename f)).map (Z2BMS.Model.Name.rename g') := by
          simp only [names, List.map_append] at hnames_ys hnames_xs ⊢
          rw [hnames_ys, hnames_xs]
        have hkeys_us : keys r (slice (a + m) g.width) = us.map g' :=
          keys_slice_packNamesKeys hus_len hblk
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hnames_all, hkeys_us]
          exact hlay.rename hGr.file.mono
        · rw [hkeys_us]
          intro u' hu'
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
          exact hGr.live (by omega) (hus_live u hu)
        · change Holds E g r.F.s (nums r ns) (names r (slice a m ++ xs))
            (keys r (slice (a + m) g.width))
          rw [hnums, hnames_all, hkeys_us]
          exact Holds.carry hE hGr.file hholds)
  refine hdem.imp fun L hL hfit => ?_
  constructor
  · exact negBlock_forward E hE g m q ns xs qs hd L hfit
  · intro hno
    obtain ⟨a, _, ha⟩ := hL hfit
    rcases (SSO.Limit.or.mp ha) with hpos | hwit
    · exact hpos
    · exfalso
      obtain ⟨hcf, hcev⟩ := SSO.Limit.and.mp hwit
      exact hno ⟨slice a m, slice (a + m) g.width, slice_length a m, hcf, hcev⟩

end TR0.Upper.Pool
