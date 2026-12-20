import TR0.Upper.Pool
import TR0.Upper.Evidence

/-!
# Register-indexed addresses, evidence layout, and fresh key allocation

- `nums`, `names`, `keys`: project register index lists to numeric values,
  finite-support names, and address keys inside a `Pool Tag k`.
- `Fit p d w xs ks`: `Layout` and row-`d` anchor protection for register-indexed
  name context `xs` and key list `ks` of width `w`.
- `Evidence E g ns xs ks p`: register-indexed `Holds` predicate on `Pool Tag k`.
- `nums_agree`, `names_agree`, `keys_agree`, `Fit.transport`: transport under
  register agreement up to `a` and a corresponding frame `Move` with `d ≤ k + 1`.
- `fresh_layout`: frame-level fresh key generation before `demand` via
  `high_refresh`, yielding a strictly descending list of `w` fresh keys
  (including `w = 0`) with `Layout` and row-`j` protection for every `j ≤ n`.
- `fresh`: generic forcing of a register-indexed `Fit` witness via `demand`
  at cost `1` and width `w`.
-/

set_option autoImplicit false

namespace TR0.Upper.Pool

/-- Numeric parameters stored at register indices `is`. -/
def nums {Tag : Type} {k : Nat} (p : Pool Tag k) (is : List Nat) : List Nat :=
  is.map fun i => (p.reg i).num

/-- Finite-support names stored at register indices `is`. -/
def names {Tag : Type} {k : Nat} (p : Pool Tag k) (is : List Nat) :
    List (Z2BMS.Model.Name Tag) :=
  is.map fun i => (p.reg i).name

/-- Address keys stored at register indices `is`. -/
def keys {Tag : Type} {k : Nat} (p : Pool Tag k) (is : List Nat) : List Nat :=
  is.map fun i => (p.reg i).key

/-- Layout and row-`d` anchor protection for register-indexed context `xs`
and key list `ks` of width `w`. -/
def Fit {Tag : Type} {k : Nat} (p : Pool Tag k) (d w : Nat) (xs ks : List Nat) : Prop :=
  Layout (names p xs) (keys p ks) w ∧ Protected p.F.s d p.F.w (keys p ks)

/-- Register-indexed gate evidence predicate on `Pool Tag k`. -/
def Evidence {Tag : Type} {k : Nat} (E : Eval Tag) (g : Z2BMS.Logic.Gate)
    (ns xs ks : List Nat) (p : Pool Tag k) : Prop :=
  Holds E g p.F.s (nums p ns) (names p xs) (keys p ks)

/-- Numeric projections are invariant under renamed register agreement below `a`. -/
theorem nums_agree {Tag : Type} {k a : Nat} {p q : Pool Tag k} {f : Nat → Nat}
    {is : List Nat}
    (hreg : ∀ i, i < a → q.reg i = (p.reg i).rename f)
    (hi : ∀ i ∈ is, i < a) :
    nums q is = nums p is :=
  List.map_congr_left fun i him => by
    rw [hreg i (hi i him), Z2BMS.Model.Cell.rename_num]

/-- Name projections rename pointwise under renamed register agreement below `a`. -/
theorem names_agree {Tag : Type} {k a : Nat} {p q : Pool Tag k} {f : Nat → Nat}
    {is : List Nat}
    (hreg : ∀ i, i < a → q.reg i = (p.reg i).rename f)
    (hi : ∀ i ∈ is, i < a) :
    names q is = (names p is).map (Z2BMS.Model.Name.rename f) := by
  simp only [names, List.map_map]
  exact List.map_congr_left fun i him => by
    rw [Function.comp_apply, hreg i (hi i him), Z2BMS.Model.Cell.rename_name]

/-- Key projections rename pointwise under renamed register agreement below `a`. -/
theorem keys_agree {Tag : Type} {k a : Nat} {p q : Pool Tag k} {f : Nat → Nat}
    {is : List Nat}
    (hreg : ∀ i, i < a → q.reg i = (p.reg i).rename f)
    (hi : ∀ i ∈ is, i < a) :
    keys q is = (keys p is).map f := by
  simp only [keys, List.map_map]
  exact List.map_congr_left fun i him => by
    rw [Function.comp_apply, hreg i (hi i him), Z2BMS.Model.Cell.rename_key]

/-- `Fit` transports along a frame `Move` and renamed register agreement below `a`
whenever all referenced indices lie below `a` and `d ≤ k + 1`. -/
theorem Fit.transport {Tag : Type} {k a d w : Nat} {p q : Pool Tag k} {f : Nat → Nat}
    {xs ks : List Nat}
    (hmove : Move p.F q.F f)
    (hreg : ∀ i, i < a → q.reg i = (p.reg i).rename f)
    (hxs : ∀ i ∈ xs, i < a)
    (hks : ∀ i ∈ ks, i < a)
    (hd : d ≤ k + 1)
    (hfit : Fit p d w xs ks) :
    Fit q d w xs ks := by
  obtain ⟨hlay, hprot⟩ := hfit
  rw [Fit, names_agree hreg hxs, keys_agree hreg hks]
  refine ⟨hlay.rename hmove.file.mono, ?_⟩
  intro u' hu'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
  exact hmove.live hd (hprot u hu)

/-- Frame-level fresh key generation before `demand`: from a nonempty `Frame n`,
any width `w` (including `w = 0`), and names supported below `F.s.a`,
`high_refresh` yields a moved frame `G` of size `F.size - 1` and a strictly
descending list `us` of `w` fresh keys in `[F.s.a, G.w)` satisfying `Layout xs us w`
and `Protected G.s j G.w us` for every `j ≤ n`. -/
theorem fresh_layout {n : Nat} {Tag : Type} (F : Frame n) (hpos : 0 < F.size)
    (w : Nat) (xs : List (Z2BMS.Model.Name Tag))
    (hxs : ∀ X ∈ xs, X.Before F.s.a) :
    ∃ (G : Frame n) (us : List Nat),
      Move F G id ∧
      G.size = F.size - 1 ∧
      Z2BMS.Matrix.rank G.s.A < Z2BMS.Matrix.rank F.s.A ∧
      (∀ q, q < F.s.a → q < G.w) ∧
      (∀ u ∈ us, F.s.a ≤ u ∧ u < G.w ∧ G.live n u) ∧
      Layout xs us w ∧
      ∀ j, j ≤ n → Protected G.s j G.w us := by
  obtain ⟨G, k, _, hmove, hsz, hrank, hbelow, hge, hchain, hlive, _, _, _⟩ :=
    high_refresh F hpos w
  let us : List Nat := (List.range w).reverse.map k
  have hmem_idx : ∀ {u}, u ∈ us → ∃ i, i < w ∧ k i = u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    exact ⟨i, List.mem_range.mp (List.mem_reverse.mp hi), rfl⟩
  have hlen : us.length = w := by simp [us]
  have hdesc : us.Pairwise (· > ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hiw : i < w := hlen ▸ hi
    have hjw : j < w := hlen ▸ hj
    simp only [us, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    exact (hchain (by omega : w - 1 - j < w - 1 - i) (by omega : w - 1 - i < w)).lt
  have hnew : ∀ u ∈ us, F.s.a ≤ u ∧ u < G.w ∧ G.live n u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := hmem_idx hu
    exact ⟨hge i hi, (hlive i hi).lt, hlive i hi⟩
  have hlay : Layout xs us w := by
    refine ⟨hlen, hdesc, fun q hq X hX r hr => ?_⟩
    exact lt_of_lt_of_le (hxs X hX r hr) (hnew q hq).1
  have hprot : ∀ j, j ≤ n → Protected G.s j G.w us := by
    intro j hj u hu
    have hl : G.s.e n u G.w := (hnew u hu).2.2
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact hl.lower hlt
    · exact hl
  exact ⟨G, us, hmove, hsz, hrank, hbelow, hnew, hlay, hprot⟩

/-- Generically allocate `w` fresh register-indexed keys satisfying `Fit p d w xs ks`
for any `d ≤ k + 1` and width `w` (including `w = 0`), via `demand` at cost `1`. -/
theorem fresh {Tag : Type} {k : Nat} (d w : Nat) (xs : List Nat) (hd : d ≤ k + 1) :
    (basis Tag k).Generic (fun L => ∃ ks, L (fun p => Fit p d w xs ks)) := by
  let bound := xs.foldr max 0 + 1
  have hxs_lt : ∀ i ∈ xs, i < bound := by
    intro i hi
    have hle : i ≤ xs.foldr max 0 := by
      induction xs with
      | nil => cases hi
      | cons x t ih =>
        rcases List.mem_cons.mp hi with rfl | ht
        · exact Nat.le_max_left i (t.foldr max 0)
        · exact Nat.le_trans (ih ht) (Nat.le_max_right x (t.foldr max 0))
    exact Nat.lt_succ_of_le hle
  refine (demand (fun _ => True)
    (fun a p => Fit p d w xs ((List.range w).map (a + ·)))
    bound w 1 ?_).imp fun L hL => ?_
  · intro p a hcost _ hbound
    have hnames : ∀ X ∈ names p xs, X.Before p.F.s.a := by
      intro X hX
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hX
      exact (p.ok i).2
    obtain ⟨G, us, hmove, hsz, _, _, hnew, hlay, hprot⟩ :=
      fresh_layout p.F (by omega) w (names p xs) hnames
    have hus_len : us.length = w := hlay.1
    let out : Fin w → Z2BMS.Model.Cell Tag :=
      fun i => ⟨0, us[i.val]'(by omega), .seed⟩
    refine ⟨G, id, out, hmove, by omega, ?_, ?_⟩
    · intro i
      have hmem : us[i.val]'(by omega) ∈ us := List.getElem_mem _
      have hlt : us[i.val]'(by omega) < G.s.a :=
        lt_trans (hnew _ hmem).2.1 G.hi.lt
      exact ⟨hlt, Z2BMS.Model.Name.before_seed G.s.a⟩
    · intro q g hg hagree hblk
      have hxs_a : ∀ i ∈ xs, i < a :=
        fun i hi => lt_of_lt_of_le (hxs_lt i hi) hbound
      have hnames_eq : names q xs = (names p xs).map (Z2BMS.Model.Name.rename g) := by
        simpa [Function.comp_def] using names_agree hagree hxs_a
      have hkeys_eq : keys q ((List.range w).map (a + ·)) = us.map g := by
        apply List.ext_getElem
        · simp [keys, hus_len]
        · intro i hi1 hi2
          have hiw : i < w := by simpa [keys] using hi1
          have hblk_i := hblk ⟨i, hiw⟩
          simp [keys, out, hblk_i]
      rw [Fit, hnames_eq, hkeys_eq]
      refine ⟨hlay.rename hg.file.mono, ?_⟩
      intro u' hu'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
      exact hg.live hd (hprot d hd u hu)
  · obtain ⟨a, _, ha⟩ := hL L.full
    exact ⟨(List.range w).map (a + ·), ha⟩

end TR0.Upper.Pool
