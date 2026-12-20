import TR0.Upper.Early
import TR0.Upper.Window

/-!
# Outcome trichotomy for TR₀ upper bounds

- `joinName`: `Name.app (.pairGap n (Inline.width g) (Inline.negBit g)) ns [u] (D :: R :: xs)`.
- `Direct`, `Split`, `Raw`, and their disjunction `Outcome` over a `Frame n`.
- `choose_outcome`: from `Persistent E`, `2 ≤ F.size`, and all inputs supported below
  `F.s.a`, prepares a window and performs either a refill (yielding `Direct` or `Split`)
  or a jump (yielding `Raw`), reducing `F.size` by `2`.
-/

set_option autoImplicit false

open Z2BMS.Matrix Z2BMS.Logic Z2BMS.Model

namespace TR0.Upper

/-- The `pairGap` name witnessing failure bits below `u` over `D :: R :: xs`. -/
def joinName (n : Nat) (g : Gate) (ns : List Nat)
    (D R : Name Tag) (xs : List (Name Tag)) (u : Nat) : Name Tag :=
  Name.app (.pairGap n (Inline.width g) (Inline.negBit g)) ns [u] (D :: R :: xs)

/-- Direct positive outcome: an eligible witness `Y` at `F.w` satisfying `Inline.full g`. -/
def Direct (E : Eval Tag) {n : Nat} (F : Frame n) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag))
    (Y : Name Tag) (us : List Nat) : Prop :=
  Eligible F.s n (Inline.width g) F.w (D :: R :: xs) Y us ∧
    Holds E (Inline.full g) F.s ns (Y :: D :: R :: xs) (us.take (Inline.full g).width)

/-- Split outcome: a live early seal at `(u, x)` paired with a missing gap and an
eligible `joinName` witness at a higher live row-`n` key `U`. -/
def Split (E : Eval Tag) {n : Nat} (F : Frame n) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag))
    (u x U : Nat) (i : Option Nat) (us : List Nat) : Prop :=
  F.live n u ∧
  F.live 0 x ∧
  F.live n U ∧
  (∀ Y ∈ D :: R :: xs, Y.Before u) ∧
  u < x ∧
  ValidIndex E F.s D i ∧
  Early E F.s n g ns D R xs u x i ∧
  Missing E F.s n g ns D R xs U i ∧
  Eligible F.s n (Inline.width g) U (D :: R :: xs) (joinName n g ns D R xs u) us

/-- Raw outcome: live row-`0` keys `u < x < z` carrying a full-solution `Missing` gap
at `u` and a `Ban` against `Bad` visits to `z`. -/
def Raw (E : Eval Tag) {n : Nat} (F : Frame n) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag))
    (u x z : Nat) : Prop :=
  F.live 0 u ∧
  F.live 0 x ∧
  F.live 0 z ∧
  (∀ Y ∈ D :: R :: xs, Y.Before u) ∧
  u < x ∧
  x < z ∧
  Missing E F.s n g ns D R xs u none ∧
  Ban E F.s n g ns D R xs u x z

/-- Three-way outcome disjunction for stepping a gate over a working frame. -/
def Outcome (E : Eval Tag) {n : Nat} (F : Frame n) (g : Gate)
    (ns : List Nat) (D R : Name Tag) (xs : List (Name Tag)) : Prop :=
  (∃ Y us, Direct E F g ns D R xs Y us) ∨
  (∃ u x U i us, Split E F g ns D R xs u x U i us) ∨
  (∃ u x z, Raw E F g ns D R xs u x z)

private theorem before_mono {a b : Nat} {Y : Name Tag}
    (hY : Y.Before a) (h : ∀ q, q < a → q < b) : Y.Before b := by
  simpa only [Name.rename_id] using Name.before_rename (f := id) h hY

private theorem rename_eq_of_fix {u : Nat} {h : Nat → Nat} {Y : Name Tag}
    (hY : Y.Before u) (hfix : ∀ q, q < u → h q = q) : Y.rename h = Y :=
  (Name.rename_congr_of_before hfix hY).trans (Name.rename_id Y)

private theorem map_rename_eq_of_fix {u : Nat} {h : Nat → Nat} {xs : List (Name Tag)}
    (hxs : ∀ Y ∈ xs, Y.Before u) (hfix : ∀ q, q < u → h q = q) :
    xs.map (Name.rename h) = xs :=
  calc
    xs.map (Name.rename h) = xs.map id :=
      List.map_congr_left fun Y hY => rename_eq_of_fix (hxs Y hY) hfix
    _ = xs := List.map_id xs

private theorem edge_zero {s : Site} {n a b : Nat} (h : s.e n a b) : s.e 0 a b := by
  cases n with
  | zero => exact h
  | succ m => exact h.lower (Nat.zero_lt_succ m)

/-- Choose a `Direct`, `Split`, or `Raw` outcome on a frame reduced by two blocks. -/
theorem choose_outcome {E : Eval Tag} (hE : Persistent E) {n : Nat} (F : Frame n)
    (hsize : 2 ≤ F.size) (g : Gate) (ns : List Nat)
    (D R : Name Tag) (xs : List (Name Tag))
    (hbefore : ∀ Y ∈ D :: R :: xs, Y.Before F.s.a) :
    ∃ (G : Frame n) (f : Nat → Nat),
      Move F G f ∧
      G.size = F.size - 2 ∧
      Outcome E G g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) := by
  obtain ⟨W, hW_above, hW_finish⟩ := prepare_window F hsize
  have hbeforeW : ∀ Y ∈ D :: R :: xs, Y.Before W.u :=
    fun Y hY => before_mono (hbefore Y hY) hW_above
  have hid : Name.rename (Tag := Tag) id = id := funext Name.rename_id
  by_cases hdirect :
      ∃ (s : Site) (p : Nat → Nat),
        Visit W.s s W.z p ∧
        Hit E s n (Inline.width g) (p W.u) (Inline.full g) ns
          (D.rename p :: R.rename p :: xs.map (Name.rename p))
  · obtain ⟨s, p, hvis, Y, us, helig, hholds⟩ := hdirect
    obtain ⟨t, _, g', _, href⟩ := refill W hvis (Inline.width g)
    obtain ⟨G, hGs, hGw, hGsize, hmove⟩ := hW_finish t (g' ∘ p) href.combined
    have hbeforeP : ∀ Z ∈ D.rename p :: R.rename p :: xs.map (Name.rename p), Z.Before (p W.u) := by
      intro Z hZ
      simp only [List.mem_cons, List.mem_map] at hZ
      rcases hZ with rfl | rfl | ⟨Z₀, hZ₀, rfl⟩
      · exact Name.before_rename (fun _ hr => hvis.mono hr) (hbeforeW D (by simp))
      · exact Name.before_rename (fun _ hr => hvis.mono hr) (hbeforeW R (by simp))
      · exact Name.before_rename (fun _ hr => hvis.mono hr) (hbeforeW Z₀ (by simp [hZ₀]))
    have hDp : D.rename (g' ∘ p) = D.rename p := by
      rw [← Name.rename_comp]
      exact rename_eq_of_fix (hbeforeP (D.rename p) (by simp)) href.fixG
    have hRp : R.rename (g' ∘ p) = R.rename p := by
      rw [← Name.rename_comp]
      exact rename_eq_of_fix (hbeforeP (R.rename p) (by simp)) href.fixG
    have hxsp : xs.map (Name.rename (g' ∘ p)) = xs.map (Name.rename p) := by
      have : xs.map (Name.rename (g' ∘ p)) = (xs.map (Name.rename p)).map (Name.rename g') := by
        simp only [List.map_map, Function.comp_def, Name.rename_comp]
      rw [this]
      exact map_rename_eq_of_fix (fun Z hZ => hbeforeP Z (by simp [hZ])) href.fixG
    have hpu_lt_pd : p W.u < p W.d := hvis.mono W.ud.lt
    refine ⟨G, g' ∘ p, hmove, hGsize, Or.inl ⟨Y, us, ?_⟩⟩
    unfold Direct
    rw [hGs, hGw, hDp, hRp, hxsp]
    refine ⟨⟨helig.1, ?_⟩, ?_⟩
    · intro v hv
      have he := href.last.edge hpu_lt_pd (helig.2 v hv)
      rwa [href.fixG v (helig.2 v hv).lt] at he
    · simpa only [List.map_cons, hid, id_eq, List.map_id] using Holds.carry hE href.keep hholds
  · by_cases hbad :
        ∃ (s : Site) (p : Nat → Nat),
          Visit W.s s W.z p ∧
          Bad E s n g ns (D.rename p) (R.rename p) (xs.map (Name.rename p)) (p W.u) (p W.x)
    · obtain ⟨s, p, hvis, i, hval, hmiss, hearly⟩ := hbad
      obtain ⟨t, f, g', keys, href⟩ := refill W hvis (Inline.width g)
      obtain ⟨G, hGs, hGw, hGsize, hmove⟩ := hW_finish t (g' ∘ p) href.combined
      have hbeforeP :
          ∀ Z ∈ D.rename p :: R.rename p :: xs.map (Name.rename p), Z.Before (p W.u) := by
        intro Z hZ
        simp only [List.mem_cons, List.mem_map] at hZ
        rcases hZ with rfl | rfl | ⟨Z₀, hZ₀, rfl⟩
        · exact Name.before_rename (fun _ hr => hvis.mono hr) (hbeforeW D (by simp))
        · exact Name.before_rename (fun _ hr => hvis.mono hr) (hbeforeW R (by simp))
        · exact Name.before_rename (fun _ hr => hvis.mono hr) (hbeforeW Z₀ (by simp [hZ₀]))
      have hfix_D : ∀ h : Nat → Nat, (∀ q, q < p W.u → h q = q) →
          (D.rename p).rename h = D.rename p :=
        fun _ hfix => rename_eq_of_fix (hbeforeP (D.rename p) (by simp)) hfix
      have hfix_R : ∀ h : Nat → Nat, (∀ q, q < p W.u → h q = q) →
          (R.rename p).rename h = R.rename p :=
        fun _ hfix => rename_eq_of_fix (hbeforeP (R.rename p) (by simp)) hfix
      have hfix_xs : ∀ h : Nat → Nat, (∀ q, q < p W.u → h q = q) →
          (xs.map (Name.rename p)).map (Name.rename h) = xs.map (Name.rename p) :=
        fun _ hfix => map_rename_eq_of_fix (fun Z hZ => hbeforeP Z (by simp [hZ])) hfix
      have hDg : D.rename (g' ∘ p) = D.rename p := by
        rw [← Name.rename_comp]
        exact hfix_D g' href.fixG
      have hRg : R.rename (g' ∘ p) = R.rename p := by
        rw [← Name.rename_comp]
        exact hfix_R g' href.fixG
      have hxsg : xs.map (Name.rename (g' ∘ p)) = xs.map (Name.rename p) := by
        have : xs.map (Name.rename (g' ∘ p)) = (xs.map (Name.rename p)).map (Name.rename g') := by
          simp only [List.map_map, Function.comp_def, Name.rename_comp]
        rw [this]
        exact hfix_xs g' href.fixG
      have hpu_lt_sa : p W.u < s.a := hvis.room W.u W.uz.lt
      have hpu_lt_px : p W.u < p W.x := hvis.mono (lt_trans W.ud.lt W.dx)
      have hval' : ValidIndex E t (D.rename p) i := by
        simpa only [hid, id_eq] using hval.carry hE href.keep
      have hearly' : Early E t n g ns (D.rename p) (R.rename p) (xs.map (Name.rename p))
          (p W.u) (p W.x) i := by
        simpa only [hid, id_eq, List.map_id] using hearly.carry href.keep
      have hmiss' : Missing E t n g ns (D.rename p) (R.rename p) (xs.map (Name.rename p))
          (f (p W.u)) i := by
        have hm := hmiss.carry href.second
        rwa [hfix_D f href.fixF, hfix_R f href.fixF, hfix_xs f href.fixF] at hm
      have helig' :
          Eligible t n (Inline.width g) (f (p W.u))
            (D.rename p :: R.rename p :: xs.map (Name.rename p))
            (joinName n g ns (D.rename p) (R.rename p) (xs.map (Name.rename p)) (p W.u))
            keys := by
        refine ⟨⟨href.length, href.ordered, ?_⟩, href.«protected»⟩
        intro q hq Z hZ
        have hpu_lt_q : p W.u < q := lt_of_lt_of_le hpu_lt_sa (href.fresh q hq)
        rcases List.mem_cons.mp hZ with rfl | hZ'
        · unfold joinName
          refine (Name.before_app _ _ _ _ q).mpr ⟨?_, ?_⟩
          · intro v hv
            simp only [List.mem_singleton] at hv
            exact hv ▸ hpu_lt_q
          · intro Y hY
            exact before_mono (hbeforeP Y hY) (fun _ hr => lt_trans hr hpu_lt_q)
        · exact before_mono (hbeforeP Z hZ') (fun _ hr => lt_trans hr hpu_lt_q)
      refine ⟨G, g' ∘ p, hmove, hGsize,
        Or.inr (Or.inl ⟨p W.u, p W.x, f (p W.u), i, keys, ?_⟩)⟩
      unfold Split Frame.live
      rw [hGs, hGw, hDg, hRg, hxsg]
      exact ⟨href.liveU.trans href.high,
        href.liveX.trans (edge_zero href.high),
        href.high,
        hbeforeP,
        hpu_lt_px,
        hval',
        hearly',
        hmiss',
        helig'⟩
    · have hmissW : Missing E W.s n g ns D R xs W.u none := by
        refine ⟨W.z, W.uz.lower (Nat.zero_lt_succ n), W.za.lt, fun s p hvis hhit => ?_⟩
        exact hdirect ⟨s, p, hvis, by simpa only [List.map_cons] using hhit⟩
      have hbanW : Ban E W.s n g ns D R xs W.u W.x W.z :=
        fun s p hvis hb => hbad ⟨s, p, hvis, hb⟩
      obtain ⟨t, h₀, hj⟩ := jump W.ua (le_of_lt W.ud.lt) (lt_trans W.dx (lt_trans W.xz.lt W.za.lt))
      obtain ⟨G, hGs, hGw, hGsize, hmove⟩ := hW_finish t h₀ hj.toVisit
      have hD0 : D.rename h₀ = D := rename_eq_of_fix (hbeforeW D (by simp)) hj.fix
      have hR0 : R.rename h₀ = R := rename_eq_of_fix (hbeforeW R (by simp)) hj.fix
      have hxs0 : xs.map (Name.rename h₀) = xs :=
        map_rename_eq_of_fix (fun Y hY => hbeforeW Y (by simp [hY])) hj.fix
      have hmissT : Missing E t n g ns D R xs W.u none := by
        simpa only [hid, id_eq, List.map_id] using hmissW.carry hj.keep
      have hbanT : Ban E t n g ns D R xs W.u W.x W.z := by
        simpa only [hid, id_eq, List.map_id] using hbanW.carry hj.keep W.za.lt
      refine ⟨G, h₀, hmove, hGsize, Or.inr (Or.inr ⟨W.u, W.x, W.z, ?_⟩)⟩
      unfold Raw Frame.live
      rw [hGs, hGw, hD0, hR0, hxs0]
      exact ⟨hj.feed (Nat.lt_succ_self 0) (W.ua.lower (Nat.zero_lt_succ 0)),
        hj.feed (Nat.lt_succ_self 0) (W.xz.trans W.za),
        hj.feed (Nat.lt_succ_self 0) W.za,
        hbeforeW,
        lt_trans W.ud.lt W.dx,
        W.xz.lt,
        hmissT,
        hbanT⟩

end TR0.Upper
