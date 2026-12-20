import TR0.Upper.Alternatives
import TR0.Upper.Pack

/-!
# Generic register-pool registration of TR₀ outcome alternatives

- `joinName_rename`: `joinName` commutes with `Name.rename`.
- `Direct.carry`, `Split.carry`, `Raw.carry`: transport of all three outcome
  branches along an arbitrary frame `Move` (using `Move.live` for `Direct`
  anchor eligibility, `Eligible.carry` for `Split`, and `Ban.carry` for `Raw`).
- `outcome_generic`: for every `E : Eval Tag` with `Persistent E`, generically
  registers one of `Direct`, `Split` (with `joinName` stored alongside `u`,
  and index `none` or `some a`), or `Raw` in a single `Pool.demand` step of
  cost `2` and width `3 + Inline.width g`, splitting the four-way disjunction
  via `SSO.Limit.or` before existentially hiding register addresses.
-/

set_option autoImplicit false

open Z2BMS.Matrix Z2BMS.Logic Z2BMS.Model

namespace TR0.Upper

private theorem before_mono {a b : Nat} {Y : Name Tag}
    (hY : Y.Before a) (h : ∀ q, q < a → q < b) : Y.Before b := by
  simpa only [Name.rename_id] using Name.before_rename (f := id) h hY

/-- `joinName` commutes with renaming of its name and key arguments. -/
@[simp] theorem joinName_rename (n : Nat) (g : Gate) (ns : List Nat)
    (D R : Name Tag) (xs : List (Name Tag)) (u : Nat) (f : Nat → Nat) :
    (joinName n g ns D R xs u).rename f =
      joinName n g ns (D.rename f) (R.rename f) (xs.map (Name.rename f)) (f u) := by
  simp [joinName]

/-- `Direct` transports along any frame `Move` when `E` is persistent. -/
theorem Direct.carry {E : Eval Tag} (hE : Persistent E)
    {n : Nat} {F G : Frame n} {f : Nat → Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {Y : Name Tag} {us : List Nat}
    (hm : Move F G f) (h : Direct E F g ns D R xs Y us) :
    Direct E G g ns (D.rename f) (R.rename f) (xs.map (Name.rename f))
      (Y.rename f) (us.map f) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [List.map_cons] using h.1.1.rename hm.file.mono
  · intro v' hv'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    exact hm.live (le_refl n) (h.1.2 v hv)
  · simpa only [List.map_cons, List.map_take] using Holds.carry hE hm.file h.2

/-- `Split` transports along any frame `Move` when `E` is persistent. -/
theorem Split.carry {E : Eval Tag} (hE : Persistent E)
    {n : Nat} {F G : Frame n} {f : Nat → Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u x U : Nat}
    {i : Option Nat} {us : List Nat}
    (hm : Move F G f) (h : Split E F g ns D R xs u x U i us) :
    Split E G g ns (D.rename f) (R.rename f) (xs.map (Name.rename f))
      (f u) (f x) (f U) i (us.map f) := by
  obtain ⟨hliveU, hliveX, hliveBigU, hbefore, hux, hval, hearly, hmiss, helig⟩ := h
  have hU_lt : U < F.s.a := lt_trans hliveBigU.lt F.hi.lt
  refine ⟨hm.live (le_refl n) hliveU,
    hm.live (Nat.zero_le n) hliveX,
    hm.live (le_refl n) hliveBigU,
    ?_,
    hm.file.mono hux,
    hval.carry hE hm.file,
    hearly.carry hm.file,
    hmiss.carry hm.file,
    ?_⟩
  · intro Z hZ
    simp only [List.mem_cons, List.mem_map] at hZ
    rcases hZ with rfl | rfl | ⟨Z₀, hZ₀, rfl⟩
    · exact Name.before_rename (fun _ hq => hm.file.mono hq) (hbefore D (by simp))
    · exact Name.before_rename (fun _ hq => hm.file.mono hq) (hbefore R (by simp))
    · exact Name.before_rename (fun _ hq => hm.file.mono hq) (hbefore Z₀ (by simp [hZ₀]))
  · simpa only [List.map_cons, joinName_rename] using Eligible.carry helig hm.file hU_lt

/-- `Raw` transports along any frame `Move`. -/
theorem Raw.carry {E : Eval Tag}
    {n : Nat} {F G : Frame n} {f : Nat → Nat} {g : Gate} {ns : List Nat}
    {D R : Name Tag} {xs : List (Name Tag)} {u x z : Nat}
    (hm : Move F G f) (h : Raw E F g ns D R xs u x z) :
    Raw E G g ns (D.rename f) (R.rename f) (xs.map (Name.rename f))
      (f u) (f x) (f z) := by
  obtain ⟨hliveU, hliveX, hliveZ, hbefore, hux, hxz, hmiss, hban⟩ := h
  have hz_lt : z < F.s.a := lt_trans hliveZ.lt F.hi.lt
  refine ⟨hm.live (Nat.zero_le n) hliveU,
    hm.live (Nat.zero_le n) hliveX,
    hm.live (Nat.zero_le n) hliveZ,
    ?_,
    hm.file.mono hux,
    hm.file.mono hxz,
    hmiss.carry hm.file,
    hban.carry hm.file hz_lt⟩
  intro Z hZ
  simp only [List.mem_cons, List.mem_map] at hZ
  rcases hZ with rfl | rfl | ⟨Z₀, hZ₀, rfl⟩
  · exact Name.before_rename (fun _ hq => hm.file.mono hq) (hbefore D (by simp))
  · exact Name.before_rename (fun _ hq => hm.file.mono hq) (hbefore R (by simp))
  · exact Name.before_rename (fun _ hq => hm.file.mono hq) (hbefore Z₀ (by simp [hZ₀]))

private def outcomeBlock (w : Nat) (c0 c1 c2 : Cell Tag) (us : List Nat)
    (i : Fin (3 + w)) : Cell Tag :=
  match i.val with
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | m + 3 => ⟨0, us[m]?.getD 0, .seed⟩

private theorem outcomeBlock_before {w b : Nat} {c0 c1 c2 : Cell Tag} {us : List Nat}
    (hb : 0 < b)
    (h0 : c0.Before b) (h1 : c1.Before b) (h2 : c2.Before b)
    (hus : ∀ u ∈ us, u < b) :
    ∀ i : Fin (3 + w), (outcomeBlock w c0 c1 c2 us i).Before b := by
  intro i
  unfold outcomeBlock
  match i.val with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | m + 3 =>
    dsimp only
    refine ⟨?_, Name.before_seed b⟩
    cases hget : us[m]? with
    | none => exact hb
    | some u => exact hus u (List.mem_of_getElem? hget)

private theorem keys_slice_outcomeBlock {k a w : Nat} {q : Pool Tag k} {f : Nat → Nat}
    {c0 c1 c2 : Cell Tag} {us : List Nat}
    (hus : us.length = w)
    (hblk : ∀ i : Fin (3 + w), q.reg (a + i.val) = (outcomeBlock w c0 c1 c2 us i).rename f) :
    q.keys (Pool.slice (a + 3) w) = us.map f := by
  apply List.ext_getElem
  · simp [Pool.keys, hus]
  · intro i hi1 hi2
    have hiw : i < w := by simpa [Pool.keys] using hi1
    have hbi := hblk ⟨i + 3, by omega⟩
    have hget : us[i]? = some (us[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [Pool.keys, Pool.slice, List.getElem_map, List.getElem_range]
    have hidx : a + 3 + i = a + (i + 3) := by omega
    rw [hidx, hbi]
    simp [outcomeBlock, hget]

/-- Generically registers a `Direct`, `Split` (with `joinName` stored alongside `u`),
or `Raw` outcome for every gate `g` and register-indexed parameters `(ns, D, R, xs)`. -/
theorem outcome_generic {k : Nat} (E : Eval Tag) (hE : Persistent E) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ (g : Gate) (ns : List Nat) (D R : Nat) (xs : List Nat),
        (∃ Y us, L (fun p =>
          Direct E p.F g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
            (p.reg Y).name (p.keys us))) ∨
        (∃ (u x U J : Nat) (i : Option Nat) (us : List Nat), L (fun p =>
          Split E p.F g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
            (p.reg u).key (p.reg x).key (p.reg U).key
            (i.map (fun j => (p.reg j).num)) (p.keys us) ∧
          (p.reg J).name = joinName (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name
            (p.names xs) (p.reg u).key)) ∨
        (∃ u x z, L (fun p =>
          Raw E p.F g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
            (p.reg u).key (p.reg x).key (p.reg z).key))) := by
  refine SSO.Forcing.Generic.forall' fun g =>
    SSO.Forcing.Generic.forall' fun ns =>
    SSO.Forcing.Generic.forall' fun D =>
    SSO.Forcing.Generic.forall' fun R =>
    SSO.Forcing.Generic.forall' fun xs => ?_
  let w : Nat := Inline.width g
  let bound : Nat := Pool.listBound (D :: R :: (ns ++ xs))
  let DirectP : Nat → Pool Tag k → Prop := fun a p =>
    Direct E p.F g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
      (p.reg a).name (p.keys (Pool.slice (a + 3) w))
  let SplitNoneP : Nat → Pool Tag k → Prop := fun a p =>
    Split E p.F g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
      (p.reg a).key (p.reg (a + 1)).key (p.reg (a + 2)).key none
      (p.keys (Pool.slice (a + 3) w)) ∧
    (p.reg a).name = joinName (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name
      (p.names xs) (p.reg a).key
  let SplitSomeP : Nat → Pool Tag k → Prop := fun a p =>
    Split E p.F g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
      (p.reg a).key (p.reg (a + 1)).key (p.reg (a + 2)).key (some (p.reg a).num)
      (p.keys (Pool.slice (a + 3) w)) ∧
    (p.reg a).name = joinName (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name
      (p.names xs) (p.reg a).key
  let RawP : Nat → Pool Tag k → Prop := fun a p =>
    Raw E p.F g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
      (p.reg a).key (p.reg (a + 1)).key (p.reg (a + 2)).key
  let post : Nat → Pool Tag k → Prop := fun a p =>
    DirectP a p ∨ SplitNoneP a p ∨ SplitSomeP a p ∨ RawP a p
  have hdem :
      (Pool.basis Tag k).Generic (fun L =>
        L (fun _ => True) → ∃ a, bound ≤ a ∧ L (post a)) := by
    refine Pool.demand (fun _ => True) post bound (3 + w) 2 ?_
    intro p a hcost _ hbound
    have hbefore : ∀ Y ∈ (p.reg D).name :: (p.reg R).name :: p.names xs, Y.Before p.F.s.a := by
      intro Y hY
      simp only [List.mem_cons, Pool.names, List.mem_map] at hY
      rcases hY with rfl | rfl | ⟨j, _, rfl⟩
      · exact (p.ok D).2
      · exact (p.ok R).2
      · exact (p.ok j).2
    obtain ⟨G, f, hmove, hGsz, hout⟩ :=
      choose_outcome hE p.F hcost g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs) hbefore
    have ha_pos : 0 < G.s.a := lt_of_le_of_lt (Nat.zero_le G.w) G.hi.lt
    have hD_lt : D < a := lt_of_lt_of_le (Pool.lt_listBound (by simp)) hbound
    have hR_lt : R < a := lt_of_lt_of_le (Pool.lt_listBound (by simp)) hbound
    have hns_lt : ∀ j ∈ ns, j < a := fun j hj =>
      lt_of_lt_of_le (Pool.lt_listBound (by simp [hj])) hbound
    have hxs_lt : ∀ j ∈ xs, j < a := fun j hj =>
      lt_of_lt_of_le (Pool.lt_listBound (by simp [hj])) hbound
    have hseed : (⟨0, 0, .seed⟩ : Cell Tag).Before G.s.a := ⟨ha_pos, Name.before_seed G.s.a⟩
    have hGsz' : p.F.size ≤ G.size + 2 := by omega
    rcases hout with ⟨Y, us, hdir⟩ | ⟨u, x, U, i, us, hspl⟩ | ⟨u, x, z, hraw⟩
    · have hus_len : us.length = w := hdir.1.1.1
      have hus_lt : ∀ v ∈ us, v < G.s.a := fun v hv =>
        lt_trans (hdir.1.2 v hv).lt G.hi.lt
      have hY_bef : Y.Before G.s.a := by
        have hne : us ≠ [] := List.ne_nil_of_length_pos (by have := Inline.width_pos g; omega)
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil us hne
        exact before_mono (hdir.1.1.2.2 v hv Y (by simp)) fun _ hr => lt_trans hr (hus_lt v hv)
      let out := outcomeBlock w ⟨0, 0, Y⟩ ⟨0, 0, .seed⟩ ⟨0, 0, .seed⟩ us
      refine ⟨G, f, out, hmove, hGsz',
        outcomeBlock_before ha_pos ⟨ha_pos, hY_bef⟩ hseed hseed hus_lt, ?_⟩
      intro q g' hq hagree hblk
      have hcarry := Direct.carry hE hq hdir
      rw [← Pool.nums_agree hagree hns_lt,
        Name.rename_comp, ← Cell.rename_name, ← hagree D hD_lt,
        Name.rename_comp, ← Cell.rename_name, ← hagree R hR_lt,
        show ((p.names xs).map (Name.rename f)).map (Name.rename g') = q.names xs by
          simp only [Pool.names_agree hagree hxs_lt, List.map_map, Function.comp_def,
            Name.rename_comp]] at hcarry
      have h0 : (q.reg a).name = Y.rename g' := by
        simpa [out, outcomeBlock] using congrArg Cell.name (hblk ⟨0, by omega⟩)
      have hkeys : q.keys (Pool.slice (a + 3) w) = us.map g' :=
        keys_slice_outcomeBlock hus_len hblk
      refine Or.inl ?_
      change Direct E q.F g (q.nums ns) (q.reg D).name (q.reg R).name (q.names xs)
        (q.reg a).name (q.keys (Pool.slice (a + 3) w))
      rwa [h0, hkeys]
    · have hus_len : us.length = w := hspl.2.2.2.2.2.2.2.2.1.1
      have hu_lt : u < G.s.a := lt_trans hspl.1.lt G.hi.lt
      have hx_lt : x < G.s.a := lt_trans hspl.2.1.lt G.hi.lt
      have hU_lt : U < G.s.a := lt_trans hspl.2.2.1.lt G.hi.lt
      have hus_lt : ∀ v ∈ us, v < G.s.a := fun v hv =>
        lt_trans (hspl.2.2.2.2.2.2.2.2.2 v hv).lt hU_lt
      let Jname : Name Tag :=
        joinName (k + 1) g (p.nums ns) ((p.reg D).name.rename f) ((p.reg R).name.rename f)
          ((p.names xs).map (Name.rename f)) u
      have hJ_bef : Jname.Before G.s.a := by
        have hne : us ≠ [] := List.ne_nil_of_length_pos (by have := Inline.width_pos g; omega)
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil us hne
        exact before_mono (hspl.2.2.2.2.2.2.2.2.1.2.2 v hv Jname (by simp [Jname]))
          fun _ hr => lt_trans hr (hus_lt v hv)
      let out := outcomeBlock w ⟨i.getD 0, u, Jname⟩ ⟨0, x, .seed⟩ ⟨0, U, .seed⟩ us
      refine ⟨G, f, out, hmove, hGsz',
        outcomeBlock_before ha_pos ⟨hu_lt, hJ_bef⟩ ⟨hx_lt, Name.before_seed G.s.a⟩
          ⟨hU_lt, Name.before_seed G.s.a⟩ hus_lt, ?_⟩
      intro q g' hq hagree hblk
      have hcarry := Split.carry hE hq hspl
      have hD_eq : ((p.reg D).name.rename f).rename g' = (q.reg D).name := by
        rw [Name.rename_comp, ← Cell.rename_name, ← hagree D hD_lt]
      have hR_eq : ((p.reg R).name.rename f).rename g' = (q.reg R).name := by
        rw [Name.rename_comp, ← Cell.rename_name, ← hagree R hR_lt]
      have hxs_eq : ((p.names xs).map (Name.rename f)).map (Name.rename g') = q.names xs := by
        simp only [Pool.names_agree hagree hxs_lt, List.map_map, Function.comp_def,
          Name.rename_comp]
      have hns_eq : p.nums ns = q.nums ns := (Pool.nums_agree hagree hns_lt).symm
      rw [hns_eq, hD_eq, hR_eq, hxs_eq] at hcarry
      have h0_num : (q.reg a).num = i.getD 0 := by
        simpa [out, outcomeBlock] using congrArg Cell.num (hblk ⟨0, by omega⟩)
      have h0_key : (q.reg a).key = g' u := by
        simpa [out, outcomeBlock] using congrArg Cell.key (hblk ⟨0, by omega⟩)
      have h0_name : (q.reg a).name =
          joinName (k + 1) g (q.nums ns) (q.reg D).name (q.reg R).name (q.names xs)
            (q.reg a).key := by
        have hn := congrArg Cell.name (hblk ⟨0, by omega⟩)
        simp only [out, outcomeBlock, Cell.rename_name, Jname, joinName_rename,
          hns_eq, hD_eq, hR_eq, hxs_eq] at hn
        rwa [h0_key]
      have h1_key : (q.reg (a + 1)).key = g' x := by
        simpa [out, outcomeBlock] using congrArg Cell.key (hblk ⟨1, by omega⟩)
      have h2_key : (q.reg (a + 2)).key = g' U := by
        simpa [out, outcomeBlock] using congrArg Cell.key (hblk ⟨2, by omega⟩)
      have hkeys : q.keys (Pool.slice (a + 3) w) = us.map g' :=
        keys_slice_outcomeBlock hus_len hblk
      rw [← h0_key, ← h1_key, ← h2_key, ← hkeys] at hcarry
      cases i with
      | none => exact Or.inr (Or.inl ⟨hcarry, h0_name⟩)
      | some j =>
        have hj : (q.reg a).num = j := by simpa using h0_num
        rw [← hj] at hcarry
        exact Or.inr (Or.inr (Or.inl ⟨hcarry, h0_name⟩))
    · have hu_lt : u < G.s.a := lt_trans hraw.1.lt G.hi.lt
      have hx_lt : x < G.s.a := lt_trans hraw.2.1.lt G.hi.lt
      have hz_lt : z < G.s.a := lt_trans hraw.2.2.1.lt G.hi.lt
      let out := outcomeBlock w ⟨0, u, .seed⟩ ⟨0, x, .seed⟩ ⟨0, z, .seed⟩ []
      refine ⟨G, f, out, hmove, hGsz',
        outcomeBlock_before ha_pos ⟨hu_lt, Name.before_seed G.s.a⟩
          ⟨hx_lt, Name.before_seed G.s.a⟩ ⟨hz_lt, Name.before_seed G.s.a⟩
          (fun _ hmem => by cases hmem), ?_⟩
      intro q g' hq hagree hblk
      have hcarry := Raw.carry hq hraw
      rw [← Pool.nums_agree hagree hns_lt,
        Name.rename_comp, ← Cell.rename_name, ← hagree D hD_lt,
        Name.rename_comp, ← Cell.rename_name, ← hagree R hR_lt,
        show ((p.names xs).map (Name.rename f)).map (Name.rename g') = q.names xs by
          simp only [Pool.names_agree hagree hxs_lt, List.map_map, Function.comp_def,
            Name.rename_comp]] at hcarry
      have h0_key : (q.reg a).key = g' u := by
        simpa [out, outcomeBlock] using congrArg Cell.key (hblk ⟨0, by omega⟩)
      have h1_key : (q.reg (a + 1)).key = g' x := by
        simpa [out, outcomeBlock] using congrArg Cell.key (hblk ⟨1, by omega⟩)
      have h2_key : (q.reg (a + 2)).key = g' z := by
        simpa [out, outcomeBlock] using congrArg Cell.key (hblk ⟨2, by omega⟩)
      refine Or.inr (Or.inr (Or.inr ?_))
      change Raw E q.F g (q.nums ns) (q.reg D).name (q.reg R).name (q.names xs)
        (q.reg a).key (q.reg (a + 1)).key (q.reg (a + 2)).key
      rwa [h0_key, h1_key, h2_key]
  refine hdem.imp fun L hL => ?_
  obtain ⟨a, _, hpost⟩ := hL L.full
  rcases SSO.Limit.or.mp hpost with hdir | hrest
  · exact Or.inl ⟨a, Pool.slice (a + 3) w, hdir⟩
  · rcases SSO.Limit.or.mp hrest with hsn | hrest'
    · exact Or.inr (Or.inl ⟨a, a + 1, a + 2, a, none, Pool.slice (a + 3) w, hsn⟩)
    · rcases SSO.Limit.or.mp hrest' with hss | hraw
      · exact Or.inr (Or.inl ⟨a, a + 1, a + 2, a, some a, Pool.slice (a + 3) w, hss⟩)
      · exact Or.inr (Or.inr ⟨a, a + 1, a + 2, hraw⟩)

end TR0.Upper
