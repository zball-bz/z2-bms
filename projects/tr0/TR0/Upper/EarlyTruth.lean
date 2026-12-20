import TR0.Upper.Early
import TR0.Upper.Pack

/-!
# Generic truth equivalence for `Early` seals in `TR0.Upper.Pool`

- `Prereq p D R xs u x`: all names in `D :: R :: xs` are supported below `(reg u).key`,
  `(reg u).key < (reg x).key`, and `(reg x).key` is live at row `0`.
- `earlyP E g ns D R xs u x i p`: register-indexed `Early` seal at row `k + 1`.
- `missingP E g ns D R xs u i p`: register-indexed `Missing` gap at row `k + 1`.
- `early_generic`: generically over `Pool.basis T k`, under `Persistent E` and `Prereq`,
  `earlyP` holds in `L` iff no register `j` witnesses `E D j`, `EarlierBit R i j`, and
  `missingP ... (some j)` in `L`.
-/

set_option autoImplicit false

open Z2BMS.Logic Z2BMS.Model

namespace TR0.Upper.Pool

/-- Pool prerequisite for excluding `Earlier` via a row-`0` seal `Early` at `x`:
every name in `D :: R :: xs` is supported strictly below `(p.reg u).key`,
`(p.reg u).key < (p.reg x).key`, and `(p.reg x).key` is live at row `0`. -/
def Prereq {T : Type} {k : Nat} (p : Pool T k) (D R : Nat) (xs : List Nat) (u x : Nat) : Prop :=
  (∀ Y ∈ p.names (D :: R :: xs), Y.Before (p.reg u).key) ∧
    (p.reg u).key < (p.reg x).key ∧
    p.F.live 0 (p.reg x).key

/-- Register-indexed `Early` seal at row `k + 1`. -/
def earlyP {T : Type} {k : Nat} (E : Eval T) (g : Gate) (ns : List Nat) (D R : Nat)
    (xs : List Nat) (u x : Nat) (i : Option Nat) (p : Pool T k) : Prop :=
  Early E p.F.s (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
    (p.reg u).key (p.reg x).key (i.map (fun b => (p.reg b).num))

/-- Register-indexed `Missing` gap at row `k + 1`. -/
def missingP {T : Type} {k : Nat} (E : Eval T) (g : Gate) (ns : List Nat) (D R : Nat)
    (xs : List Nat) (u : Nat) (i : Option Nat) (p : Pool T k) : Prop :=
  Missing E p.F.s (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
    (p.reg u).key (i.map (fun b => (p.reg b).num))

private theorem optNum_agree {T : Type} {k a : Nat} {p q : Pool T k} {f : Nat → Nat}
    {i : Option Nat}
    (hreg : ∀ r, r < a → q.reg r = (p.reg r).rename f)
    (hi : ∀ b ∈ i.toList, b < a) :
    i.map (fun b => (q.reg b).num) = i.map (fun b => (p.reg b).num) := by
  cases i with
  | none => rfl
  | some b =>
    simp only [Option.map_some, hreg b (hi b (by simp)), Cell.rename_num]

/-- Settle row `0` of `(reg x).key` against `Earlier`, packing the concrete earlier
index numeral at a fresh register address on the negative branch. -/
private theorem early_decision {T : Type} {k : Nat} (E : Eval T) (hE : Persistent E)
    (g : Gate) (ns : List Nat) (D R : Nat) (xs : List Nat) (u x : Nat) (i : Option Nat) :
    (basis T k).Generic (fun L =>
      L (fun p => p.Prereq D R xs u x) →
      ∃ a : Nat,
        L (fun p =>
          earlyP E g ns D R xs u x i p ∨
          (E p.F.s (p.reg D).name (p.reg a).num ∧
            EarlierBit E p.F.s (p.reg R).name (i.map (fun b => (p.reg b).num)) (p.reg a).num ∧
            missingP E g ns D R xs u (some a) p))) := by
  let bound := listBound (i.toList ++ D :: R :: u :: x :: (ns ++ xs))
  have hdem := demand_one
    (fun p : Pool T k => p.Prereq D R xs u x)
    (fun a p =>
      earlyP E g ns D R xs u x i p ∨
      (E p.F.s (p.reg D).name (p.reg a).num ∧
        EarlierBit E p.F.s (p.reg R).name (i.map (fun b => (p.reg b).num)) (p.reg a).num ∧
        missingP E g ns D R xs u (some a) p))
    bound 1
    (by
      intro p a hcost hpre hbound
      have hi_a : ∀ b ∈ i.toList, b < a := fun b hb =>
        lt_of_lt_of_le (lt_listBound (by simp [hb])) hbound
      have hD_a : D < a := lt_of_lt_of_le (lt_listBound (by simp)) hbound
      have hR_a : R < a := lt_of_lt_of_le (lt_listBound (by simp)) hbound
      have hu_a : u < a := lt_of_lt_of_le (lt_listBound (by simp)) hbound
      have hx_a : x < a := lt_of_lt_of_le (lt_listBound (by simp)) hbound
      have hns_a : ∀ m ∈ ns, m < a := fun m hm =>
        lt_of_lt_of_le (lt_listBound (by simp [hm])) hbound
      have hxs_a : ∀ m ∈ xs, m < a := fun m hm =>
        lt_of_lt_of_le (lt_listBound (by simp [hm])) hbound
      have hx_live : p.F.live 0 (p.reg x).key := hpre.2.2
      let bad : Test := fun t f =>
        Earlier E t (k + 1) g (p.nums ns)
          ((p.reg D).name.rename f) ((p.reg R).name.rename f)
          ((p.names xs).map (Name.rename f)) (f (p.reg u).key)
          (i.map (fun b => (p.reg b).num))
      obtain ⟨G, f, hmove, hGsz, _, hres⟩ :=
        settle p.F (by omega) 0 (p.reg x).key (Nat.zero_le _) hx_live bad
      have h0_lt : 0 < G.s.a := lt_of_le_of_lt (Nat.zero_le G.w) G.hi.lt
      rcases hres with hseal | hbad
      · let out : Cell T := ⟨0, 0, .seed⟩
        have hout : out.Before G.s.a := ⟨h0_lt, Name.before_seed G.s.a⟩
        refine ⟨G, f, out, hmove, by omega, hout, ?_⟩
        intro r g' hGr hagree _
        left
        have hnums : r.nums ns = p.nums ns := nums_agree hagree hns_a
        have hD_name : (r.reg D).name = ((p.reg D).name.rename f).rename g' := by
          rw [hagree D hD_a, Cell.rename_name, ← Name.rename_comp]
        have hR_name : (r.reg R).name = ((p.reg R).name.rename f).rename g' := by
          rw [hagree R hR_a, Cell.rename_name, ← Name.rename_comp]
        have hnames_xs : r.names xs =
            ((p.names xs).map (Name.rename f)).map (Name.rename g') := by
          rw [names_agree hagree hxs_a]
          simp only [List.map_map, Function.comp_def, Name.rename_comp]
        have hu_key : (r.reg u).key = g' (f (p.reg u).key) := by
          rw [hagree u hu_a, Cell.rename_key, Function.comp_apply]
        have hx_key : (r.reg x).key = g' (f (p.reg x).key) := by
          rw [hagree x hx_a, Cell.rename_key, Function.comp_apply]
        have hi_num : i.map (fun b => (r.reg b).num) = i.map (fun b => (p.reg b).num) :=
          optNum_agree hagree hi_a
        unfold earlyP Early
        rw [hnums, hD_name, hR_name, hnames_xs, hu_key, hx_key, hi_num]
        simpa only [bad, List.map_map, Function.comp_def, Name.rename_comp] using
          hseal.carry hGr.file
      · obtain ⟨j, hD_j, hR_j, hM_j⟩ := hbad
        let out : Cell T := ⟨j, 0, .seed⟩
        have hout : out.Before G.s.a := ⟨h0_lt, Name.before_seed G.s.a⟩
        refine ⟨G, f, out, hmove, by omega, hout, ?_⟩
        intro r g' hGr hagree hrega
        right
        have hnums : r.nums ns = p.nums ns := nums_agree hagree hns_a
        have hD_name : (r.reg D).name = ((p.reg D).name.rename f).rename g' := by
          rw [hagree D hD_a, Cell.rename_name, ← Name.rename_comp]
        have hR_name : (r.reg R).name = ((p.reg R).name.rename f).rename g' := by
          rw [hagree R hR_a, Cell.rename_name, ← Name.rename_comp]
        have hnames_xs : r.names xs =
            ((p.names xs).map (Name.rename f)).map (Name.rename g') := by
          rw [names_agree hagree hxs_a]
          simp only [List.map_map, Function.comp_def, Name.rename_comp]
        have hu_key : (r.reg u).key = g' (f (p.reg u).key) := by
          rw [hagree u hu_a, Cell.rename_key, Function.comp_apply]
        have hi_num : i.map (fun b => (r.reg b).num) = i.map (fun b => (p.reg b).num) :=
          optNum_agree hagree hi_a
        have ha_num : (r.reg a).num = j := by
          rw [hrega, Cell.rename_num]
        refine ⟨?_, ?_, ?_⟩
        · rw [hD_name, ha_num]
          exact hE hGr.file ((p.reg D).name.rename f) j hD_j
        · rw [hR_name, hi_num, ha_num]
          exact hR_j.carry hE hGr.file
        · unfold missingP
          simp only [Option.map_some]
          rw [hnums, hD_name, hR_name, hnames_xs, hu_key, ha_num]
          exact hM_j.carry hGr.file)
  exact hdem.imp fun L hL hpre =>
    let ⟨a, _, ha⟩ := hL hpre
    ⟨a, ha⟩

/-- Generic truth equivalence for `Early` seals at row `k + 1` in `TR0.Upper.Pool`. -/
theorem early_generic {T : Type} {k : Nat} (E : Eval T) (hE : Persistent E) :
    (basis T k).Generic (fun L =>
      ∀ (g : Gate) (ns : List Nat) (D R : Nat) (xs : List Nat) (u x : Nat) (i : Option Nat),
        L (fun p => p.Prereq D R xs u x) →
        (L (earlyP E g ns D R xs u x i) ↔
          ¬ ∃ j : Nat,
            L (fun p => E p.F.s (p.reg D).name (p.reg j).num) ∧
            L (fun p =>
              EarlierBit E p.F.s (p.reg R).name (i.map (fun b => (p.reg b).num)) (p.reg j).num) ∧
            L (missingP E g ns D R xs u (some j)))) := by
  have hdec : (basis T k).Generic (fun L =>
      ∀ (g : Gate) (ns : List Nat) (D R : Nat) (xs : List Nat) (u x : Nat) (i : Option Nat),
        L (fun p => p.Prereq D R xs u x) →
        ∃ a : Nat,
          L (fun p =>
            earlyP E g ns D R xs u x i p ∨
            (E p.F.s (p.reg D).name (p.reg a).num ∧
              EarlierBit E p.F.s (p.reg R).name (i.map (fun b => (p.reg b).num)) (p.reg a).num ∧
              missingP E g ns D R xs u (some a) p))) :=
    SSO.Forcing.Generic.forall' fun g =>
    SSO.Forcing.Generic.forall' fun ns =>
    SSO.Forcing.Generic.forall' fun D =>
    SSO.Forcing.Generic.forall' fun R =>
    SSO.Forcing.Generic.forall' fun xs =>
    SSO.Forcing.Generic.forall' fun u =>
    SSO.Forcing.Generic.forall' fun x =>
    SSO.Forcing.Generic.forall' fun i =>
      early_decision E hE g ns D R xs u x i
  refine hdec.imp fun L hd g ns D R xs u x i hpre => ?_
  constructor
  · intro hearly ⟨j, hD, hR, hM⟩
    obtain ⟨p, hp_pre, hp_early, hp_D, hp_R, hp_M⟩ :=
      L.some (L.both hpre (L.both hearly (L.both hD (L.both hR hM))))
    have hp_bef : ∀ Y ∈ (p.reg D).name :: (p.reg R).name :: p.names xs,
        Y.Before (p.reg u).key := by
      simpa only [names, List.map_cons] using hp_pre.1
    have hp_live : p.F.s.e 0 (p.reg x).key p.F.s.a :=
      hp_pre.2.2.trans (p.F.hi.lower (Nat.zero_lt_succ (k + 1)))
    have hp_earlier : Earlier E p.F.s (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name
        (p.names xs) (p.reg u).key (i.map (fun b => (p.reg b).num)) :=
      ⟨(p.reg j).num, hp_D, hp_R, by simpa only [missingP, Option.map_some] using hp_M⟩
    exact Early.excludes hE hp_bef hp_pre.2.1 hp_live hp_early hp_earlier
  · intro hno
    obtain ⟨a, ha⟩ := hd g ns D R xs u x i hpre
    rcases SSO.Limit.or.mp ha with hearly | hwit
    · exact hearly
    · exfalso
      obtain ⟨hD, h2⟩ := SSO.Limit.and.mp hwit
      obtain ⟨hR, hM⟩ := SSO.Limit.and.mp h2
      exact hno ⟨a, hD, hR, hM⟩

end TR0.Upper.Pool
