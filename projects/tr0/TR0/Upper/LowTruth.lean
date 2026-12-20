import TR0.Upper.Addresses

/-!
# Generic truth equivalence for `nand` and `negNum`

- `Fit.nand_left`, `Fit.nand_right`, `Fit.negNum`: narrow row protection via
  `Edge.lower` and restrict `Layout` to child key slices for induction.
- `nand_generic`: generic truth equivalence for `.nand g b` at depth `≤ k + 1`.
- `negNum_generic`: generic truth equivalence for `.negNum g` at depth `≤ k + 1`.
-/

set_option autoImplicit false

open Z2BMS.Matrix Z2BMS.Logic Z2BMS.Model

namespace TR0.Upper.Pool

private theorem edge_lower_le {s : Site} {r₁ r₂ u v : Nat}
    (h : r₁ ≤ r₂) (e : s.e r₂ u v) : s.e r₁ u v :=
  (Nat.lt_or_eq_of_le h).elim e.lower (fun heq => heq ▸ e)

private theorem mem_lt_foldr_max_succ {is : List Nat} {i : Nat} (hi : i ∈ is) :
    i < is.foldr max 0 + 1 := by
  have hle : i ≤ is.foldr max 0 := by
    induction is with
    | nil => cases hi
    | cons x t ih =>
      rcases List.mem_cons.mp hi with rfl | ht
      · exact Nat.le_max_left i (t.foldr max 0)
      · exact Nat.le_trans (ih ht) (Nat.le_max_right x (t.foldr max 0))
  exact Nat.lt_succ_of_le hle

private theorem layout_subset {Tag : Type} {xs : List (Name Tag)} {ks ks' : List Nat}
    {w w' : Nat} (hlay : Layout xs ks w) (hlen : ks'.length = w')
    (hsub : ks'.Sublist ks) : Layout xs ks' w' :=
  ⟨hlen, hlay.2.1.sublist hsub, fun u hu => hlay.2.2 u (hsub.subset hu)⟩

private theorem rename_names_fix {Tag : Type} {xs : List (Name Tag)} {q : Nat} {f : Nat → Nat}
    (hbefore : ∀ X ∈ xs, X.Before q) (hfix : ∀ x < q, f x = x) :
    xs.map (Name.rename f) = xs := by
  have h : xs.map (Name.rename f) = xs.map id :=
    List.map_congr_left fun X hX => by
      simpa only [Name.rename_id, id_eq] using
        Name.rename_congr_of_before (g := id) hfix (hbefore X hX)
  simpa only [List.map_id] using h

private theorem map_keys_fix {ks : List Nat} {q : Nat} {f : Nat → Nat}
    (hlt : ∀ u ∈ ks, u < q) (hfix : ∀ x < q, f x = x) :
    ks.map f = ks := by
  have h : ks.map f = ks.map id :=
    List.map_congr_left fun u hu => hfix u (hlt u hu)
  simpa only [List.map_id] using h

/-- Restrict a `.nand g b` `Fit` hypothesis to its left child `g`. -/
theorem Fit.nand_left {Tag : Type} {k : Nat} {p : Pool Tag k} {g b : Gate}
    {xs qs : List Nat} {q : Nat}
    (h : Fit p (Gate.nand g b).depth (Gate.nand g b).width xs (q :: qs)) :
    Fit p g.depth g.width xs (qs.take g.width) := by
  have hqlen : (keys p qs).length = g.width + b.width := by
    have := h.1.1
    simp only [keys, List.map_cons, List.length_cons, List.length_map, Gate.width] at this ⊢
    omega
  have hsub : (keys p (qs.take g.width)).Sublist (keys p (q :: qs)) := by
    simp only [keys, List.map_cons, List.map_take]
    exact (List.take_sublist g.width (qs.map fun i => (p.reg i).key)).trans
      (List.sublist_cons_self _ _)
  have hlen : (keys p (qs.take g.width)).length = g.width := by
    simp only [keys, List.map_take, List.length_take]
    simp only [keys] at hqlen
    omega
  refine ⟨layout_subset h.1 hlen hsub, fun u hu => ?_⟩
  exact edge_lower_le (Nat.le_max_left g.depth b.depth) (h.2 u (hsub.subset hu))

/-- Restrict a `.nand g b` `Fit` hypothesis to its right child `b`. -/
theorem Fit.nand_right {Tag : Type} {k : Nat} {p : Pool Tag k} {g b : Gate}
    {xs qs : List Nat} {q : Nat}
    (h : Fit p (Gate.nand g b).depth (Gate.nand g b).width xs (q :: qs)) :
    Fit p b.depth b.width xs (qs.drop g.width) := by
  have hqlen : (keys p qs).length = g.width + b.width := by
    have := h.1.1
    simp only [keys, List.map_cons, List.length_cons, List.length_map, Gate.width] at this ⊢
    omega
  have hsub : (keys p (qs.drop g.width)).Sublist (keys p (q :: qs)) := by
    simp only [keys, List.map_cons, List.map_drop]
    exact (List.drop_sublist g.width (qs.map fun i => (p.reg i).key)).trans
      (List.sublist_cons_self _ _)
  have hlen : (keys p (qs.drop g.width)).length = b.width := by
    simp only [keys, List.map_drop, List.length_drop]
    simp only [keys] at hqlen
    omega
  refine ⟨layout_subset h.1 hlen hsub, fun u hu => ?_⟩
  exact edge_lower_le (Nat.le_max_right g.depth b.depth) (h.2 u (hsub.subset hu))

/-- Restrict a `.negNum g` `Fit` hypothesis to its child `g`. -/
theorem Fit.negNum {Tag : Type} {k : Nat} {p : Pool Tag k} {g : Gate}
    {xs qs : List Nat} {q : Nat}
    (h : Fit p (Gate.negNum g).depth (Gate.negNum g).width xs (q :: qs)) :
    Fit p g.depth g.width xs qs := by
  have hlen : (keys p qs).length = g.width := by
    have := h.1.1
    simp only [keys, List.map_cons, List.length_cons, List.length_map, Gate.width] at this ⊢
    omega
  have hsub : (keys p qs).Sublist (keys p (q :: qs)) := by
    simp only [keys, List.map_cons]
    exact List.sublist_cons_self _ _
  refine ⟨layout_subset h.1 hlen hsub, fun u hu => h.2 u (hsub.subset hu)⟩

/-- Generic truth equivalence for `.nand g b` at depth `max g.depth b.depth ≤ k + 1`. -/
theorem nand_generic {Tag : Type} {k : Nat} (E : Eval Tag) (hE : Persistent E)
    (g b : Gate) (ns xs qs : List Nat) (q : Nat)
    (_hd : max g.depth b.depth ≤ k + 1) :
    (basis Tag k).Generic (fun L =>
      L (fun p => Fit p (Gate.nand g b).depth (Gate.nand g b).width xs (q :: qs)) →
      (L (Evidence E (.nand g b) ns xs (q :: qs)) ↔
        ¬ (L (Evidence E g ns xs (qs.take g.width)) ∧
           L (Evidence E b ns xs (qs.drop g.width))))) := by
  have hfwd :
      (basis Tag k).Generic (fun L =>
        L (fun p => Fit p (Gate.nand g b).depth (Gate.nand g b).width xs (q :: qs)) →
        L (Evidence E (.nand g b) ns xs (q :: qs)) →
        ¬ (L (Evidence E g ns xs (qs.take g.width)) ∧
           L (Evidence E b ns xs (qs.drop g.width)))) :=
    SSO.Forcing.Generic.every fun L hfit hpar ⟨h1, h2⟩ => by
      obtain ⟨p, ⟨hlay, hprot⟩, hseal, hg, hb⟩ :=
        L.some (L.both hfit (L.both hpar (L.both h1 h2)))
      have hq_mem : (p.reg q).key ∈ keys p (q :: qs) := by simp [keys]
      have hq_live0 : p.F.s.e 0 (p.reg q).key p.F.w :=
        edge_lower_le (Nat.zero_le _) (hprot _ hq_mem)
      have hlive : p.F.s.e 0 (p.reg q).key p.F.s.a :=
        hq_live0.trans (p.F.hi.lower (Nat.zero_lt_succ (k + 1)))
      have hbefore : ∀ X ∈ names p xs, X.Before (p.reg q).key :=
        hlay.2.2 (p.reg q).key hq_mem
      have hkeys_lt : ∀ u ∈ keys p qs, u < (p.reg q).key :=
        (List.pairwise_cons.mp (by simpa only [keys, List.map_cons] using hlay.2.1)).1
      have htake_lt : ∀ u ∈ (keys p qs).take g.width, u < (p.reg q).key :=
        fun u hu => hkeys_lt u (List.mem_of_mem_take hu)
      have hdrop_lt : ∀ u ∈ (keys p qs).drop g.width, u < (p.reg q).key :=
        fun u hu => hkeys_lt u (List.mem_of_mem_drop hu)
      rw [Evidence, show keys p (q :: qs) = (p.reg q).key :: keys p qs from rfl,
        holds_nand_cons] at hseal
      refine hseal.excludes hlive fun _ _ hj => ?_
      have hnames_eq := rename_names_fix hbefore hj.fix
      have htake_eq := map_keys_fix htake_lt hj.fix
      have hdrop_eq := map_keys_fix hdrop_lt hj.fix
      have hrid : (names p xs).map (Name.rename id) = names p xs := rename_names_fix hbefore fun _ _ => rfl
      refine ⟨?_, ?_⟩
      · rw [hnames_eq, htake_eq]
        simpa only [Evidence, keys, List.map_take, List.map_id, hrid] using
          hg.carry hE hj.keep
      · rw [hnames_eq, hdrop_eq]
        simpa only [Evidence, keys, List.map_drop, List.map_id, hrid] using
          hb.carry hE hj.keep
  let all := ns ++ xs ++ (q :: qs)
  let bound := all.foldr max 0 + 1
  have hrev :
      (basis Tag k).Generic (fun L =>
        L (fun p => Fit p (Gate.nand g b).depth (Gate.nand g b).width xs (q :: qs)) →
        ∃ a, bound ≤ a ∧
          L (fun p =>
            Evidence E (.nand g b) ns xs (q :: qs) p ∨
            (Evidence E g ns xs (qs.take g.width) p ∧
             Evidence E b ns xs (qs.drop g.width) p))) := by
    refine demand_one
      (fun p => Fit p (Gate.nand g b).depth (Gate.nand g b).width xs (q :: qs))
      (fun _ p =>
        Evidence E (.nand g b) ns xs (q :: qs) p ∨
        (Evidence E g ns xs (qs.take g.width) p ∧
         Evidence E b ns xs (qs.drop g.width) p))
      bound 1 ?_
    intro p a hcost hpre hbound
    have hq_live : p.F.live 0 (p.reg q).key :=
      edge_lower_le (Nat.zero_le _) (hpre.2 _ (by simp [keys]))
    let bad : Test := fun t f =>
      Holds E g t (nums p ns) ((names p xs).map (Name.rename f))
        (((keys p qs).take g.width).map f) ∧
      Holds E b t (nums p ns) ((names p xs).map (Name.rename f))
        (((keys p qs).drop g.width).map f)
    obtain ⟨G, f, hmove, hGsz, _, hres⟩ :=
      settle p.F (by omega) 0 (p.reg q).key (Nat.zero_le (k + 1)) hq_live bad
    have hzero_lt : 0 < G.s.a := lt_of_le_of_lt (Nat.zero_le G.w) G.hi.lt
    let out : Cell Tag := ⟨0, 0, .seed⟩
    have hout : out.Before G.s.a := ⟨hzero_lt, Name.before_seed G.s.a⟩
    refine ⟨G, f, out, hmove, by omega, hout, ?_⟩
    intro r h hGr hagree _
    have hns_a : ∀ i ∈ ns, i < a := fun i hi =>
      lt_of_lt_of_le (mem_lt_foldr_max_succ (by simp [all, hi])) hbound
    have hxs_a : ∀ i ∈ xs, i < a := fun i hi =>
      lt_of_lt_of_le (mem_lt_foldr_max_succ (by simp [all, hi])) hbound
    have hq_a : q < a :=
      lt_of_lt_of_le (mem_lt_foldr_max_succ (by simp [all])) hbound
    have hqs_a : ∀ i ∈ qs, i < a := fun i hi =>
      lt_of_lt_of_le (mem_lt_foldr_max_succ (by simp [all, hi])) hbound
    have hnums := nums_agree hagree hns_a
    have hnames := names_agree hagree hxs_a
    have hq_key : (r.reg q).key = h (f (p.reg q).key) := by
      rw [hagree q hq_a, Cell.rename_key, Function.comp_apply]
    have htake_keys : keys r (qs.take g.width) = ((keys p qs).take g.width).map (h ∘ f) := by
      rw [keys_agree hagree (fun i hi => hqs_a i (List.mem_of_mem_take hi))]
      simp only [keys, List.map_take, List.map_map]
    have hdrop_keys : keys r (qs.drop g.width) = ((keys p qs).drop g.width).map (h ∘ f) := by
      rw [keys_agree hagree (fun i hi => hqs_a i (List.mem_of_mem_drop hi))]
      simp only [keys, List.map_drop, List.map_map]
    rcases hres with hseal | ⟨hg, hb⟩
    · left
      have hseal' := hseal.carry hGr.file
      rw [Evidence, show keys r (q :: qs) = (r.reg q).key :: keys r qs from rfl,
        holds_nand_cons, hq_key, hnums, hnames, keys_agree hagree hqs_a]
      simpa only [bad, List.map_take, List.map_drop, List.map_map,
        Function.comp_def, Name.rename_comp] using hseal'
    · right
      constructor
      · rw [Evidence, hnums, hnames, htake_keys]
        simpa only [List.map_map, Function.comp_def, Name.rename_comp] using hg.carry hE hGr.file
      · rw [Evidence, hnums, hnames, hdrop_keys]
        simpa only [List.map_map, Function.comp_def, Name.rename_comp] using hb.carry hE hGr.file
  exact (SSO.Forcing.Generic.both hfwd hrev).imp fun L ⟨hf, hr⟩ hfit => by
    obtain ⟨_, _, hdisj⟩ := hr hfit
    have hor := SSO.Limit.or.mp hdisj
    refine ⟨hf hfit, fun hnot => ?_⟩
    exact hor.resolve_right (fun hand => hnot (SSO.Limit.and.mp hand))

/-- Generic truth equivalence for `.negNum g` at depth `g.depth ≤ k + 1`. -/
theorem negNum_generic {Tag : Type} {k : Nat} (E : Eval Tag) (hE : Persistent E)
    (g : Gate) (ns xs qs : List Nat) (q : Nat)
    (_hd : g.depth ≤ k + 1) :
    (basis Tag k).Generic (fun L =>
      L (fun p => Fit p (Gate.negNum g).depth (Gate.negNum g).width xs (q :: qs)) →
      (L (Evidence E (.negNum g) ns xs (q :: qs)) ↔
        ¬ ∃ i : Nat, L (Evidence E g (i :: ns) xs qs))) := by
  have hfwd :
      (basis Tag k).Generic (fun L =>
        L (fun p => Fit p (Gate.negNum g).depth (Gate.negNum g).width xs (q :: qs)) →
        L (Evidence E (.negNum g) ns xs (q :: qs)) →
        ¬ ∃ i : Nat, L (Evidence E g (i :: ns) xs qs)) :=
    SSO.Forcing.Generic.every fun L hfit hpar ⟨i, hi⟩ => by
      obtain ⟨p, ⟨hlay, hprot⟩, hseal, hg⟩ :=
        L.some (L.both hfit (L.both hpar hi))
      have hq_mem : (p.reg q).key ∈ keys p (q :: qs) := by simp [keys]
      have hq_live0 : p.F.s.e 0 (p.reg q).key p.F.w :=
        edge_lower_le (Nat.zero_le _) (hprot _ hq_mem)
      have hlive : p.F.s.e 0 (p.reg q).key p.F.s.a :=
        hq_live0.trans (p.F.hi.lower (Nat.zero_lt_succ (k + 1)))
      have hbefore : ∀ X ∈ names p xs, X.Before (p.reg q).key :=
        hlay.2.2 (p.reg q).key hq_mem
      have hkeys_lt : ∀ u ∈ keys p qs, u < (p.reg q).key :=
        (List.pairwise_cons.mp (by simpa only [keys, List.map_cons] using hlay.2.1)).1
      rw [Evidence, show keys p (q :: qs) = (p.reg q).key :: keys p qs from rfl,
        holds_negNum_cons] at hseal
      refine hseal.excludes hlive fun _ _ hj => ?_
      have hnames_eq := rename_names_fix hbefore hj.fix
      have hkeys_eq := map_keys_fix hkeys_lt hj.fix
      have hrid : (names p xs).map (Name.rename id) = names p xs := rename_names_fix hbefore fun _ _ => rfl
      refine ⟨(p.reg i).num, ?_⟩
      rw [hnames_eq, hkeys_eq]
      simpa only [Evidence, nums, List.map_cons, List.map_id, hrid] using
        hg.carry hE hj.keep
  let all := ns ++ xs ++ (q :: qs)
  let bound := all.foldr max 0 + 1
  have hrev :
      (basis Tag k).Generic (fun L =>
        L (fun p => Fit p (Gate.negNum g).depth (Gate.negNum g).width xs (q :: qs)) →
        ∃ a, bound ≤ a ∧
          L (fun p =>
            Evidence E (.negNum g) ns xs (q :: qs) p ∨
            Evidence E g (a :: ns) xs qs p)) := by
    refine demand_one
      (fun p => Fit p (Gate.negNum g).depth (Gate.negNum g).width xs (q :: qs))
      (fun a p =>
        Evidence E (.negNum g) ns xs (q :: qs) p ∨
        Evidence E g (a :: ns) xs qs p)
      bound 1 ?_
    intro p a hcost hpre hbound
    have hq_live : p.F.live 0 (p.reg q).key :=
      edge_lower_le (Nat.zero_le _) (hpre.2 _ (by simp [keys]))
    let bad : Test := fun t f =>
      ∃ n : Nat, Holds E g t (n :: nums p ns) ((names p xs).map (Name.rename f))
        ((keys p qs).map f)
    obtain ⟨G, f, hmove, hGsz, _, hres⟩ :=
      settle p.F (by omega) 0 (p.reg q).key (Nat.zero_le (k + 1)) hq_live bad
    have hzero_lt : 0 < G.s.a := lt_of_le_of_lt (Nat.zero_le G.w) G.hi.lt
    have hns_a : ∀ i ∈ ns, i < a := fun i hi =>
      lt_of_lt_of_le (mem_lt_foldr_max_succ (by simp [all, hi])) hbound
    have hxs_a : ∀ i ∈ xs, i < a := fun i hi =>
      lt_of_lt_of_le (mem_lt_foldr_max_succ (by simp [all, hi])) hbound
    have hq_a : q < a :=
      lt_of_lt_of_le (mem_lt_foldr_max_succ (by simp [all])) hbound
    have hqs_a : ∀ i ∈ qs, i < a := fun i hi =>
      lt_of_lt_of_le (mem_lt_foldr_max_succ (by simp [all, hi])) hbound
    rcases hres with hseal | ⟨n, hn⟩
    · let out : Cell Tag := ⟨0, 0, .seed⟩
      have hout : out.Before G.s.a := ⟨hzero_lt, Name.before_seed G.s.a⟩
      refine ⟨G, f, out, hmove, by omega, hout, ?_⟩
      intro r h hGr hagree _
      left
      have hseal' := hseal.carry hGr.file
      rw [Evidence, show keys r (q :: qs) = (r.reg q).key :: keys r qs from rfl,
        holds_negNum_cons,
        show (r.reg q).key = h (f (p.reg q).key) by
          rw [hagree q hq_a, Cell.rename_key, Function.comp_apply],
        nums_agree hagree hns_a,
        names_agree hagree hxs_a,
        keys_agree hagree hqs_a]
      simpa only [bad, List.map_map, Function.comp_def, Name.rename_comp] using hseal'
    · let out : Cell Tag := ⟨n, 0, .seed⟩
      have hout : out.Before G.s.a := ⟨hzero_lt, Name.before_seed G.s.a⟩
      refine ⟨G, f, out, hmove, by omega, hout, ?_⟩
      intro r h hGr hagree hrega
      right
      have ha_num : (r.reg a).num = n := by
        rw [hrega, Cell.rename_num]
      rw [Evidence,
        show nums r (a :: ns) = (r.reg a).num :: nums r ns from rfl,
        ha_num,
        nums_agree hagree hns_a,
        names_agree hagree hxs_a,
        keys_agree hagree hqs_a]
      simpa only [List.map_map, Function.comp_def, Name.rename_comp] using hn.carry hE hGr.file
  exact (SSO.Forcing.Generic.both hfwd hrev).imp fun L ⟨hf, hr⟩ hfit => by
    obtain ⟨a, _, hdisj⟩ := hr hfit
    have hor := SSO.Limit.or.mp hdisj
    refine ⟨hf hfit, fun hnot => ?_⟩
    exact hor.resolve_right (fun ha => hnot ⟨a, ha⟩)

end TR0.Upper.Pool
