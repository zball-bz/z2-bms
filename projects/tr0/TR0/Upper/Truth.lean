import TR0.Upper.LowTruth
import TR0.Upper.BlockTruth
import TR0.Upper.Universe

/-!
# Generic truth lemma for `TR0.Upper.Pool`

- `expr_realized`: every `Z2BMS.Logic.Expr` evaluated in `Universe.model E L cl`
  at `ns.map (Universe.num L)` is realized by a numeric register matching its
  `natAlgebra` value in `L`.
- `truth_eq`, `truth_mem`: atomic truth equivalences (holding in every `SSO.Limit`
  with `Universe.Closed L`, including absent set-variable indices).
- `truth_generic`: simultaneous generic truth lemma for all gates of depth
  `≤ k + 1` and all register address lists `ns xs ks` satisfying `Fit`.
-/

set_option autoImplicit false

open Z2BMS.Logic

namespace TR0.Upper.Pool

private noncomputable def modelAlg {Tag : Type} {k : Nat} (E : Eval Tag)
    (L : SSO.Limit (Pool Tag k)) (cl : Universe.Closed L) :
    Algebra (Universe.Num L) (Universe.Real E L) :=
  algebra (Universe.model E L cl)

private theorem list_exists_rep {α β : Type} {f : α → β}
    (hf : Function.Surjective f) (ys : List β) :
    ∃ xs : List α, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y t ih =>
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨xs, rfl⟩ := ih
    exact ⟨x :: xs, rfl⟩

/-- Every arithmetic expression evaluated in `Universe.model E L cl` at
`ns.map (Universe.num L)` is represented by a numeric register whose value in `L`
agrees with its `natAlgebra` evaluation on `nums p ns`. -/
theorem expr_realized {Tag : Type} {k : Nat} (E : Eval Tag)
    (L : SSO.Limit (Pool Tag k)) (cl : Universe.Closed L)
    (e : Expr) (ns : List Nat) :
    ∃ r : Nat,
      e.read (algebra (Universe.model E L cl)) (ns.map (Universe.num L)) =
        Universe.num L r ∧
      L (fun p =>
        Universe.val p r =
          e.read (natAlgebra (fun i X => E p.F.s X i)) (nums p ns)) := by
  change ∃ r : Nat,
    e.read (modelAlg E L cl) (ns.map (Universe.num L)) = Universe.num L r ∧
    L (fun p =>
      Universe.val p r =
        e.read (natAlgebra (fun i X => E p.F.s X i)) (nums p ns))
  induction e with
  | var i =>
    cases hget : ns[i]? with
    | none =>
      obtain ⟨r, hr, hL⟩ := Universe.exists_zero_num E L cl
      refine ⟨r, ?_, ?_⟩
      · simp only [Expr.read, List.getElem?_map, hget, Option.map_none, Option.getD_none]
        exact hr
      · refine L.imp hL fun p hp => ?_
        simp only [Expr.read, nums, List.getElem?_map, hget, Option.map_none, Option.getD_none]
        exact hp
    | some j =>
      refine ⟨j, ?_, ?_⟩
      · simp only [Expr.read, List.getElem?_map, hget, Option.map_some, Option.getD_some]
      · refine SSO.Limit.all fun p => ?_
        simp only [Expr.read, nums, List.getElem?_map, hget, Option.map_some, Option.getD_some]
        rfl
  | zero =>
    obtain ⟨r, hr, hL⟩ := Universe.exists_zero_num E L cl
    exact ⟨r, hr, hL⟩
  | succ x ih =>
    obtain ⟨a, ha, hLa⟩ := ih
    obtain ⟨r, hr, hLr⟩ := Universe.exists_succ_num E L cl a
    refine ⟨r, ?_, ?_⟩
    · simp only [Expr.read, ha]
      exact hr
    · refine SSO.Limit.elim hLr hLa fun p h1 h2 => ?_
      simp only [Expr.read]
      exact h1.trans (congrArg Nat.succ h2)
  | add x y ihx ihy =>
    obtain ⟨a, ha, hLa⟩ := ihx
    obtain ⟨b, hb, hLb⟩ := ihy
    obtain ⟨r, hr, hLr⟩ := Universe.exists_add_num E L cl a b
    refine ⟨r, ?_, ?_⟩
    · simp only [Expr.read, ha, hb]
      exact hr
    · refine SSO.Limit.elim hLr (L.both hLa hLb) fun p h1 ⟨h2, h3⟩ => ?_
      simp only [Expr.read]
      exact h1.trans (congrArg₂ Nat.add h2 h3)
  | mul x y ihx ihy =>
    obtain ⟨a, ha, hLa⟩ := ihx
    obtain ⟨b, hb, hLb⟩ := ihy
    obtain ⟨r, hr, hLr⟩ := Universe.exists_mul_num E L cl a b
    refine ⟨r, ?_, ?_⟩
    · simp only [Expr.read, ha, hb]
      exact hr
    · refine SSO.Limit.elim hLr (L.both hLa hLb) fun p h1 ⟨h2, h3⟩ => ?_
      simp only [Expr.read]
      exact h1.trans (congrArg₂ Nat.mul h2 h3)

/-- Atomic equality truth equivalence in every `SSO.Limit` with `Universe.Closed L`. -/
theorem truth_eq {Tag : Type} {k : Nat} (E : Eval Tag)
    (L : SSO.Limit (Pool Tag k)) (cl : Universe.Closed L)
    (x y : Expr) (ns xs ks : List Nat) :
    L (Evidence E (.eq x y) ns xs ks) ↔
      Gate.read (.eq x y) (algebra (Universe.model E L cl))
        (ns.map (Universe.num L)) (xs.map (Universe.real E L)) := by
  change L (Evidence E (.eq x y) ns xs ks) ↔
    Gate.read (.eq x y) (modelAlg E L cl)
      (ns.map (Universe.num L)) (xs.map (Universe.real E L))
  obtain ⟨r₁, hr₁, hL₁⟩ := expr_realized E L cl x ns
  obtain ⟨r₂, hr₂, hL₂⟩ := expr_realized E L cl y ns
  change x.read (modelAlg E L cl) (ns.map (Universe.num L)) = Universe.num L r₁ at hr₁
  change y.read (modelAlg E L cl) (ns.map (Universe.num L)) = Universe.num L r₂ at hr₂
  simp only [Gate.read, hr₁, hr₂, Universe.num_eq]
  refine SSO.Limit.congr (L.imp (L.both hL₁ hL₂) fun p ⟨h1, h2⟩ => ?_)
  simp only [Evidence, holds_eq, Gate.read, h1, h2]

/-- Atomic membership truth equivalence in every `SSO.Limit` with `Universe.Closed L`,
including absent set-variable indices. -/
theorem truth_mem {Tag : Type} {k : Nat} (E : Eval Tag)
    (L : SSO.Limit (Pool Tag k)) (cl : Universe.Closed L)
    (x : Expr) (i : Nat) (ns xs ks : List Nat) :
    L (Evidence E (.mem x i) ns xs ks) ↔
      Gate.read (.mem x i) (algebra (Universe.model E L cl))
        (ns.map (Universe.num L)) (xs.map (Universe.real E L)) := by
  change L (Evidence E (.mem x i) ns xs ks) ↔
    Gate.read (.mem x i) (modelAlg E L cl)
      (ns.map (Universe.num L)) (xs.map (Universe.real E L))
  obtain ⟨r, hr, hLr⟩ := expr_realized E L cl x ns
  change x.read (modelAlg E L cl) (ns.map (Universe.num L)) = Universe.num L r at hr
  cases hget : xs[i]? with
  | none =>
    simp only [Gate.read, List.getElem?_map, hget, Option.map_none, reduceCtorEq, false_and,
      exists_false, iff_false]
    intro hL
    obtain ⟨p, hp⟩ := L.some hL
    simp only [Evidence, holds_mem, Gate.read, names, List.getElem?_map, hget,
      Option.map_none, reduceCtorEq, false_and, exists_false] at hp
  | some j =>
    have hrhs :
        Gate.read (.mem x i) (modelAlg E L cl)
          (ns.map (Universe.num L)) (xs.map (Universe.real E L)) ↔
        L (fun p => E p.F.s (p.reg j).name (Universe.val p r)) := by
      simp only [Gate.read, List.getElem?_map, hget, Option.map_some, Option.some.injEq,
        exists_eq_left', hr]
      exact Universe.member_num_real E L cl r j
    rw [hrhs]
    refine SSO.Limit.congr (L.imp hLr fun p hp => ?_)
    simp only [Evidence, holds_mem, Gate.read, names, List.getElem?_map, hget,
      Option.map_some, Option.some.injEq, exists_eq_left', hp]
    rfl

private theorem fit_cons_of_width_pos {Tag : Type} {k d w : Nat}
    {L : SSO.Limit (Pool Tag k)} {xs ks : List Nat}
    (hw : 0 < w) (hfit : L (fun p => Fit p d w xs ks)) :
    ∃ q qs, ks = q :: qs := by
  cases ks with
  | nil =>
    obtain ⟨p, hlay, _⟩ := L.some hfit
    have hlen : 0 = w := by simpa only [keys, List.map_nil, List.length_nil] using hlay.1
    omega
  | cons q qs => exact ⟨q, qs, rfl⟩

/-- Simultaneous generic truth equivalence for all gates of depth `≤ k + 1`
and all register address lists `ns xs ks` satisfying `Fit`. -/
theorem truth_generic {Tag : Type} {k : Nat} (E : Eval Tag) (hE : Persistent E) :
    (basis Tag k).Generic (fun L =>
      ∀ (cl : Universe.Closed L) (g : Gate), g.depth ≤ k + 1 →
        ∀ ns xs ks : List Nat, L (fun p => Fit p g.depth g.width xs ks) →
          (L (Evidence E g ns xs ks) ↔
            g.read (algebra (Universe.model E L cl))
              (ns.map (Universe.num L)) (xs.map (Universe.real E L)))) := by
  have hnand : (basis Tag k).Generic (fun L =>
      ∀ (g b : Gate) (ns xs qs : List Nat) (q : Nat),
        max g.depth b.depth ≤ k + 1 →
        L (fun p => Fit p (Gate.nand g b).depth (Gate.nand g b).width xs (q :: qs)) →
        (L (Evidence E (.nand g b) ns xs (q :: qs)) ↔
          ¬ (L (Evidence E g ns xs (qs.take g.width)) ∧
             L (Evidence E b ns xs (qs.drop g.width))))) :=
    SSO.Forcing.Generic.forall' fun g =>
    SSO.Forcing.Generic.forall' fun b =>
    SSO.Forcing.Generic.forall' fun ns =>
    SSO.Forcing.Generic.forall' fun xs =>
    SSO.Forcing.Generic.forall' fun qs =>
    SSO.Forcing.Generic.forall' fun q =>
      if hd : max g.depth b.depth ≤ k + 1 then
        (nand_generic E hE g b ns xs qs q hd).imp fun _ h _ => h
      else
        SSO.Forcing.Generic.every fun _ h => absurd h hd
  have hnegNum : (basis Tag k).Generic (fun L =>
      ∀ (g : Gate) (ns xs qs : List Nat) (q : Nat),
        g.depth ≤ k + 1 →
        L (fun p => Fit p (Gate.negNum g).depth (Gate.negNum g).width xs (q :: qs)) →
        (L (Evidence E (.negNum g) ns xs (q :: qs)) ↔
          ¬ ∃ i : Nat, L (Evidence E g (i :: ns) xs qs))) :=
    SSO.Forcing.Generic.forall' fun g =>
    SSO.Forcing.Generic.forall' fun ns =>
    SSO.Forcing.Generic.forall' fun xs =>
    SSO.Forcing.Generic.forall' fun qs =>
    SSO.Forcing.Generic.forall' fun q =>
      if hd : g.depth ≤ k + 1 then
        (negNum_generic E hE g ns xs qs q hd).imp fun _ h _ => h
      else
        SSO.Forcing.Generic.every fun _ h => absurd h hd
  have hnegBlock : (basis Tag k).Generic (fun L =>
      ∀ (g : Gate) (m q : Nat) (ns xs qs : List Nat),
        g.depth + 1 ≤ k + 1 →
        L (fun p => Fit p (g.depth + 1) 1 xs (q :: qs)) →
        (L (Evidence E (.negBlock m g) ns xs (q :: qs)) ↔
          ¬ ∃ (ys us : List Nat), ys.length = m ∧
            L (fun p => Fit p g.depth g.width (ys ++ xs) us) ∧
            L (Evidence E g ns (ys ++ xs) us))) :=
    SSO.Forcing.Generic.forall' fun g =>
    SSO.Forcing.Generic.forall' fun m =>
    SSO.Forcing.Generic.forall' fun q =>
    SSO.Forcing.Generic.forall' fun ns =>
    SSO.Forcing.Generic.forall' fun xs =>
    SSO.Forcing.Generic.forall' fun qs =>
      if hd : g.depth + 1 ≤ k + 1 then
        (negBlock_generic E hE g m q ns xs qs hd).imp fun _ h _ => h
      else
        SSO.Forcing.Generic.every fun _ h => absurd h hd
  have hfresh : (basis Tag k).Generic (fun L =>
      ∀ (d w : Nat) (xs : List Nat),
        d ≤ k + 1 → ∃ ks : List Nat, L (fun p => Fit p d w xs ks)) :=
    SSO.Forcing.Generic.forall' fun d =>
    SSO.Forcing.Generic.forall' fun w =>
    SSO.Forcing.Generic.forall' fun xs =>
      if hd : d ≤ k + 1 then
        (fresh (Tag := Tag) (k := k) d w xs hd).imp fun _ h _ => h
      else
        SSO.Forcing.Generic.every fun _ h => absurd h hd
  exact (hnand.both (hnegNum.both (hnegBlock.both hfresh))).imp
    fun L ⟨hn, hnn, hnb, hfr⟩ cl g => by
      change g.depth ≤ k + 1 →
        ∀ ns xs ks : List Nat, L (fun p => Fit p g.depth g.width xs ks) →
          (L (Evidence E g ns xs ks) ↔
            g.read (modelAlg E L cl)
              (ns.map (Universe.num L)) (xs.map (Universe.real E L)))
      induction g with
      | eq x y =>
        intro _ ns xs ks _
        exact truth_eq E L cl x y ns xs ks
      | mem x i =>
        intro _ ns xs ks _
        exact truth_mem E L cl x i ns xs ks
      | nand g b ihg ihb =>
        intro hd ns xs ks hfit
        obtain ⟨q, qs, rfl⟩ := fit_cons_of_width_pos (by simp [Gate.width]) hfit
        have hfl : L (fun p => Fit p g.depth g.width xs (qs.take g.width)) :=
          L.imp hfit fun _ => Fit.nand_left
        have hfr' : L (fun p => Fit p b.depth b.width xs (qs.drop g.width)) :=
          L.imp hfit fun _ => Fit.nand_right
        have hg_d : g.depth ≤ k + 1 := Nat.le_trans (Nat.le_max_left g.depth b.depth) hd
        have hb_d : b.depth ≤ k + 1 := Nat.le_trans (Nat.le_max_right g.depth b.depth) hd
        rw [hn g b ns xs qs q hd hfit]
        exact not_congr (and_congr (ihg hg_d ns xs _ hfl) (ihb hb_d ns xs _ hfr'))
      | negNum g ihg =>
        intro hd ns xs ks hfit
        obtain ⟨q, qs, rfl⟩ := fit_cons_of_width_pos (by simp [Gate.width]) hfit
        have hfc : L (fun p => Fit p g.depth g.width xs qs) :=
          L.imp hfit fun _ => Fit.negNum
        rw [hnn g ns xs qs q hd hfit]
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨i, hi⟩
          exact ⟨Universe.num L i, (ihg hd (i :: ns) xs qs hfc).mp hi⟩
        · rintro ⟨x, hx⟩
          obtain ⟨i, rfl⟩ := Universe.num_surjective L x
          exact ⟨i, (ihg hd (i :: ns) xs qs hfc).mpr hx⟩
      | negBlock m g ihg =>
        intro hd ns xs ks hfit
        obtain ⟨q, qs, rfl⟩ := fit_cons_of_width_pos (by simp [Gate.width]) hfit
        have hg_d : g.depth ≤ k + 1 := Nat.le_trans (Nat.le_succ g.depth) hd
        rw [hnb g m q ns xs qs hd hfit]
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨ys, us, hylen, hcf, hcev⟩
          refine ⟨ys.map (Universe.real E L), by simp [hylen], ?_⟩
          rw [← List.map_append]
          exact (ihg hg_d ns (ys ++ xs) us hcf).mp hcev
        · rintro ⟨Ys, hYlen, hread⟩
          obtain ⟨ys, rfl⟩ := list_exists_rep (Universe.real_surjective E L) Ys
          have hylen : ys.length = m := by simpa only [List.length_map] using hYlen
          obtain ⟨us, hcf⟩ := hfr g.depth g.width (ys ++ xs) hg_d
          rw [← List.map_append] at hread
          exact ⟨ys, us, hylen, hcf, (ihg hg_d ns (ys ++ xs) us hcf).mpr hread⟩

end TR0.Upper.Pool
