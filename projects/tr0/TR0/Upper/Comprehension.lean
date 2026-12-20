import TR0.Upper.Rules
import TR0.Upper.Truth
import TR0.Upper.Base

/-!
# Generic comprehension and `BMSBounds.theory (k + 1)` models for TR₀ upper bounds

- `app_generic`: generically registers `.app tag (p.nums ns) (p.keys ks) (p.names xs)`
  for every `tag : Tag` and register address lists `ns`, `ks`, `xs`.
- `gateCA_generic`: establishes `GateCA (Universe.model (rules r).eval L cl) (k + 1)`
  generically for every closed limit `L` by combining `app_generic`, `Pool.truth_generic`
  for `(rules r).persistent`, and `Pool.fresh`, registering `.comp g` against the
  double negation `g.neg.neg`.
- `ca_models_generic`: derives `Theory.Models (Universe.model (rules r).eval L cl)
  (BMSBounds.theory (k + 1))` generically via `base_generic`.
-/

set_option autoImplicit false

open Z2BMS.Logic Z2BMS.Model
open YesMetaZFC.Logic FirstOrder

namespace TR0.Upper

private theorem list_exists_rep {α β : Type} {f : α → β}
    (hf : Function.Surjective f) (ys : List β) :
    ∃ xs : List α, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y t ih =>
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨xs, rfl⟩ := ih
    exact ⟨x :: xs, rfl⟩

/-- Generically, for every constructor tag `tag` and register address lists
`ns`, `ks`, `xs`, some register stores `.app tag (p.nums ns) (p.keys ks) (p.names xs)`. -/
theorem app_generic {k : Nat} :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ (tag : Tag) (ns ks xs : List Nat),
        ∃ i : Nat,
          L (fun p => (p.reg i).name = .app tag (p.nums ns) (p.keys ks) (p.names xs))) := by
  refine SSO.Forcing.Generic.forall' fun tag =>
    SSO.Forcing.Generic.forall' fun ns =>
    SSO.Forcing.Generic.forall' fun ks =>
    SSO.Forcing.Generic.forall' fun xs => ?_
  let bound : Nat := Pool.listBound (ns ++ ks ++ xs)
  have hdem :
      (Pool.basis Tag k).Generic (fun L =>
        L (fun _ => True) →
          ∃ i : Nat, bound ≤ i ∧
            L (fun p => (p.reg i).name = .app tag (p.nums ns) (p.keys ks) (p.names xs))) := by
    refine Pool.demand_one (fun _ => True)
      (fun i p => (p.reg i).name = .app tag (p.nums ns) (p.keys ks) (p.names xs))
      bound 0 ?_
    intro p a _ _ hbound
    have ha : 0 < p.F.s.a := lt_of_le_of_lt (Nat.zero_le p.F.w) p.F.hi.lt
    let out : Cell Tag := ⟨0, 0, .app tag (p.nums ns) (p.keys ks) (p.names xs)⟩
    have hout : out.Before p.F.s.a := by
      refine ⟨ha, (Name.before_app tag (p.nums ns) (p.keys ks) (p.names xs) p.F.s.a).mpr ?_⟩
      constructor
      · intro u hu
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
        exact (p.ok j).1
      · intro Y hY
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hY
        exact (p.ok j).2
    refine ⟨p.F, id, out, Move.id p.F, Nat.le_refl _, hout, ?_⟩
    intro q g _ hagree hreg
    have hns : ∀ j ∈ ns, j < a := fun j hj =>
      lt_of_lt_of_le (Pool.lt_listBound (by simp [hj])) hbound
    have hks : ∀ j ∈ ks, j < a := fun j hj =>
      lt_of_lt_of_le (Pool.lt_listBound (by simp [hj])) hbound
    have hxs : ∀ j ∈ xs, j < a := fun j hj =>
      lt_of_lt_of_le (Pool.lt_listBound (by simp [hj])) hbound
    have hagree' : ∀ j, j < a → q.reg j = (p.reg j).rename g := by
      simpa only [Function.comp_id] using hagree
    rw [hreg, Cell.rename_name, Name.rename_app,
      Pool.nums_agree hagree' hns,
      Pool.keys_agree hagree' hks,
      Pool.names_agree hagree' hxs]
  exact hdem.imp fun L hL => by
    obtain ⟨i, _, hi⟩ := hL L.full
    exact ⟨i, hi⟩

/-- Generically, every closed limit model of `(rules r).eval` satisfies `GateCA`
up to block depth `k + 1`. -/
theorem gateCA_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        GateCA (Universe.model (rules r).eval L cl) (k + 1)) := by
  have happ := app_generic (k := k)
  have htruth := Pool.truth_generic (Tag := Tag) (k := k) (rules r).eval (rules r).persistent
  have hfresh :
      (Pool.basis Tag k).Generic (fun L =>
        ∀ (d w : Nat) (xs : List Nat),
          d ≤ k + 1 → ∃ ks : List Nat, L (fun p => Pool.Fit p d w xs ks)) :=
    SSO.Forcing.Generic.forall' fun d =>
    SSO.Forcing.Generic.forall' fun w =>
    SSO.Forcing.Generic.forall' fun xs =>
      if hd : d ≤ k + 1 then
        (Pool.fresh (Tag := Tag) (k := k) d w xs hd).imp fun _ h _ => h
      else
        SSO.Forcing.Generic.every fun _ h => absurd h hd
  refine (happ.both (htruth.both hfresh)).imp fun L ⟨hA, hT, hF⟩ cl g hg Ns Xs => ?_
  obtain ⟨ns, hns⟩ := list_exists_rep (Universe.num_surjective L) Ns
  obtain ⟨xs, hxs⟩ := list_exists_rep (Universe.real_surjective (rules r).eval L) Xs
  have hgd : g.neg.neg.depth ≤ k + 1 := by simp [hg]
  obtain ⟨ks, hfit⟩ := hF g.neg.neg.depth g.neg.neg.width xs hgd
  obtain ⟨y, hy⟩ := hA (.comp g) ns ks xs
  refine ⟨Universe.real (rules r).eval L y, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := Universe.num_surjective L a
  have hev :
      L (fun p => (rules r).eval p.F.s (p.reg y).name (Universe.val p i)) ↔
        L (Pool.Evidence (rules r).eval g.neg.neg (i :: ns) xs ks) :=
    SSO.Limit.congr (L.imp hy fun p hp => by
      change (rules r).eval p.F.s (p.reg y).name (p.reg i).num ↔
        Holds (rules r).eval g.neg.neg p.F.s ((p.reg i).num :: p.nums ns) (p.names xs) (p.keys ks)
      rw [hp, rules_eval_comp])
  rw [Universe.member_num_real (rules r).eval L cl i y, hev,
    hT cl g.neg.neg hgd (i :: ns) xs ks hfit]
  have hns' : (i :: ns).map (Universe.num L) = Universe.num L i :: Ns := by
    simpa only [List.map_cons] using congrArg (List.cons (Universe.num L i)) hns
  rw [Gate.read_neg, Gate.read_neg, not_not]
  exact Iff.of_eq (congrArg₂ (g.read (algebra (Universe.model (rules r).eval L cl))) hns' hxs)

/-- Generically, every closed limit model of `(rules r).eval` models
`BMSBounds.theory (k + 1)`. -/
theorem ca_models_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    (Pool.basis Tag k).Generic (fun L =>
      ∀ cl : Universe.Closed L,
        Theory.Models (Universe.model (rules r).eval L cl) (BMSBounds.theory (k + 1))) :=
  ((gateCA_generic (k := k) r).both
    (base_generic (Tag := Tag) (k := k) (rules r).eval (rules r).persistent)).imp
    fun _ ⟨hgate, hbase⟩ cl => hbase cl (hgate cl)

end TR0.Upper
