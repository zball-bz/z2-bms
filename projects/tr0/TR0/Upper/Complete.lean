import TR0.Upper.Comprehension
import TR0.Upper.Refute
import TR0.Theory.Exclusion
import FragmentPairing

/-!
# Completeness reduction for `TR0.theory` and `TR0.UpperBound`

- `Complete M n`: every gate `g` of block depth at most `n` admits a full
  inlined recursion solution along every internal strict well-order in `M`.
- `theory_of_complete`: derives `Theory.Models M (TR0.theory n)` from
  `GateCA M n`, `Theory.Models M (BMSBounds.theory n)`, and `Complete M n`.
- `upper_of_complete`: reduces `TR0.UpperBound k` to generic `Complete` for
  closed limit models of `(rules r).eval` at depth `k + 1`.
- `direct_generic`: generically extracts `Inline.Sol ... (real Y) none` from
  `Pool.Fit` and `Pool.Evidence` for `Inline.full g`.
-/

set_option autoImplicit false

open Z2BMS.Logic
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4

namespace TR0.Upper

/-- Completeness for inlined transfinite recursion up to block depth `n`:
every gate of depth at most `n` admits a full solution along every internal
strict well-order in `M`. -/
def Complete (M : Structure.{0, 0, 0, 0} sig) (n : Nat) : Prop :=
  ∀ g : Gate, g.depth ≤ n →
    ∀ (D R : DiagramColumns.Real M) (ns : List (DiagramColumns.Num M))
      (xs : List (DiagramColumns.Real M)),
      InternalWO D R →
      ∃ H : DiagramColumns.Real M, Inline.Sol M g D R ns xs H none

private theorem theory_zero_le {n : Nat} {s : Sentence sig}
    (h : BMSBounds.theory 0 s) : BMSBounds.theory n s := by
  induction n with
  | zero => exact h
  | succ n ih => exact BMSBounds.theory_step n ih

/-- `GateCA M n`, `Theory.Models M (BMSBounds.theory n)`, and `Complete M n`
together imply `Theory.Models M (TR0.theory n)`. -/
theorem theory_of_complete {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) (hbase : Theory.Models M (BMSBounds.theory n))
    (hcomp : Complete M n) :
    Theory.Models M (TR0.theory n) := by
  rw [TR0.models_iff]
  have hbase0 : Theory.Models M (BMSBounds.theory 0) :=
    fun s hs => hbase s (theory_zero_le hs)
  refine ⟨hbase0, ?_⟩
  intro F a ha η D R hwo
  obtain ⟨g, hg, hread⟩ := Z2BMS.Logic.compile_prefix ha
  have hpair : ∀ x y z w : DiagramColumns.Num M,
      DiagramColumns.pair x y = DiagramColumns.pair z w → x = z ∧ y = w :=
    fun _ _ _ _ heq => BMSBounds.FragmentPairing.injective hbase0 heq
  obtain ⟨H, hH⟩ :=
    hcomp g hg D R (Z2BMS.Logic.numbers η) (Z2BMS.Logic.sets η) hwo
  obtain ⟨J, hJ⟩ := Inline.solution_of_full hgate hpair g hH
  refine ⟨J, hJ.1, ?_⟩
  intro j hjD
  obtain ⟨V, hV, hcol⟩ := hJ.2 j hjD
  refine ⟨V, hV, fun t => (hcol t).trans ?_⟩
  simpa only [TR0.evalOp,
    Z2BMS.Logic.numbers_pushFree_num, Z2BMS.Logic.numbers_pushFree_set,
    Z2BMS.Logic.sets_pushFree_num, Z2BMS.Logic.sets_pushFree_set] using
    hread M (((η.pushFree V).pushFree t).pushFree j)

/-- Reduces `TR0.UpperBound k` to generic `Complete` at depth `k + 1` for
closed limit models of `(rules r).eval`. -/
theorem upper_of_complete (k : Nat)
    (hcomp : ∀ r : Nat → Ordinal.{0},
      (Pool.basis Tag k).Generic (fun L =>
        ∀ cl : Universe.Closed L,
          Complete (Universe.model (rules r).eval L cl) (k + 1))) :
    TR0.UpperBound k := by
  refine upper_of_models k (fun r => (rules r).eval) rules_eval_seed ?_
  intro r
  exact ((gateCA_generic (k := k) r).both
    ((ca_models_generic (k := k) r).both (hcomp r))).imp
    fun _ ⟨hgate, hbase, hcompL⟩ cl =>
      theory_of_complete (hgate cl) (hbase cl) (hcompL cl)

private theorem edge_lower_le {s : Z2BMS.Matrix.Site} {r₁ r₂ u v : Nat}
    (h : r₁ ≤ r₂) (e : s.e r₂ u v) : s.e r₁ u v :=
  (Nat.lt_or_eq_of_le h).elim e.lower (fun heq => heq ▸ e)

private theorem fit_take_lower {k d d' w w' : Nat} {p : Pool Tag k}
    {xs ks : List Nat} (hd : d' ≤ d) (hw : w' ≤ w)
    (hfit : Pool.Fit p d w xs ks) :
    Pool.Fit p d' w' xs (ks.take w') := by
  obtain ⟨⟨hlen, hpair, hbef⟩, hprot⟩ := hfit
  have hsub : (Pool.keys p (ks.take w')).Sublist (Pool.keys p ks) := by
    simp only [Pool.keys, List.map_take]
    exact List.take_sublist w' (ks.map fun i => (p.reg i).key)
  have hlen' : (Pool.keys p (ks.take w')).length = w' := by
    simp only [Pool.keys, List.map_take, List.length_take]
    simp only [Pool.keys] at hlen
    omega
  refine ⟨⟨hlen', hpair.sublist hsub, fun q hq => hbef q (hsub.subset hq)⟩, ?_⟩
  intro u hu
  exact edge_lower_le hd (hprot u (hsub.subset hu))

/-- Generically, `Pool.Fit` at depth `k + 1` and width `Inline.width g` paired
with `Pool.Evidence` for `Inline.full g` on the first `(Inline.full g).width`
keys yields `Inline.Sol` for `g` at `Universe.real E L Y`. -/
theorem direct_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    let E := (rules r).eval
    (Pool.basis Tag k).Generic (fun L =>
      ∀ (cl : Universe.Closed L) (g : Gate) (D R Y : Nat) (ns xs ks : List Nat),
        g.depth ≤ k + 1 →
        L (fun p =>
          Pool.Fit p (k + 1) (Inline.width g) (Y :: D :: R :: xs) ks ∧
          Pool.Evidence E (Inline.full g) ns (Y :: D :: R :: xs)
            (ks.take (Inline.full g).width) p) →
        Inline.Sol (Universe.model E L cl) g
          (Universe.real E L D) (Universe.real E L R)
          (ns.map (Universe.num L)) (xs.map (Universe.real E L))
          (Universe.real E L Y) none) := by
  have htruth := Pool.truth_generic (Tag := Tag) (k := k) (rules r).eval (rules r).persistent
  refine htruth.imp fun L hT cl g D R Y ns xs ks hg hboth => ?_
  have hfg : (Inline.full g).depth ≤ k + 1 := by
    rw [Inline.depth_full]
    exact hg
  have hfit : L (fun p =>
      Pool.Fit p (Inline.full g).depth (Inline.full g).width (Y :: D :: R :: xs)
        (ks.take (Inline.full g).width)) :=
    L.imp hboth fun _ hp =>
      fit_take_lower hfg (Nat.le_of_lt (Inline.full_width_lt g)) hp.1
  have hev : L (Pool.Evidence (rules r).eval (Inline.full g) ns (Y :: D :: R :: xs)
      (ks.take (Inline.full g).width)) :=
    L.imp hboth fun _ hp => hp.2
  have hread := (hT cl (Inline.full g) hfg ns (Y :: D :: R :: xs)
    (ks.take (Inline.full g).width) hfit).mp hev
  exact (Inline.read_full g).mp hread

end TR0.Upper
