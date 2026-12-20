import TR0.Upper.ReadMissing
import TR0.Upper.Comprehension
import TR0.Upper.Alternatives
import TR0.Theory.Exclusion

/-!
# Generic elimination of `Split` outcomes in `TR0.Upper.Pool`

- `SplitAt`: a `Split` configuration whose register `J` carries the corresponding
  `joinName`.
- `no_split_generic`: generically over `Pool.basis Tag k`, no closed limit model
  whose `(D, R)` is an `InternalWO` satisfies `SplitAt` for a gate `g` of depth
  at most `k + 1`.
-/

set_option autoImplicit false

open Z2BMS.Logic

namespace TR0.Upper

/-- A `Split` configuration at registers `(D, R, xs, u, x, U, i, us)` whose register `J`
carries the matching `joinName`. -/
def SplitAt {k : Nat} (E : Eval Tag) (g : Gate) (ns : List Nat) (D R : Nat) (xs : List Nat)
    (u x U J : Nat) (i : Option Nat) (us : List Nat) (p : Pool Tag k) : Prop :=
  Split E p.F g (p.nums ns) (p.reg D).name (p.reg R).name (p.names xs)
    (p.reg u).key (p.reg x).key (p.reg U).key (i.map (fun a => (p.reg a).num)) (p.keys us) ∧
  (p.reg J).name = joinName (k + 1) g (p.nums ns) (p.reg D).name (p.reg R).name
    (p.names xs) (p.reg u).key

/-- Generically over `Pool.basis Tag k`, no closed limit model with an internal strict
well-order `(real D, real R)` satisfies `SplitAt` for a gate of depth at most `k + 1`. -/
theorem no_split_generic {k : Nat} (r : Nat → Ordinal.{0}) :
    let E := (rules r).eval
    (Pool.basis Tag k).Generic (fun L =>
      ∀ (cl : Universe.Closed L) (g : Gate) (ns : List Nat) (D R : Nat) (xs : List Nat)
        (u x U J : Nat) (i : Option Nat) (us : List Nat),
        g.depth ≤ k + 1 →
        InternalWO (M := Universe.model E L cl) (Universe.real E L D) (Universe.real E L R) →
        L (SplitAt E g ns D R xs u x U J i us) →
        False) := by
  dsimp only
  let E := (rules r).eval
  refine ((missing_read_generic (k := k) r).both
    ((Pool.early_generic (T := Tag) (k := k) E (rules r).persistent).both
    ((pair_read_generic (k := k) r).both
      (gateCA_generic (k := k) r)))).imp ?_
  intro L ⟨hmiss, hearly, hpair, hgate⟩ cl g ns D R xs u x U J i us hgd hwo hsp
  let M := Universe.model E L cl
  have hliveU : L (fun p => p.F.live (k + 1) (p.reg u).key) :=
    L.imp hsp fun _ hp => hp.1.1
  have hliveU' : L (fun p => p.F.live (k + 1) (p.reg U).key) :=
    L.imp hsp fun _ hp => hp.1.2.2.1
  have hpre : L (fun p => p.Prereq D R xs u x) :=
    L.imp hsp fun _ hp =>
      ⟨by simpa only [Pool.names, List.map_cons] using hp.1.2.2.2.1,
       hp.1.2.2.2.2.1,
       hp.1.2.1⟩
  have hEa : L (Pool.earlyP E g ns D R xs u x i) :=
    L.imp hsp fun _ hp => hp.1.2.2.2.2.2.2.1
  have hMi : L (Pool.missingP E g ns D R xs U i) :=
    L.imp hsp fun _ hp => hp.1.2.2.2.2.2.2.2.1
  have hJ : L (fun p => (p.reg J).name =
      .app (.pairGap (k + 1) (Inline.width g) (Inline.negBit g))
        (p.nums ns) [(p.reg u).key] (p.names (D :: R :: xs))) :=
    L.imp hsp fun _ hp => by
      simpa only [joinName, Pool.names, List.map_cons] using hp.2
  have hdomJ : Pool.Domain E L (Inline.width g) U (D :: R :: xs) (Universe.real E L J) :=
    ⟨J, us, rfl, L.imp hsp fun _ hp => by
      have hel := hp.1.2.2.2.2.2.2.2.2
      rw [← hp.2] at hel
      simpa only [Pool.names, List.map_cons] using hel⟩
  have hwit : ∀ j : Z2BM4.DiagramColumns.Num M,
      Z2BM4.DiagramColumns.member (M := M) j (Universe.real E L D) →
      (∀ b, i.map (Universe.num L) = some b →
        Z2BM4.DiagramColumns.column (M := M) (Universe.real E L R) j b) →
      ∃ H : Z2BM4.DiagramColumns.Real M,
        Pool.Domain E L (Inline.width g) u (D :: R :: xs) H ∧
        Inline.Sol M g (Universe.real E L D) (Universe.real E L R)
          (ns.map (Universe.num L)) (xs.map (Universe.real E L)) H (some j) := by
    intro j hjD hji
    obtain ⟨q, rfl⟩ := Universe.num_surjective L j
    have hDq : L (fun p => E p.F.s (p.reg D).name (p.reg q).num) :=
      (Universe.member_num_real E L cl q D).mp hjD
    have hRq : L (fun p => EarlierBit E p.F.s (p.reg R).name
        (i.map (fun b => (p.reg b).num)) (p.reg q).num) :=
      (earlier_read E L cl R i q).mpr hji
    have hnotMq : ¬ L (Pool.missingP E g ns D R xs u (some q)) :=
      fun hMq => ((hearly g ns D R xs u x i hpre).mp hEa) ⟨q, hDq, hRq, hMq⟩
    have hnotnot := (not_congr (hmiss cl g ns D R xs u (some q) hgd hliveU)).mp hnotMq
    exact not_not.mp hnotnot
  have hSolJ : Inline.Sol M g (Universe.real E L D) (Universe.real E L R)
      (ns.map (Universe.num L)) (xs.map (Universe.real E L)) (Universe.real E L J)
      (i.map (Universe.num L)) :=
    Inline.exclusion_sol (hgate cl) hwo g
      (Pool.Domain E L (Inline.width g) u (D :: R :: xs))
      (i.map (Universe.num L))
      hwit
      (hpair cl g D R J u ns xs hgd hliveU hJ)
  exact ((hmiss cl g ns D R xs U i hgd hliveU').mp hMi) ⟨Universe.real E L J, hdomJ, hSolJ⟩

end TR0.Upper
