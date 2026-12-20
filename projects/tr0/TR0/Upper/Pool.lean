import TR0.Upper.Frame
import Z2BMS.Model.Names
import SmallStegert.World.Generic

/-!
# Register pools and finite block forcing for TR₀ upper bounds

- `Pool Tag k`: a level-`(k + 1)` working frame strictly below `rank (TR0.Five.cut k)`
  equipped with a register file `Nat → Cell Tag` bounded by `F.s.a`.
- `Pool.Ext m p q f`: a frame `Move` preserving the first `m` registers under renaming,
  with `refl`, `restrict`, and `comp`.
- `Pool.basis Tag k`: an `SSO.Forcing` structure on `Pool Tag k` whose large sets are
  size thresholds `n ≤ p.F.size` and whose legal predicates are persistent under `Ext m`
  for some `m`.
- `Pool.demand`: finite block registration forcing theorem adapted from `SSO.Pool.demand`
  (`.lake/packages/small_stegert/SmallStegert/World/Generic.lean`), generalized from a
  single fresh register to a block of arbitrary width (including `width = 0`), with
  width-one specialization `Pool.demand_one` and countable simultaneous version
  `Pool.demand_forall`.
-/

set_option autoImplicit false

namespace TR0.Upper

/-- A working frame strictly below `TR0.Five.cut k` with a bounded register file. -/
structure Pool (Tag : Type) (k : Nat) where
  F : Frame (k + 1)
  below : Z2BMS.Matrix.rank F.s.A < Z2BMS.Matrix.rank (TR0.Five.cut k)
  reg : Nat → Z2BMS.Model.Cell Tag
  ok : ∀ i, (reg i).Before F.s.a

namespace Pool

/-- Pool extension: a frame move preserving the first `m` registers up to renaming. -/
structure Ext {Tag : Type} {k : Nat} (m : Nat) (p q : Pool Tag k) (f : Nat → Nat) : Prop
    extends Move p.F q.F f where
  agree : ∀ i, i < m → q.reg i = (p.reg i).rename f

/-- Identity pool extension preserving the first `m` registers. -/
theorem Ext.refl {Tag : Type} {k : Nat} (m : Nat) (p : Pool Tag k) :
    Ext m p p id where
  toMove := Move.id p.F
  agree := fun _ _ => (Z2BMS.Model.Cell.rename_id _).symm

/-- Restrict a pool extension from `n` registers to `m ≤ n`. -/
theorem Ext.restrict {Tag : Type} {k : Nat} {m n : Nat} {p q : Pool Tag k} {f : Nat → Nat}
    (h : Ext n p q f) (hm : m ≤ n) : Ext m p q f where
  toMove := h.toMove
  agree := fun i hi => h.agree i (lt_of_lt_of_le hi hm)

/-- Compose two pool extensions preserving the first `m` registers. -/
theorem Ext.comp {Tag : Type} {k : Nat} {m : Nat} {p q r : Pool Tag k} {f g : Nat → Nat}
    (hpq : Ext m p q f) (hqr : Ext m q r g) : Ext m p r (g ∘ f) where
  toMove := hpq.toMove.comp hqr.toMove
  agree := fun i hi => by
    rw [hqr.agree i hi, hpq.agree i hi, Z2BMS.Model.Cell.rename_comp]

/-- The forcing basis on `Pool Tag k`: large sets are `n ≤ p.F.size` and legal predicates
are persistent under `Ext m` for some finite support `m`. -/
def basis (Tag : Type) (k : Nat) : SSO.Forcing (Pool Tag k) where
  large n p := n ≤ p.F.size
  lo hle h := Nat.le_trans hle h
  plenty n := by
    obtain ⟨F, hsz, _, hbelow⟩ := initial k n
    have ha : 0 < F.s.a := lt_of_le_of_lt (Nat.zero_le F.w) F.hi.lt
    exact ⟨{
      F := F
      below := hbelow
      reg := fun _ => ⟨0, 0, .seed⟩
      ok := fun _ => ⟨ha, Z2BMS.Model.Name.before_seed F.s.a⟩
    }, Nat.le_of_eq hsz.symm⟩
  legal P := ∃ m, ∀ p q f, Ext m p q f → P p → P q
  top := ⟨0, fun _ _ _ _ h => h⟩
  meet := by
    rintro P Q ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, fun p q f hext ⟨hp, hq⟩ => ?_⟩
    exact ⟨hm p q f (hext.restrict (Nat.le_max_left m n)) hp,
      hn p q f (hext.restrict (Nat.le_max_right m n)) hq⟩

/-- Closure of `post` under all `Ext m`-extensions. -/
def Stable {Tag : Type} {k : Nat} (m : Nat) (post : Pool Tag k → Prop) (p : Pool Tag k) : Prop :=
  ∀ q f, Ext m p q f → post q

/-- `Stable m post` is legal with support bound `m`. -/
theorem stable_legal {Tag : Type} {k : Nat} (m : Nat) (post : Pool Tag k → Prop) :
    (basis Tag k).legal (Stable m post) :=
  ⟨m, fun _ _ _ hext hp r g hr => hp r (g ∘ _) (hext.comp hr)⟩

/-- Finite block registration theorem. Adapted from `SSO.Pool.demand` in
`.lake/packages/small_stegert/SmallStegert/World/Generic.lean` to arbitrary block
width `width` (including `width = 0`). -/
theorem demand {Tag : Type} {k : Nat}
    (pre : Pool Tag k → Prop)
    (post : Nat → Pool Tag k → Prop)
    (bound width cost : Nat)
    (h : ∀ (p : Pool Tag k) (a : Nat),
      cost ≤ p.F.size → pre p → bound ≤ a →
      ∃ (G : Frame (k + 1)) (f : Nat → Nat) (out : Fin width → Z2BMS.Model.Cell Tag),
        Move p.F G f ∧
        p.F.size ≤ G.size + cost ∧
        (∀ i : Fin width, (out i).Before G.s.a) ∧
        (∀ (q : Pool Tag k) (g : Nat → Nat),
          Move G q.F g →
          (∀ i, i < a → q.reg i = (p.reg i).rename (g ∘ f)) →
          (∀ i : Fin width, q.reg (a + i.val) = (out i).rename g) →
          post a q)) :
    (basis Tag k).Generic (fun L => L pre → ∃ a, bound ≤ a ∧ L (post a)) := by
  apply SSO.Forcing.Generic.dense
  intro c
  by_cases hrich : (basis Tag k).Rich (fun p => c.test p ∧ pre p)
  · obtain ⟨m, hm⟩ := c.ok
    let a := max m bound
    have hrich' : (basis Tag k).Rich (fun p => c.test p ∧ Stable (a + width) (post a) p) := by
      intro n
      obtain ⟨p, hsz, hcp, hpre⟩ := hrich (n + cost)
      change n + cost ≤ p.F.size at hsz
      obtain ⟨G, f, out, hmove, hGsz, hout, hpost⟩ :=
        h p a (by omega) hpre (Nat.le_max_right m bound)
      let t : Pool Tag k :=
        { F := G
          below := lt_of_le_of_lt hmove.file.le p.below
          reg := fun j =>
            if hblk : a ≤ j ∧ j < a + width then
              out ⟨j - a, by omega⟩
            else
              (p.reg j).rename f
          ok := fun j => by
            split
            · exact hout _
            · exact Z2BMS.Model.Cell.before_rename hmove.file.room (p.ok j) }
      have hst : Ext a p t f :=
        { toMove := hmove
          agree := fun i hi => by
            have hnot : ¬(a ≤ i ∧ i < a + width) := by omega
            simp [t, hnot] }
      refine ⟨t, show n ≤ G.size by omega,
        hm p t f (hst.restrict (Nat.le_max_left m bound)) hcp, ?_⟩
      intro q g hq
      apply hpost q g hq.toMove
      · exact (hst.comp (hq.restrict (Nat.le_add_right a width))).agree
      · intro i
        have hlt : a + i.val < a + width := Nat.add_lt_add_left i.isLt a
        rw [hq.agree (a + i.val) hlt]
        have hblk : a ≤ a + i.val ∧ a + i.val < a + width := ⟨Nat.le_add_right a i.val, hlt⟩
        simp [t, hblk]
    let c' : (basis Tag k).Cond :=
      ⟨_, (basis Tag k).meet c.ok (stable_legal (a + width) (post a)), hrich'⟩
    refine ⟨c', fun _ hx => hx.1, fun L _ hL _ => ?_⟩
    exact ⟨a, Nat.le_max_right m bound, L.imp hL fun x hx => hx.2 x id (Ext.refl _ x)⟩
  · unfold SSO.Forcing.Rich at hrich
    push Not at hrich
    obtain ⟨n, hn⟩ := hrich
    refine ⟨c, fun _ hx => hx, fun L hbig hc hpre => ?_⟩
    obtain ⟨p, hp, hcp, hpp⟩ := L.some (L.both (hbig n) (L.both hc hpre))
    exact False.elim (hn p hp hcp hpp)

/-- Width-one specialization of `demand` for registering a single fresh cell. -/
theorem demand_one {Tag : Type} {k : Nat}
    (pre : Pool Tag k → Prop)
    (post : Nat → Pool Tag k → Prop)
    (bound cost : Nat)
    (h : ∀ (p : Pool Tag k) (a : Nat),
      cost ≤ p.F.size → pre p → bound ≤ a →
      ∃ (G : Frame (k + 1)) (f : Nat → Nat) (out : Z2BMS.Model.Cell Tag),
        Move p.F G f ∧
        p.F.size ≤ G.size + cost ∧
        out.Before G.s.a ∧
        (∀ (q : Pool Tag k) (g : Nat → Nat),
          Move G q.F g →
          (∀ i, i < a → q.reg i = (p.reg i).rename (g ∘ f)) →
          q.reg a = out.rename g →
          post a q)) :
    (basis Tag k).Generic (fun L => L pre → ∃ a, bound ≤ a ∧ L (post a)) := by
  refine demand pre post bound 1 cost ?_
  intro p a hcost hpre hbound
  obtain ⟨G, f, out, hmove, hGsz, hout, hpost⟩ := h p a hcost hpre hbound
  refine ⟨G, f, fun _ => out, hmove, hGsz, fun _ => hout, ?_⟩
  intro q g hg hagree hblk
  exact hpost q g hg hagree (by simpa using hblk ⟨0, Nat.zero_lt_one⟩)

/-- Countable simultaneous version of `demand` via `SSO.Forcing.Generic.forall'`. -/
theorem demand_forall {Tag : Type} {k : Nat} {I : Type} [Countable I]
    (pre : I → Pool Tag k → Prop)
    (post : I → Nat → Pool Tag k → Prop)
    (bound width cost : I → Nat)
    (h : ∀ (idx : I) (p : Pool Tag k) (a : Nat),
      cost idx ≤ p.F.size → pre idx p → bound idx ≤ a →
      ∃ (G : Frame (k + 1)) (f : Nat → Nat) (out : Fin (width idx) → Z2BMS.Model.Cell Tag),
        Move p.F G f ∧
        p.F.size ≤ G.size + cost idx ∧
        (∀ i : Fin (width idx), (out i).Before G.s.a) ∧
        (∀ (q : Pool Tag k) (g : Nat → Nat),
          Move G q.F g →
          (∀ i, i < a → q.reg i = (p.reg i).rename (g ∘ f)) →
          (∀ i : Fin (width idx), q.reg (a + i.val) = (out i).rename g) →
          post idx a q)) :
    (basis Tag k).Generic (fun L => ∀ idx, L (pre idx) → ∃ a, bound idx ≤ a ∧ L (post idx a)) :=
  SSO.Forcing.Generic.forall' fun idx =>
    demand (pre idx) (post idx) (bound idx) (width idx) (cost idx) (h idx)

end Pool

end TR0.Upper
