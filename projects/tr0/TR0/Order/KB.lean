import TR0.Order.Tree
import TR0.Order.Internal

/-!
# Kleene-Brouwer ordering on internal trees

Defines the Kleene-Brouwer relation `KB t` on a `Tape M`, proves it is a strict
linear order whenever `Tree t` holds (`kb_linear`), proves it is coded in `M`
whenever `[Readable t]` holds (`kb_coded`), defines the local well-ordering
predicate `Good t S p`, proves `Good t S` is present whenever `S` is
(`present_good`), and proves the inductive step `good_of_children`.
-/

namespace TR0.Order

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member below zero)
open BMSBounds.ColumnDescent (Bits bits Present Context)

variable {M : Structure.{0, 0, 0, 0} sig}

/-- Kleene-Brouwer order on an internal tape `t`: proper extensions precede
their prefixes, and diverging branches are ordered by `below` at the first
differing letter. Written with explicit `push` witnesses for arithmeticity. -/
def KB (t : Tape M) (x y : Num M) : Prop :=
  (t.pref y x ∧ y ≠ x) ∨
    ∃ p a b u v, t.push p a = u ∧ t.push p b = v ∧ t.pref u x ∧ t.pref v y ∧ below a b

/-- Direct `push` characterization of `KB`. -/
theorem kb_iff {t : Tape M} {x y : Num M} :
    KB t x y ↔
      (t.pref y x ∧ y ≠ x) ∨
        ∃ p a b, t.pref (t.push p a) x ∧ t.pref (t.push p b) y ∧ below a b := by
  constructor
  · rintro (h | ⟨p, a, b, u, v, rfl, rfl, hx, hy, hab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, a, b, hx, hy, hab⟩
  · rintro (h | ⟨p, a, b, hx, hy, hab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, a, b, t.push p a, t.push p b, rfl, rfl, hx, hy, hab⟩

/-- Helper for `KB`-transitivity when both steps are forks and `p` is a prefix of `q`. -/
private theorem kb_fork_trans {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} (tr : Tree t) {p q a b c d x y z : Num M}
    (hpq : t.pref p q)
    (hx : t.pref (t.push p a) x) (hy1 : t.pref (t.push p b) y) (hab : below a b)
    (hy2 : t.pref (t.push q c) y) (hz : t.pref (t.push q d) z) (hcd : below c d) :
    KB t x z := by
  by_cases h : p = q
  · subst h
    have hbc : b = c := tr.unique hy1 hy2
    subst hbc
    exact kb_iff.mpr (Or.inr ⟨p, a, d, hx, hz, (natWO hm).toLinear.trans trivial trivial trivial hab hcd⟩)
  · obtain ⟨e, hpe⟩ := tr.next hpq h
    have he_y : t.pref (t.push p e) y := tr.trans hpe (tr.trans (tr.up q c) hy2)
    have heb : e = b := tr.unique he_y hy1
    subst e
    have hpb_z : t.pref (t.push p b) z := tr.trans hpe (tr.trans (tr.up q d) hz)
    exact kb_iff.mpr (Or.inr ⟨p, a, b, hx, hpb_z, hab⟩)

/-- `KB t` is a strict linear order on any domain `D` whenever `Tree t` holds. -/
theorem kb_linear {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} (tr : Tree t) (D : Bits M) : Linear D (KB t) := by
  have nlin := (natWO hm).toLinear
  refine ⟨?_, ?_, ?_⟩
  · intro x _ hxx
    rcases kb_iff.mp hxx with ⟨_, hne⟩ | ⟨p, a, b, hx1, hx2, hab⟩
    · exact hne rfl
    · have := tr.unique hx1 hx2
      subst this
      exact nlin.irr trivial hab
  · intro x y z _ _ _ hxy hyz
    rcases kb_iff.mp hxy with ⟨hyx, hne_yx⟩ | ⟨p, a, b, hx, hy1, hab⟩
    · rcases kb_iff.mp hyz with ⟨hzy, _⟩ | ⟨q, c, d, hy2, hz, hcd⟩
      · refine kb_iff.mpr (Or.inl ⟨tr.trans hzy hyx, ?_⟩)
        intro hzx
        subst hzx
        exact hne_yx (tr.antisymm hyx hzy)
      · exact kb_iff.mpr (Or.inr ⟨q, c, d, tr.trans hy2 hyx, hz, hcd⟩)
    · rcases kb_iff.mp hyz with ⟨hzy, _⟩ | ⟨q, c, d, hy2, hz, hcd⟩
      · rcases tr.chain hy1 hzy with hpb_z | hz_pb
        · exact kb_iff.mpr (Or.inr ⟨p, a, b, hx, hpb_z, hab⟩)
        · rcases tr.short hz_pb with rfl | hz_p
          · exact kb_iff.mpr (Or.inr ⟨p, a, b, hx, tr.refl _, hab⟩)
          · refine kb_iff.mpr (Or.inl ⟨tr.trans hz_p (tr.trans (tr.up p a) hx), ?_⟩)
            intro hzx
            subst hzx
            exact tr.strict p a (tr.trans hx hz_p)
      · have hp_y : t.pref p y := tr.trans (tr.up p b) hy1
        have hq_y : t.pref q y := tr.trans (tr.up q c) hy2
        rcases tr.chain hp_y hq_y with hpq | hqp
        · exact kb_fork_trans hm tr hpq hx hy1 hab hy2 hz hcd
        · by_cases h : q = p
          · subst h
            have hbc : b = c := tr.unique hy1 hy2
            subst hbc
            exact kb_iff.mpr (Or.inr ⟨q, a, d, hx, hz, nlin.trans trivial trivial trivial hab hcd⟩)
          · obtain ⟨e, hqe⟩ := tr.next hqp h
            have he_y : t.pref (t.push q e) y := tr.trans hqe hp_y
            have hec : e = c := tr.unique he_y hy2
            subst e
            have hqc_x : t.pref (t.push q c) x := tr.trans hqe (tr.trans (tr.up p a) hx)
            exact kb_iff.mpr (Or.inr ⟨q, c, d, hqc_x, hz, hcd⟩)
  · intro x y _ _
    rcases tr.fork x y with hxy | hyx | ⟨p, a, b, hab_ne, hx, hy⟩
    · by_cases h : x = y
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (kb_iff.mpr (Or.inl ⟨hxy, h⟩)))
    · by_cases h : y = x
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl (kb_iff.mpr (Or.inl ⟨hyx, h⟩))
    · rcases nlin.cmp (x := a) (y := b) trivial trivial with hab | rfl | hba
      · exact Or.inl (kb_iff.mpr (Or.inr ⟨p, a, b, hx, hy, hab⟩))
      · exact absurd rfl hab_ne
      · exact Or.inr (Or.inr (kb_iff.mpr (Or.inr ⟨p, b, a, hy, hx, hba⟩)))

/-- Arithmeticity of `KB t` on terms in any context when `[Readable t]` holds. -/
private theorem kb_ar {t : Tape M} [Readable t] {C : Context M}
    {fx fy : C.D → Num M} (hx : C.Tm fx) (hy : C.Tm fy) :
    C.Ar (fun v => KB t (fx v) (fy v)) := by
  have h1 : C.Ar (fun v => t.pref (fy v) (fx v) ∧ fy v ≠ fx v) :=
    (Readable.pref hy hx).and (Context.Ar.eq hy hx).neg
  have tp : C.more.more.more.more.more.Tm (fun v => v.1.1.1.1.2) :=
    (Context.Tm.last C).wk.wk.wk.wk
  have ta : C.more.more.more.more.more.Tm (fun v => v.1.1.1.2) :=
    (Context.Tm.last C.more).wk.wk.wk
  have tb : C.more.more.more.more.more.Tm (fun v => v.1.1.2) :=
    (Context.Tm.last C.more.more).wk.wk
  have tu : C.more.more.more.more.more.Tm (fun v => v.1.2) :=
    (Context.Tm.last C.more.more.more).wk
  have tv : C.more.more.more.more.more.Tm (fun v => v.2) :=
    Context.Tm.last C.more.more.more.more
  have hx' : C.more.more.more.more.more.Tm (fun v => fx v.1.1.1.1.1) :=
    hx.wk.wk.wk.wk.wk
  have hy' : C.more.more.more.more.more.Tm (fun v => fy v.1.1.1.1.1) :=
    hy.wk.wk.wk.wk.wk
  have hbody :=
    (Readable.push (t := t) tp ta tu).and
      ((Readable.push (t := t) tp tb tv).and
        ((Readable.pref (t := t) tu hx').and
          ((Readable.pref (t := t) tv hy').and (Context.Ar.below ta tb))))
  exact h1.or hbody.ex.ex.ex.ex.ex

/-- `KB t` is coded as a set in `M` whenever `[Readable t]` holds. -/
theorem kb_coded {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    (t : Tape M) [Readable t] : Coded (KB t) := by
  let C : Context M := ⟨Unit, [], [], fun _ => Env.empty⟩
  exact coded_of_ar hm () (KB t)
    (kb_ar (Context.Tm.last C.more).wk (Context.Tm.last C.more.more))

/-- Every nonempty intersection of `S` with the subtree rooted at `p` has a
`KB t`-least element. -/
def Good (t : Tape M) (S : Bits M) (p : Num M) : Prop :=
  (∃ x, t.pref p x ∧ S x) →
    ∃ x, t.pref p x ∧ S x ∧ ∀ y, t.pref p y → KB t y x → ¬ S y

/-- `Good t S` is present whenever `[Readable t]` and `Present S`. -/
theorem present_good {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    (t : Tape M) [Readable t] {S : Bits M} (s : Present S) :
    Present (Good t S) := by
  obtain ⟨sR, rfl⟩ := s
  obtain ⟨U, ⟨uR, rfl⟩, hU⟩ := kb_coded hm t
  obtain ⟨C, ⟨w⟩, hS, hUV, _⟩ :=
    Context.parameters sR uR (zero M) (zero M) (zero M) (zero M)
  have tp : C.more.Tm (fun v => v.2) := Context.Tm.last C
  have tx1 : C.more.more.Tm (fun v => v.2) := Context.Tm.last C.more
  have hant : C.more.Ar (fun v => ∃ x, t.pref v.2 x ∧ bits sR x) :=
    ((Readable.pref tp.wk tx1).and (hS.wk.wk.atTm tx1)).ex
  have tp2 : C.more.more.more.Tm (fun v => v.1.1.2) := tp.wk.wk
  have tx2 : C.more.more.more.Tm (fun v => v.1.2) := tx1.wk
  have ty2 : C.more.more.more.Tm (fun v => v.2) := Context.Tm.last C.more.more
  have hkb : C.more.more.more.Ar (fun v => KB t v.2 v.1.2) :=
    (hUV.wk.wk.wk.atTm (ty2.pair tx2)).congr (fun _ => hU _ _)
  have hmin : C.more.more.Ar (fun v => ∀ y, t.pref v.1.2 y → KB t y v.2 → ¬ bits sR y) :=
    ((Readable.pref tp2 ty2).imp (hkb.imp (hS.wk.wk.wk.atTm ty2).neg)).all
  have hcon : C.more.Ar (fun v =>
      ∃ x, t.pref v.2 x ∧ bits sR x ∧ ∀ y, t.pref v.2 y → KB t y x → ¬ bits sR y) :=
    ((Readable.pref tp.wk tx1).and ((hS.wk.wk.atTm tx1).and hmin)).ex
  obtain ⟨G, hG⟩ := Context.line hm w (Good t (bits sR)) (hant.imp hcon)
  exact ⟨G, funext fun i => propext (hG i)⟩

/-- If every immediate child subtree of `p` is `Good t S`, then `p` is `Good t S`. -/
theorem good_of_children {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} [Readable t] (tr : Tree t) {S : Bits M} (s : Present S) {p : Num M}
    (h : ∀ a, Good t S (t.push p a)) : Good t S p := by
  intro hex
  have hlin := kb_linear hm tr (fun _ => True)
  let P : Bits M := fun a => ∃ x, t.pref (t.push p a) x ∧ S x
  have hP : Present P := by
    obtain ⟨sR, rfl⟩ := s
    obtain ⟨C, ⟨w⟩, hS, _, hp, _⟩ :=
      Context.parameters sR sR p (zero M) (zero M) (zero M)
    have ta : C.more.more.more.Tm (fun v => v.1.1.2) := (Context.Tm.last C).wk.wk
    have tx : C.more.more.more.Tm (fun v => v.1.2) := (Context.Tm.last C.more).wk
    have tu : C.more.more.more.Tm (fun v => v.2) := Context.Tm.last C.more.more
    have hp' : C.more.more.more.Tm (fun _ => p) := hp.wk.wk.wk
    have hbody :=
      (Readable.push (t := t) hp' ta tu).and ((Readable.pref (t := t) tu tx).and (hS.wk.wk.wk.atTm tx))
    have har0 : C.more.Ar (fun v => ∃ x u, t.push p v.2 = u ∧ t.pref u x ∧ bits sR x) :=
      hbody.ex.ex
    have har : C.more.Ar (fun v => P v.2) :=
      har0.congr fun v => by
        constructor
        · rintro ⟨x, u, rfl, hux, hxS⟩
          exact ⟨x, hux, hxS⟩
        · rintro ⟨x, hax, hxS⟩
          exact ⟨x, t.push p v.2, rfl, hax, hxS⟩
    obtain ⟨R, hR⟩ := Context.line hm w P har
    exact ⟨R, funext fun a => propext (hR a)⟩
  by_cases hchild : ∃ a, P a
  · obtain ⟨a0, _, ha0, hmin_a⟩ :=
      (natWO hm).least hP (by obtain ⟨a, ha⟩ := hchild; exact ⟨a, trivial, ha⟩)
    obtain ⟨x0, hx0_sub, hx0S, hx0_min⟩ := h a0 ha0
    refine ⟨x0, tr.trans (tr.up p a0) hx0_sub, hx0S, fun y hpy hyx hyS => ?_⟩
    by_cases hpy_eq : p = y
    · subst hpy_eq
      have hpx0_ne : p ≠ x0 := fun heq => tr.strict p a0 (heq ▸ hx0_sub)
      have hx0p : KB t x0 p := kb_iff.mpr (Or.inl ⟨tr.trans (tr.up p a0) hx0_sub, hpx0_ne⟩)
      exact hlin.asymm trivial trivial hx0p hyx
    · obtain ⟨b, hpb_y⟩ := tr.next hpy hpy_eq
      rcases (natWO hm).toLinear.cmp (x := b) (y := a0) trivial trivial with hba | rfl | hab
      · exact hmin_a b trivial hba ⟨y, hpb_y, hyS⟩
      · exact hx0_min y hpb_y hyx hyS
      · have hx0y : KB t x0 y := kb_iff.mpr (Or.inr ⟨p, a0, b, hx0_sub, hpb_y, hab⟩)
        exact hlin.asymm trivial trivial hx0y hyx
  · obtain ⟨x0, hx0p, hx0S⟩ := hex
    have hx0_eq : p = x0 := by
      by_contra hne
      obtain ⟨a, hpa⟩ := tr.next hx0p hne
      exact hchild ⟨a, x0, hpa, hx0S⟩
    subst hx0_eq
    refine ⟨p, tr.refl p, hx0S, fun y hpy hyx hyS => ?_⟩
    have hpy_ne : p ≠ y := fun heq => hlin.irr trivial (heq ▸ hyx)
    obtain ⟨a, hpa⟩ := tr.next hpy hpy_ne
    exact hchild ⟨a, y, hpa, hyS⟩

end TR0.Order
