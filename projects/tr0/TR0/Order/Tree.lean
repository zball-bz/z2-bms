import TR0.Order.Tape

/-!
# Finite-word tree axioms and uniform guard

Defines the first-order tree axiom record `Tree` over a `Tape`, proves
`treeNat : Tree tapeNat` on the standard model, and packages all axioms into
the uniform arithmetic guard `treeGuard`.
-/

namespace TR0.Order

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)

/-- First-order tree axioms for a finite-word tape `t` on a model `M`. -/
structure Tree {M : Uniform.Model} (t : Tape M) : Prop where
  nil : ∀ x, t.pref t.nil x
  refl : ∀ x, t.pref x x
  trans : ∀ {x y z}, t.pref x y → t.pref y z → t.pref x z
  antisymm : ∀ {x y}, t.pref x y → t.pref y x → x = y
  chain : ∀ {x y z}, t.pref x z → t.pref y z → t.pref x y ∨ t.pref y x
  up : ∀ p a, t.pref p (t.push p a)
  strict : ∀ p a, ¬t.pref (t.push p a) p
  last : ∀ p a, t.last (t.push p a) = a
  pop : ∀ x, x ≠ t.nil → ∃ p a, x = t.push p a
  short : ∀ {x p a}, t.pref x (t.push p a) → x = t.push p a ∨ t.pref x p
  next : ∀ {p x}, t.pref p x → p ≠ x → ∃ a, t.pref (t.push p a) x
  unique : ∀ {p a b x}, t.pref (t.push p a) x → t.pref (t.push p b) x → a = b
  fork : ∀ x y, t.pref x y ∨ t.pref y x ∨
    ∃ p a b, a ≠ b ∧ t.pref (t.push p a) x ∧ t.pref (t.push p b) y
  gap : ∀ {p q x}, t.pref p q → p ≠ q → t.pref q x →
    DiagramColumns.below (t.gap q x) (t.gap p x)
  inj : ∀ {p q a b}, t.push p a = t.push q b → p = q ∧ a = b

private theorem digits_inj {x y : ℕ} (h : Word.digits x = Word.digits y) : x = y := by
  rw [← Word.code_digits x, h, Word.code_digits y]

private theorem list_chain {α : Type*} {p q z : List α}
    (hp : p <+: z) (hq : q <+: z) : p <+: q ∨ q <+: p := by
  induction p generalizing q z with
  | nil => exact Or.inl List.nil_prefix
  | cons a p ih =>
    cases q with
    | nil => exact Or.inr List.nil_prefix
    | cons b q =>
      cases z with
      | nil =>
        rcases hp with ⟨_, ht⟩
        cases ht
      | cons c z =>
        rcases hp with ⟨tp, htp⟩
        rcases hq with ⟨tq, htq⟩
        simp only [List.cons_append, List.cons.injEq] at htp htq
        rcases htp with ⟨hac, htp⟩
        rcases htq with ⟨hbc, htq⟩
        subst hac
        subst hbc
        rcases ih ⟨tp, htp⟩ ⟨tq, htq⟩ with h | h
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

private theorem list_short {α : Type*} {x p : List α} {a : α}
    (h : x <+: p ++ [a]) : x = p ++ [a] ∨ x <+: p := by
  rcases h with ⟨t, ht⟩
  cases t with
  | nil =>
    left
    simpa using ht
  | cons b t' =>
    right
    have hlen : x.length ≤ p.length := by
      have := congrArg List.length ht
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    have htake : x = (p ++ [a]).take x.length := by
      rw [← ht, List.take_left]
    rw [List.take_append_of_le_length hlen] at htake
    refine ⟨p.drop x.length, ?_⟩
    conv_lhs => arg 1; rw [htake]
    exact List.take_append_drop x.length p

private theorem list_fork {α : Type*} (x y : List α) :
    x <+: y ∨ y <+: x ∨ ∃ p a b, a ≠ b ∧ p ++ [a] <+: x ∧ p ++ [b] <+: y := by
  induction x generalizing y with
  | nil => exact Or.inl List.nil_prefix
  | cons a x ih =>
    cases y with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons b y =>
      by_cases hab : a = b
      · subst hab
        rcases ih y with h | h | ⟨p, c, d, hcd, hx, hy⟩
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        · refine Or.inr (Or.inr ⟨a :: p, c, d, hcd, ?_, ?_⟩)
          · simpa only [List.cons_append] using List.cons_prefix_cons.mpr ⟨rfl, hx⟩
          · simpa only [List.cons_append] using List.cons_prefix_cons.mpr ⟨rfl, hy⟩
      · exact Or.inr (Or.inr ⟨[], a, b, hab, ⟨x, rfl⟩, ⟨y, rfl⟩⟩)

/-- The concrete finite-word tape `tapeNat` satisfies the tree axioms. -/
theorem treeNat : Tree tapeNat where
  nil x := by
    change List.IsPrefix (Word.digits (Encodable.encode ([] : List ℕ))) (Word.digits x)
    rw [Word.digits_code]
    exact List.nil_prefix
  refl x := List.prefix_refl (Word.digits x)
  trans h1 h2 := h1.trans h2
  antisymm h1 h2 := digits_inj (h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le))
  chain h1 h2 := list_chain h1 h2
  up p a := by
    change List.IsPrefix (Word.digits p) (Word.digits (Encodable.encode (Word.digits p ++ [a])))
    rw [Word.digits_code]
    exact ⟨[a], rfl⟩
  strict p a h := by
    change List.IsPrefix (Word.digits (Encodable.encode (Word.digits p ++ [a]))) (Word.digits p) at h
    rw [Word.digits_code] at h
    have hlen := h.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  last p a := by
    change (Word.digits (Encodable.encode (Word.digits p ++ [a]))).getLast?.getD 0 = a
    simp
  pop x hx := by
    rcases (Word.digits x).eq_nil_or_concat with h | ⟨p, a, h⟩
    · exfalso
      apply hx
      apply digits_inj
      change Word.digits x = Word.digits (Encodable.encode ([] : List ℕ))
      rw [Word.digits_code]
      exact h
    · refine ⟨Encodable.encode p, a, ?_⟩
      apply digits_inj
      simpa [tapeNat, List.concat_eq_append] using h
  short {x p a} h := by
    change List.IsPrefix (Word.digits x) (Word.digits (Encodable.encode (Word.digits p ++ [a]))) at h
    rw [Word.digits_code] at h
    rcases list_short h with heq | hpre
    · left
      apply digits_inj
      simpa [tapeNat] using heq
    · exact Or.inr hpre
  next {p x} h hne := by
    rcases h with ⟨t, ht⟩
    cases t with
    | nil =>
      exfalso
      apply hne
      apply digits_inj
      simpa using ht
    | cons a t' =>
      refine ⟨a, ?_⟩
      change List.IsPrefix (Word.digits (Encodable.encode (Word.digits p ++ [a]))) (Word.digits x)
      rw [Word.digits_code]
      exact ⟨t', by simpa [List.append_assoc] using ht⟩
  unique {p a b x} h1 h2 := by
    change List.IsPrefix (Word.digits (Encodable.encode (Word.digits p ++ [a]))) (Word.digits x) at h1
    change List.IsPrefix (Word.digits (Encodable.encode (Word.digits p ++ [b]))) (Word.digits x) at h2
    rw [Word.digits_code] at h1 h2
    rcases h1 with ⟨t1, ht1⟩
    rcases h2 with ⟨t2, ht2⟩
    have heq : Word.digits p ++ (a :: t1) = Word.digits p ++ (b :: t2) := by
      simpa [List.append_assoc] using ht1.trans ht2.symm
    have hcons := List.append_cancel_left heq
    exact (List.cons.inj hcons).1
  fork x y := by
    rcases list_fork (Word.digits x) (Word.digits y) with h | h | ⟨p, a, b, hab, hx, hy⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨Encodable.encode p, a, b, hab, ?_, ?_⟩)
      · change List.IsPrefix (Word.digits (Encodable.encode (Word.digits (Encodable.encode p) ++ [a]))) (Word.digits x)
        simpa using hx
      · change List.IsPrefix (Word.digits (Encodable.encode (Word.digits (Encodable.encode p) ++ [b]))) (Word.digits y)
        simpa using hy
  gap {p q x} hpq hne hqx := by
    apply (StandardCertificateTrace.below_iff ..).mpr
    have hle1 : (Word.digits p).length ≤ (Word.digits q).length := hpq.length_le
    have hle2 : (Word.digits q).length ≤ (Word.digits x).length := hqx.length_le
    have hneq : (Word.digits p).length ≠ (Word.digits q).length := fun hlen =>
      hne (digits_inj (hpq.eq_of_length hlen))
    change (Word.digits x).length - (Word.digits q).length <
      (Word.digits x).length - (Word.digits p).length
    omega
  inj h := by
    have hd := congrArg Word.digits h
    simp only [tapeNat, Word.digits_code] at hd
    have hrev := congrArg List.reverse hd
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hrev
    refine ⟨digits_inj ?_, hrev.1⟩
    simpa using congrArg List.reverse hrev.2

section Guard

open BMSBounds.Forest.Uniform

local macro "tape_num" e:ident : tactic => `(tactic|
  repeat' with_reducible (first
    | apply Effective.nil $e
    | apply Effective.push $e
    | apply Effective.pref $e
    | apply Effective.gap $e
    | apply Effective.cat $e
    | apply Effective.last $e
    | num_atom))

/-- Uniform arithmetic guard certifying the tree axioms for any effective tape
family matching `tapeNat` on `fullModel`. -/
theorem treeGuard {T : Family} (e : Effective T) (std : T fullModel = tapeNat) :
    Guard (fun M => Tree (T M)) := by
  have u : Tree (T fullModel) := std.symm ▸ treeNat
  have t0 := Guard.ofTrue (fun M => @Tree.mk M (T M))
  have t1 := t0.use (by tape_num e) u.nil
  have t2 := t1.use (by tape_num e) u.refl
  have t3 := t2.use (by tape_num e) u.trans
  have t4 := t3.use (by tape_num e) u.antisymm
  have t5 := t4.use (by tape_num e) u.chain
  have t6 := t5.use (by tape_num e) u.up
  have t7 := t6.use (by tape_num e) u.strict
  have t8 := t7.use (by tape_num e) u.last
  have t9 := t8.use (by tape_num e) u.pop
  have t10 := t9.use (by tape_num e) u.short
  have t11 := t10.use (by tape_num e) u.next
  have t12 := t11.use (by tape_num e) u.unique
  have t13 := t12.use (by tape_num e) u.fork
  have t14 := t13.use (by tape_num e) u.gap
  have t15 := t14.use (by tape_num e) u.inj
  exact t15

end Guard

end TR0.Order
