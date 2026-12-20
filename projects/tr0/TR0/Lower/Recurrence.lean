import TR0.Lower.Tips
import TR0.Lower.Boost

/-!
# Recurrence equations for nested-branch expansion

Defines `inner` and the first-order interface `Recurrence` capturing append
nonemptiness, node-join associativity, base/validity laws, and the `x`, `z`,
and `unit` successor recurrences for `N.run`. Proves `recurrenceNat` on
`sharpGround`, `gearNat h`, and `nestNat h`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below zero succ)
open BMSBounds.Forest
open StandardCertificateTrace (below_iff)
open Encodable (encode)

/-- Inner recursive node appearing in the `x` and `z` branch recurrences. -/
def inner {M : Uniform.Model} (D : Ops M) (N : Nest M)
    (B d l f m : Num M) : Num M :=
  D.node (succ d) (N.tall d f)
    (N.run (D.move (N.ins d) B) (succ d) (succ l) (N.tall (succ d) (N.tall d f)) m)

/-- First-order recurrence laws for a forest algebra `D`, gear `J`, and
nested-branch code `N` at header height `h`.

In `valid`, the extra hypothesis `B ≠ D.nil ∨ l = succ d` is required because
when `B` is empty and `m ≥ 1`, the first grafted root has depth `l`, which is
valid at `succ d` only when `l = succ d`. -/
structure Recurrence {M : Uniform.Model} (D : Ops M) (J : Gear M) (N : Nest M)
    (h : Nat) : Prop where
  jne : ∀ f g, g ≠ D.nil → D.join f g ≠ D.nil
  node_join : ∀ d e f g, D.join (D.node d e f) g = D.node d e (D.join f g)
  zero : ∀ B d l a, N.run B d l a (zero M) = B
  valid : ∀ B d l a m, D.valid (succ d) B → below d l → (B ≠ D.nil ∨ l = succ d) →
    D.valid (succ d) (N.run B d l a m)
  x : ∀ B d f m, D.valid (succ d) B → Scoped D h d f →
    N.run B d (succ d) (N.tall d f) (succ m) =
      D.join B (inner D N B d (succ d) f m)
  z : ∀ B d f m, D.valid (succ d) B → Scoped D h d f →
    N.run B d (succ (succ d)) (N.tall d f) (succ m) =
      D.join B (J.boost (succ d) (succ (succ d)) (inner D N B d (succ (succ d)) f m))
  unit : ∀ B d f m, D.valid (succ d) B → Scoped D h d f →
    N.run B d (succ (succ (succ d))) f (succ m) =
      D.join B (J.boost d (succ (succ (succ d)))
        (D.node d f (N.run B d (succ (succ (succ d))) f m)))

private theorem raiseText_eq_shift_insert {d l : Nat} {w : Word.Text}
    (hw : Word.high (d + 1) w) :
    raiseText d l w = Word.shift (Word.insert d l) w := by
  induction w with
  | nil => simp only [raiseText, Word.shift, List.map_nil]
  | cons x w ih =>
    have ⟨hd, hrest⟩ := Word.high_cons.mp hw
    have hfst : l + (x.1 - d) = Word.idx (Word.insert d l) x.1 := by
      rw [Word.idx_insert, if_neg (by omega)]
      omega
    simp only [raiseText, Word.shift, Word.act, List.map_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨hfst, trivial⟩, ih hrest⟩

private theorem rename_insert_barCode (h d l : Nat) :
    Word.rename (Word.insert d l) (barCode h d) = barCode h l := by
  unfold Word.rename barCode
  rw [Word.digits_code, List.map_replicate, Word.idx_insert, if_neg (Nat.lt_irrefl _)]
  simp

private theorem mix_mix_bar (h d e f : Nat) :
    Word.mix h (Word.mix h f (barCode h d)) (barCode h e) = Word.mix h f (barCode h e) := by
  have hlen : ((Word.digits (barCode h d)).take h).length = h := by
    simp only [barCode, Word.digits_code, List.length_take, List.length_replicate]
    omega
  unfold Word.mix
  rw [Word.digits_code, List.drop_append]
  have hdrop : ((Word.digits (barCode h d)).take h).drop h = [] :=
    List.drop_eq_nil_of_le hlen.le
  rw [hdrop, hlen, Nat.sub_self, List.nil_append, List.drop_zero]

private theorem scoped_tall {h d f : Nat} (sc : Scoped sharpGround h d f) :
    Scoped sharpGround h (d + 1) ((nestNat h).tall d f) := by
  intro k i he
  obtain ⟨hk, rfl⟩ := (tipsNat h).tall d f sc k i he
  exact ⟨hk, (below_iff ..).mpr (Nat.lt_succ_self _)⟩

private theorem rename_tall (h d l f : Nat) (sc : Scoped sharpGround h d f) :
    Word.rename (Word.insert d l) ((nestNat h).tall d f) = Word.mix h f (barCode h l) := by
  dsimp only [nestNat]
  rw [raise_rename_mix, rename_of_small sc (le_refl d) l, rename_insert_barCode h d l]

private theorem join_node_eq (B d e : Nat) (u : Word.Text) :
    sharpGround.join B (encode ((d, e) :: u)) = encode (Word.word B ++ (d, e) :: u) := by
  change encode (Word.word B ++ Word.word (encode ((d, e) :: u))) = _
  rw [Word.word_code]

private theorem inner_eq (h B d l f m : Nat) :
    inner sharpGround (nestNat h) B d l f m =
      encode ((d + 1, (nestNat h).tall d f) ::
        Word.branches (Word.shift (Word.insert d (d + 1)) (Word.word B))
          (d + 1) (l + 1) ((nestNat h).tall (d + 1) ((nestNat h).tall d f)) m) := by
  change encode ((d + 1, (nestNat h).tall d f) ::
    Word.word (encode (Word.branches
      (Word.word (encode (Word.shift (Word.insert d (d + 1)) (Word.word B))))
      (d + 1) (l + 1) ((nestNat h).tall (d + 1) ((nestNat h).tall d f)) m))) = _
  simp only [Word.word_code]

private theorem node_join_nat (d e f g : Nat) :
    sharpGround.join (sharpGround.node d e f) g =
      sharpGround.node d e (sharpGround.join f g) := by
  change encode (Word.word (encode ((d, e) :: Word.word f)) ++ Word.word g) =
    encode ((d, e) :: Word.word (encode (Word.word f ++ Word.word g)))
  simp only [Word.word_code, List.cons_append]

private theorem x_nat (h B d f m : Nat)
    (vB : Word.ok (d + 1) (Word.word B)) (sc : Scoped sharpGround h d f) :
    (nestNat h).run B d (d + 1) ((nestNat h).tall d f) (m + 1) =
      sharpGround.join B (inner sharpGround (nestNat h) B d (d + 1) f m) := by
  have hl : d < d + 1 := Nat.lt_succ_self d
  change encode (Word.branches (Word.word B) d (d + 1) ((nestNat h).tall d f) (m + 1)) = _
  rw [Word.branches_succ, Word.graft, inner_eq, join_node_eq]
  congr 2
  rw [← raiseText_eq_shift_insert (vB.1.branches hl _ m),
      raiseText_branches (Nat.le_succ d) (le_refl d) hl vB.1,
      raiseText_eq_shift_insert vB.1,
      rename_tall h d (d + 1) f sc]
  have ht : Word.mix h f (barCode h (d + 1)) = (nestNat h).tall (d + 1) ((nestNat h).tall d f) :=
    (mix_mix_bar h d (d + 1) f).symm
  have h1 : d + 1 + (d - d) = d + 1 := by omega
  have h2 : d + 1 + (d + 1 - d) = d + 1 + 1 := by omega
  rw [h1, h2, ht]

private theorem z_nat (h B d f m : Nat)
    (vB : Word.ok (d + 1) (Word.word B)) (sc : Scoped sharpGround h d f) :
    (nestNat h).run B d (d + 2) ((nestNat h).tall d f) (m + 1) =
      sharpGround.join B ((gearNat h).boost (d + 1) (d + 2)
        (inner sharpGround (nestNat h) B d (d + 2) f m)) := by
  have hl : d < d + 2 := by omega
  change encode (Word.branches (Word.word B) d (d + 2) ((nestNat h).tall d f) (m + 1)) =
    sharpGround.join B (encode (raiseText (d + 1) (d + 2)
      (Word.word (inner sharpGround (nestNat h) B d (d + 2) f m))))
  rw [inner_eq, Word.word_code]
  change _ = sharpGround.join B (encode
    (((d + 2) + ((d + 1) - (d + 1)),
        Word.rename (Word.insert (d + 1) (d + 2)) ((nestNat h).tall d f)) ::
      raiseText (d + 1) (d + 2)
        (Word.branches (Word.shift (Word.insert d (d + 1)) (Word.word B))
          (d + 1) (d + 3) ((nestNat h).tall (d + 1) ((nestNat h).tall d f)) m)))
  rw [join_node_eq, Word.branches_succ, Word.graft]
  congr 1
  rw [show (d + 2) + ((d + 1) - (d + 1)) = d + 2 by omega,
      rename_of_small (scoped_tall sc) (le_refl (d + 1)) (d + 2),
      ← raiseText_eq_shift_insert (vB.1.branches hl _ m),
      raiseText_branches (by omega) (le_refl d) hl vB.1,
      raiseText_eq_shift_insert vB.1,
      raiseText_branches (by omega) (le_refl (d + 1)) (by omega) (vB.1.shifted (d + 1)),
      raiseText_external (by omega) (Nat.lt_succ_self d) (le_refl (d + 1)) vB.1,
      rename_tall h d (d + 2) f sc,
      rename_tall h (d + 1) (d + 2) ((nestNat h).tall d f) (scoped_tall sc)]
  have h1 : d + 2 + (d - d) = d + 2 := by omega
  have h2 : d + 2 + (d + 2 - d) = d + 4 := by omega
  have h3 : d + 2 + (d + 1 - Nat.succ d) = d + 2 := by omega
  have h5 : d + 2 + (d + 3 - (d + 1)) = d + 4 := by omega
  rw [h1, h2, h3, h5]
  change _ = _ ++ _ :: Word.branches _ _ _ (Word.mix h (Word.mix h f (barCode h d)) (barCode h (d + 2))) m
  rw [mix_mix_bar h d (d + 2) f]

private theorem unit_nat (h B d f m : Nat)
    (vB : Word.ok (d + 1) (Word.word B)) (sc : Scoped sharpGround h d f) :
    (nestNat h).run B d (d + 3) f (m + 1) =
      sharpGround.join B ((gearNat h).boost d (d + 3)
        (sharpGround.node d f ((nestNat h).run B d (d + 3) f m))) := by
  have hl : d < d + 3 := by omega
  change encode (Word.branches (Word.word B) d (d + 3) f (m + 1)) =
    sharpGround.join B (encode (raiseText d (d + 3)
      (Word.word (encode ((d, f) ::
        Word.word (encode (Word.branches (Word.word B) d (d + 3) f m)))))))
  rw [Word.word_code, Word.word_code]
  change _ = sharpGround.join B (encode
    (((d + 3) + (d - d), Word.rename (Word.insert d (d + 3)) f) ::
      raiseText d (d + 3) (Word.branches (Word.word B) d (d + 3) f m)))
  rw [join_node_eq, Word.branches_succ, Word.graft]
  congr 1
  rw [show (d + 3) + (d - d) = d + 3 by omega,
      rename_of_small sc (le_refl d) (d + 3),
      raiseText_eq_shift_insert (vB.1.branches hl f m)]

/-- Standard-model verification of `Recurrence` for every header height `h`. -/
theorem recurrenceNat (h : Nat) : Recurrence sharpGround (gearNat h) (nestNat h) h where
  jne f g hg heq := by
    apply hg
    have hw := congrArg Word.word heq
    change Word.word (encode (Word.word f ++ Word.word g)) = Word.word (encode ([] : Word.Text)) at hw
    rw [Word.word_code, Word.word_code, List.append_eq_nil_iff] at hw
    change g = encode ([] : Word.Text)
    rw [← Word.code_word g, hw.2]
  node_join := node_join_nat
  zero B d l a := by
    change encode (Word.branches (Word.word B) d l a 0) = B
    rw [Word.branches_zero, Word.code_word]
  valid B d l a m vB dl hne := by
    have hdl : (d : Nat) < l := (below_iff ..).mp dl
    change Word.ok (d + 1) (Word.word B) at vB
    change Word.ok (d + 1) (Word.word (encode (Word.branches (Word.word B) d l a m)))
    rw [Word.word_code]
    refine ⟨vB.1.branches hdl a m, ?_⟩
    intro x z eq
    cases m with
    | zero =>
      rw [Word.branches_zero] at eq
      exact vB.2 x z eq
    | succ m =>
      rw [Word.branches_succ, Word.graft] at eq
      cases hB : Word.word B with
      | nil =>
        rw [hB, List.nil_append] at eq
        have hx : x = (l, a) := (List.cons.inj eq).1.symm
        rcases hne with hne | hl
        · exfalso
          apply hne
          change B = encode ([] : Word.Text)
          rw [← Word.code_word B, hB]
        · rw [hx]
          exact hl
      | cons y w =>
        rw [hB, List.cons_append] at eq
        have hx : x = y := (List.cons.inj eq).1.symm
        rw [hx]
        exact vB.2 y w hB
  x := x_nat h
  z := z_nat h
  unit := unit_nat h

#print axioms recurrenceNat

end TR0.LowerBound
