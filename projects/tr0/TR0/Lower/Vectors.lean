import TR0.Lower.Gear
import TR0.Lower.SharpLaws
import TR0.Order.Tree

/-!
# Finite-word vector interface and strip invariants

Defines the tape length `len` and the first-order structure `Vectors` relating
a forest algebra `D`, a gear `J`, and a finite-word tape `t`, proves
`vectorsNat : ∀ h, Vectors sharpGround (gearNat h) TR0.Order.tapeNat` on the
standard model, exports the reusable arithmetic tactic macro `gear_numeric`,
and certifies `vectorsGuard` as a `Uniform.Guard` for effective families
matching `sharpGround`, `gearNat h`, and `TR0.Order.tapeNat`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below zero succ)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)
open StandardCertificateTrace (below_iff)
open Encodable (encode)

/-- Length of a finite-word tape element `u`, measured as `t.gap t.nil u`. -/
def len {M : Uniform.Model} (t : TR0.Order.Tape M) (u : Num M) : Num M :=
  t.gap t.nil u

/-- First-order axioms relating forest operations `D`, gear operations `J`,
and finite-word tape operations `t` on a model `M`. -/
structure Vectors {M : Uniform.Model} (D : Ops M) (J : Gear M)
    (t : TR0.Order.Tape M) : Prop where
  empty : len t t.nil = zero M
  length : ∀ u g, len t (t.push u g) = succ (len t u)
  last : ∀ u g, D.atTime (t.push u g) (len t u) = g
  prior : ∀ u g i, below i (len t u) → D.atTime (t.push u g) i = D.atTime u i
  strip_nil : ∀ d, J.strip d t.nil = D.nil
  strip_push : ∀ d u g,
    J.strip d (t.push u g) = D.join (J.strip d u) (D.node (succ (succ d)) (J.bar d) g)
  strip_valid : ∀ d u,
    (∀ i, below i (len t u) → D.valid (succ (succ (succ d))) (D.atTime u i)) →
    D.valid (succ (succ d)) (J.strip d u)
  transport : ∀ d m e u, D.emb (succ d) (succ m) e →
    ∃ v, len t v = len t u ∧
      (∀ i, below i (len t u) → D.atTime v i = D.move e (D.atTime u i)) ∧
      J.strip m v = D.move e (J.strip d u)

private theorem len_tapeNat (u : ℕ) : len TR0.Order.tapeNat u = (Word.digits u).length := by
  change (Word.digits u).length - (Word.digits (encode ([] : List ℕ))).length =
    (Word.digits u).length
  rw [Word.digits_code]
  exact Nat.sub_zero _

private theorem high_stripText (h d : ℕ) (us : List ℕ)
    (hu : ∀ y ∈ us, Word.high (d + 2) (Word.word y)) :
    Word.high (d + 2) (stripText h d us) := by
  induction us with
  | nil => exact Word.high_nil
  | cons y ys ih =>
    simp only [stripText, List.flatMap_cons, List.cons_append, Word.high_cons, Word.high_cat]
    exact ⟨le_rfl, hu y List.mem_cons_self, ih fun z hz => hu z (List.mem_cons_of_mem _ hz)⟩

private theorem ok_stripText (h d : ℕ) (us : List ℕ)
    (hu : ∀ y ∈ us, Word.ok (d + 3) (Word.word y)) :
    Word.ok (d + 2) (stripText h d us) := by
  cases us with
  | nil => exact Word.ok_nil
  | cons y ys =>
    simp only [stripText, List.flatMap_cons, List.cons_append, Word.ok_cons, Word.high_cat]
    refine ⟨trivial, (hu y List.mem_cons_self).1.lower (by omega),
      high_stripText h d ys fun z hz => ?_⟩
    exact (hu z (List.mem_cons_of_mem _ hz)).1.lower (by omega)

private theorem shift_stripText {h d m e : ℕ} (he : Word.emb (d + 1) (m + 1) e) (us : List ℕ) :
    Word.shift e (stripText h d us) =
      stripText h m (us.map (fun y => encode (Word.shift e (Word.word y)))) := by
  have hbar : Word.rename e (barCode h d) = barCode h m := by
    simp only [Word.rename, barCode, Word.digits_code, List.map_replicate, Word.emb.top he]
  have htop : Word.idx e (d + 2) = m + 2 := he.next.top
  induction us with
  | nil => rfl
  | cons y ys ih =>
    simp only [stripText, List.flatMap_cons, List.map_cons, Word.shift, List.map_append,
      Word.act, Word.word_code, htop, hbar] at ih ⊢
    rw [ih]

/-- Verification of `Vectors` on the standard model for every height `h`. -/
theorem vectorsNat (h : Nat) : Vectors sharpGround (gearNat h) TR0.Order.tapeNat where
  empty := by
    change len TR0.Order.tapeNat (encode ([] : List ℕ)) = 0
    rw [len_tapeNat, Word.digits_code]
    rfl
  length u g := by
    change len TR0.Order.tapeNat (encode (Word.digits u ++ [g])) = len TR0.Order.tapeNat u + 1
    simp [len_tapeNat]
  last u g := by
    change Word.get (encode (Word.digits u ++ [g])) (len TR0.Order.tapeNat u) = g
    rw [len_tapeNat]
    simp [Word.get, Word.digits_code]
  prior u g i hi := by
    have hlt : i < (Word.digits u).length := by
      simpa [len_tapeNat] using (below_iff ..).mp hi
    change Word.get (encode (Word.digits u ++ [g])) i = Word.get u i
    simp [Word.get, Word.digits_code, List.getElem?_append_left hlt]
  strip_nil d := by
    change encode (stripText h d (Word.digits (encode ([] : List ℕ)))) = encode ([] : Word.Text)
    rw [Word.digits_code]
    rfl
  strip_push d u g := by
    change encode (stripText h d (Word.digits (encode (Word.digits u ++ [g])))) =
      encode (Word.word (encode (stripText h d (Word.digits u))) ++
        Word.word (encode ((((d : ℕ) + 2, barCode h d) : Word.Point) :: Word.word g)))
    simp only [stripText, Word.digits_code, Word.word_code, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  strip_valid d u hu := by
    change Word.ok (d + 2) (Word.word (encode (stripText h d (Word.digits u))))
    rw [Word.word_code]
    refine ok_stripText h d (Word.digits u) fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have hok : Word.ok (d + 3) (Word.word (Word.get u i)) :=
      hu i ((below_iff ..).mpr (by simpa [len_tapeNat] using hi))
    simpa [Word.get, hi] using hok
  transport d m e u he := by
    let v : ℕ := encode ((Word.digits u).map (fun y => encode (Word.shift e (Word.word y))))
    refine ⟨v, ?_, ?_, ?_⟩
    · simp [v, len_tapeNat]
    · intro i hi
      have hlt : i < (Word.digits u).length := by
        simpa [len_tapeNat] using (below_iff ..).mp hi
      change Word.get v i = encode (Word.shift e (Word.word (Word.get u i)))
      simp [v, Word.get, hlt]
    · change encode (stripText h m (Word.digits v)) =
        encode (Word.shift e (Word.word (encode (stripText h d (Word.digits u)))))
      simp only [v, Word.digits_code, Word.word_code]
      exact congrArg encode (shift_stripText he (Word.digits u)).symm

/-- Reusable uniform-arithmeticity tactic extending `Forest.Guard`'s `numeric`
with `Gear.Effective` and `TR0.Order.Effective` witnesses and unfolding `len`. -/
macro "gear_numeric" e:ident j:ident t:ident : tactic => `(tactic|
  (try dsimp only [TR0.LowerBound.len]) <;>
  repeat' with_reducible (first
    | apply BMSBounds.Forest.Uniform.Effective.nil $e
    | apply BMSBounds.Forest.Uniform.Effective.valid $e
    | apply BMSBounds.Forest.Uniform.Effective.edge $e
    | apply BMSBounds.Forest.Uniform.Effective.join $e
    | apply BMSBounds.Forest.Uniform.Effective.node $e
    | apply BMSBounds.Forest.Uniform.Effective.emb $e
    | apply BMSBounds.Forest.Uniform.Effective.idx $e
    | apply BMSBounds.Forest.Uniform.Effective.move $e
    | apply BMSBounds.Forest.Uniform.Effective.step $e
    | apply BMSBounds.Forest.Uniform.Effective.hole $e
    | apply BMSBounds.Forest.Uniform.Effective.atTime $e
    | apply TR0.LowerBound.Gear.Effective.bar $j
    | apply TR0.LowerBound.Gear.Effective.one $j
    | apply TR0.LowerBound.Gear.Effective.boost $j
    | apply TR0.LowerBound.Gear.Effective.strip $j
    | apply TR0.Order.Effective.nil $t
    | apply TR0.Order.Effective.push $t
    | apply TR0.Order.Effective.pref $t
    | apply TR0.Order.Effective.gap $t
    | apply TR0.Order.Effective.cat $t
    | apply TR0.Order.Effective.last $t
    | assumption
    | apply BMSBounds.Forest.Uniform.last
    | apply BMSBounds.Forest.Uniform.origin
    | apply BMSBounds.Forest.Uniform.numeral
    | apply BMSBounds.Forest.Uniform.Scene.Val.succ
    | apply BMSBounds.Forest.Uniform.Scene.Ar.and
    | apply BMSBounds.Forest.Uniform.Scene.Ar.or
    | apply BMSBounds.Forest.Uniform.Scene.Ar.neg
    | apply BMSBounds.Forest.Uniform.Scene.Ar.all
    | apply BMSBounds.Forest.Uniform.Scene.Ar.ex
    | apply BMSBounds.Forest.Uniform.Scene.Ar.imp
    | apply BMSBounds.Forest.Uniform.Scene.Val.below
    | apply BMSBounds.Forest.Uniform.Scene.Val.eq
    | apply BMSBounds.Forest.Uniform.Scene.Val.ne
    | refine BMSBounds.Forest.Uniform.drop (fun _ _ _ => rfl) ?_))

/-- Uniform arithmetic guard certifying `Vectors` for effective forest, gear,
and tape families matching `sharpGround`, `gearNat h`, and `TR0.Order.tapeNat`. -/
theorem vectorsGuard {h : Nat} {D : Uniform.Algebra} {J : Gear.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (j : Gear.Effective J)
    (t : TR0.Order.Effective T) (hD : D fullModel = sharpGround)
    (hJ : J fullModel = gearNat h) (hT : T fullModel = TR0.Order.tapeNat) :
    Guard (fun M => Vectors (D M) (J M) (T M)) := by
  have u : Vectors (D fullModel) (J fullModel) (T fullModel) := by
    rw [hD, hJ, hT]
    exact vectorsNat h
  have v0 := Guard.ofTrue (fun M => @Vectors.mk M (D M) (J M) (T M))
  have v1 := v0.use (by gear_numeric e j t) u.empty
  have v2 := v1.use (by gear_numeric e j t) u.length
  have v3 := v2.use (by gear_numeric e j t) u.last
  have v4 := v3.use (by gear_numeric e j t) u.prior
  have v5 := v4.use (by gear_numeric e j t) u.strip_nil
  have v6 := v5.use (by gear_numeric e j t) u.strip_push
  have v7 := v6.use (by gear_numeric e j t) u.strip_valid
  have v8 := v7.use (by gear_numeric e j t) u.transport
  exact v8

end TR0.LowerBound
