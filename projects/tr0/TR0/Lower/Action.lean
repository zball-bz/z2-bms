import TR0.Lower.Pullback

/-!
# Concrete arithmetical forest action for `SharpStep 0`

Constructs `sharpAction : Action` from a primitive recursive certificate
`checkSharpStep` adapting `BMSBounds.Forest.Word.checkStep` over the same
witness type `BMSBounds.Forest.Word.StepData`, strengthened with the exact
side conditions of `SharpStep 0`:

- parallel repeat: `l = i + 1`, `∀ k, Word.get v k = 0`, and `0 < m`;
- nested branch: `Word.mark v r i` and `∀ k, r < k → Word.get v k = 0`.

The universal digit-zero conditions are decided by a primitive recursive fold
over `(Word.digits v).drop s` (outside `(Word.digits v).length`, `Word.get v k`
is definitionally `0`). The witness `StepData` is eliminated by
`BMSBounds.Forest.Uniform.TestCode.ex` and `.congr`.

Finally, `lower_of_sharp` specializes `lower_of_closed` to `sharpAction` and
rewrites the root using `render_series`. No closure theorem is assumed and no
action is axiomatized.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge YesMetaZFC.BMS
open Z2BM4
open BMSBounds BMSBounds.Forest

/-- Input pair encoding `(g, z)` for `SharpStep 0 (Word.word g) (Word.word z)`. -/
abbrev StepPair := ℕ × ℕ

/-- All digits of `v` at index `k ≥ s` vanish. Outside `(Word.digits v).length`,
`Word.get v k = 0` holds definitionally. -/
def allZeroFrom (v s : ℕ) : Prop :=
  ∀ k, s ≤ k → Word.get v k = 0

private theorem list_foldr_add_eq_zero_iff (L : List ℕ) :
    L.foldr (· + ·) 0 = 0 ↔ ∀ d ∈ L, d = 0 := by
  induction L with
  | nil => simp
  | cons d L ih => simp [Nat.add_eq_zero_iff, ih]

theorem allZeroFrom_iff_fold (v s : ℕ) :
    ((Word.digits v).drop s).foldr (· + ·) 0 = 0 ↔ allZeroFrom v s := by
  rw [list_foldr_add_eq_zero_iff]
  constructor
  · intro h k hk
    unfold Word.get
    cases hg : (Word.digits v)[k]? with
    | none => rfl
    | some d =>
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hg
        have hk' : k - s < ((Word.digits v).drop s).length := by
          rw [List.length_drop]; omega
        have hd : ((Word.digits v).drop s)[k - s] = d := by
          rw [List.getElem_drop]
          simpa [Nat.add_sub_of_le hk] using hget
        have hmem : d ∈ (Word.digits v).drop s := hd ▸ List.getElem_mem hk'
        simp [h d hmem]
  · intro h d hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hlt : s + j < (Word.digits v).length := by
      rw [List.length_drop] at hj; omega
    have hk := h (s + j) (Nat.le_add_right s j)
    unfold Word.get at hk
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, ← List.getElem_drop] at hk
    exact hk

theorem allZeroFrom_pr {α : Type} [Primcodable α] {v s : α → ℕ}
    (pv : Primrec v) (ps : Primrec s) :
    PrimrecPred (fun p => allZeroFrom (v p) (s p)) := by
  open Primrec in
  have f : Primrec (fun p => ((Word.digits (v p)).drop (s p)).foldr (· + ·) 0) :=
    list_foldr (list_drop.comp ps (Word.readDigits.comp pv)) (const 0)
      (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂
  exact (Primrec.eq.comp f (const 0)).of_eq (fun p => allZeroFrom_iff_fold (v p) (s p))

/-- Target predicate coding `SharpStep 0 (Word.word p.1) (Word.word p.2)`. -/
def sharpStepTest (p : StepPair) : Prop :=
  SharpStep 0 (Word.word p.1) (Word.word p.2)

/-- Certificate checker adapted from `BMSBounds.Forest.Word.checkStep` over the
same witness type `BMSBounds.Forest.Word.StepData`, strengthened with the exact
`SharpStep 0` side conditions:
- parallel repeat: `l = i + 1`, `∀ k, Word.get v k = 0`, and `0 < m`;
- nested branch: `Word.mark v r i` and `∀ k, r < k → Word.get v k = 0`. -/
def checkSharpStep (p : StepPair × Word.StepData) : Prop :=
  let f := p.2.1
  let i := p.2.2.1
  let e := p.2.2.2.1
  let w := p.2.2.2.2.1
  let l := p.2.2.2.2.2.1
  let v := p.2.2.2.2.2.2.1
  let r := p.2.2.2.2.2.2.2.1
  let m := p.2.2.2.2.2.2.2.2
  let g := Word.word p.1.1
  let z := Word.word p.1.2
  g = z ++ [(l, v)] ∨
  g = f ++ (i, e) :: (w ++ [(l, v)]) ∧ 0 ≤ i ∧ i < l ∧ Word.high (i + 1) w ∧
    ((l = i + 1 ∧ (∀ k, Word.get v k = 0) ∧ 0 < m ∧
        z = f ++ Word.copies ((i, e) :: w) m) ∨
     (Word.mark v r i ∧ (∀ k, r < k → Word.get v k = 0) ∧
        z = f ++ (i, e) :: Word.branches w i l (Word.mix r e v) m))

/-- Primitive recursive certificate for `checkSharpStep`, adapted from
`BMSBounds.Forest.Word.checkStep_pr`. -/
theorem checkSharpStep_pr : PrimrecPred checkSharpStep := by
  open Primrec in
  have f : Primrec (fun p : StepPair × Word.StepData => p.2.1) := fst.comp snd
  have i : Primrec (fun p : StepPair × Word.StepData => p.2.2.1) := fst.comp (snd.comp snd)
  have e : Primrec (fun p : StepPair × Word.StepData => p.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  have w : Primrec (fun p : StepPair × Word.StepData => p.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have tail : Primrec (fun p : StepPair × Word.StepData => p.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have l := fst.comp tail
  have v := fst.comp (snd.comp tail)
  have r := fst.comp (snd.comp (snd.comp tail))
  have m := snd.comp (snd.comp (snd.comp tail))
  have g : Primrec (fun p : StepPair × Word.StepData => Word.word p.1.1) :=
    Word.readWord.comp (fst.comp fst)
  have z : Primrec (fun p : StepPair × Word.StepData => Word.word p.1.2) :=
    Word.readWord.comp (snd.comp fst)
  have last := list_cons.comp (l.pair v) (const [])
  have root := i.pair e
  have block := list_cons.comp root w
  have out := list_append.comp f
    (list_cons.comp root (Word.branches_pr w i l (Word.mix_pr r e v) m))
  have zeroAll : PrimrecPred (fun p : StepPair × Word.StepData =>
      ∀ k, Word.get p.2.2.2.2.2.2.1 k = 0) :=
    (allZeroFrom_pr v (const 0)).of_eq (fun _ => by simp [allZeroFrom])
  have zeroGt : PrimrecPred (fun p : StepPair × Word.StepData =>
      ∀ k, p.2.2.2.2.2.2.2.1 < k → Word.get p.2.2.2.2.2.2.1 k = 0) :=
    (allZeroFrom_pr v (Primrec.succ.comp r)).of_eq (fun _ => by simp [allZeroFrom])
  exact (Primrec.eq.comp g (list_append.comp z last)).or
    ((Primrec.eq.comp g (list_append.comp f (list_cons.comp root (list_append.comp w last)))).and
      ((nat_le.comp (const 0) i).and ((nat_lt.comp i l).and
        ((Word.high_pr.comp (Primrec.succ.comp i) w).and
          (((Primrec.eq.comp l (Primrec.succ.comp i)).and
            (zeroAll.and ((nat_lt.comp (const 0) m).and
              (Primrec.eq.comp z (list_append.comp f (Word.copies_pr.comp block m)))))).or
           ((Word.mark_pr v r i).and (zeroGt.and (Primrec.eq.comp z out))))))))

/-- Uniform arithmetical `TestCode` for `sharpStepTest`, eliminating
`BMSBounds.Forest.Word.StepData` via `TestCode.ex.congr`. -/
theorem sharpStep_code : Nonempty (Uniform.TestCode sharpStepTest) := by
  obtain ⟨tc⟩ := Uniform.testCode checkSharpStep_pr
  refine ⟨tc.ex.congr ?_⟩
  rintro ⟨gx, zx⟩
  constructor
  · rintro ⟨⟨p, i, e, w, l, v, r, m⟩, hdel | ⟨eq, di, il, hw, hbr⟩⟩
    · exact .inl ⟨(l, v), hdel⟩
    · refine .inr ⟨p, i, e, w, l, v, eq, di, il, hw, ?_⟩
      rcases hbr with ⟨hl, hz0, hm, hz⟩ | ⟨hmark, hgt0, hz⟩
      · exact .inl ⟨hl, hz0, m, hm, hz⟩
      · exact .inr ⟨r, m, hmark, hgt0, hz⟩
  · rintro (⟨⟨l, v⟩, eq⟩ | ⟨p, i, e, w, l, v, eq, di, il, hw,
      ⟨hl, hz0, m, hm, hz⟩ | ⟨r, m, hmark, hgt0, hz⟩⟩)
    · exact ⟨([], 0, 0, [], l, v, 0, 0), .inl eq⟩
    · exact ⟨(p, i, e, w, l, v, 0, m), .inr ⟨eq, di, il, hw, .inl ⟨hl, hz0, hm, hz⟩⟩⟩
    · exact ⟨(p, i, e, w, l, v, r, m), .inr ⟨eq, di, il, hw, .inr ⟨hmark, hgt0, hz⟩⟩⟩

/-- Chosen uniform `TestCode` implementing `sharpStepTest`. -/
noncomputable def sharpStepCode : Uniform.TestCode sharpStepTest :=
  Classical.choice sharpStep_code

theorem sharpStepCode_std (x y : ℕ) :
    sharpStepCode.op fullModel (Uniform.pack (M := fullModel) x y) ↔
      SharpStep 0 (Word.word x) (Word.word y) := by
  rw [Uniform.pack_std]
  exact sharpStepCode.std (x, y)

/-- Concrete uniformly definable `Action` whose step relation codes
`SharpStep 0 (Word.word x) (Word.word y)`. -/
noncomputable def sharpAction : Action where
  step M x y := sharpStepCode.op M (Uniform.pack x y)
  arith hx hy := sharpStepCode.ar (Uniform.pack_val hx hy)
  standard v w := by
    have h := sharpStepCode_std (Encodable.encode v) (Encodable.encode w)
    simpa [Word.word_code] using h

/-- Uniform arithmeticity projection of `sharpAction`. -/
theorem sharpAction_arith {C : Uniform.Scene} {x y} (hx : C.Val x) (hy : C.Val y) :
    C.Ar (fun M s => sharpAction.step M (x M s) (y M s)) :=
  sharpAction.arith hx hy

/-- Standard-model characterization of `sharpAction.step` on all natural codes. -/
theorem sharpAction_step_std (x y : ℕ) :
    sharpAction.step fullModel x y ↔ SharpStep 0 (Word.word x) (Word.word y) :=
  sharpStepCode_std x y

/-- Standard-model characterization projection of `sharpAction` on encoded texts. -/
theorem sharpAction_standard (v w : Word.Text) :
    sharpAction.step fullModel (Encodable.encode v) (Encodable.encode w) ↔ SharpStep 0 v w :=
  sharpAction.standard v w

/-- Conditional reduction of `TR0.Lower k` specializing `lower_of_closed` to
`sharpAction`, with the root rewritten to the exact encoded triples of
`render_series k m`. -/
theorem lower_of_sharp (k : Nat)
    (h : ∀ m, Uniform.Guard (fun M => Theory.Models M (TR0.theory (k + 1)) →
      ClosedAt sharpAction M (FormalEndpoint.number M
        (Encodable.encode
          ([(0, Encodable.encode (List.replicate (k + 2) 0))] ++
            (List.replicate (m + 1)
              [(1, Encodable.encode (List.replicate (k + 2) 1)),
               (2, Encodable.encode (List.replicate (k + 2) 1)),
               (3, Encodable.encode (1 :: List.replicate (k + 1) 0))]).flatten))))) :
    TR0.Lower k :=
  lower_of_closed k sharpAction fun m => by
    rw [render_series k m]
    exact h m

end TR0.LowerBound
