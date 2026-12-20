import Forest.Guard
import Forest.Localize

/-!
# Internal finite-word tape codes

Defines the structure `Tape M` of internal finite-word operations on the number
domain of a model `M`, its standard realization `tapeNat` on `fullModel` via
`Word.digits` and `Encodable.encode`, the uniform arithmeticity predicate
`Effective`, the fixed-context graph readability class `Readable`, the
localization theorem `Effective.readable`, and the existence theorem `tapes`
producing a uniformly effective family matching `tapeNat`.
-/

namespace TR0.Order

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num)
open FormalEndpoint (number)
open BMSBounds.ColumnDescent (Context)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Scene FunctionCode TestCode functionCode testCode pack pack_val
  pack2 term specialize)
open Encodable (encode)

/-- Internal finite-word operations on the number domain of `M`:
empty word, right append of one letter, reflexive prefix relation,
length difference (`length x - length p`), concatenation, and last letter
(returning `0` on the empty word). -/
structure Tape (M : Uniform.Model) where
  nil : Num M
  push : Num M → Num M → Num M
  pref : Num M → Num M → Prop
  gap : Num M → Num M → Num M
  cat : Num M → Num M → Num M
  last : Num M → Num M

/-- Concrete finite-word tape on `fullModel`, coding `List ℕ` via
`Word.digits` (`Denumerable.ofNat (List ℕ)`) and `Encodable.encode`. -/
def tapeNat : Tape fullModel where
  nil := encode ([] : List ℕ)
  push v a := encode (Word.digits v ++ [a])
  pref p x := List.IsPrefix (Word.digits p) (Word.digits x)
  gap p x := (Word.digits x).length - (Word.digits p).length
  cat x y := encode (Word.digits x ++ Word.digits y)
  last v := (Word.digits v).getLast?.getD 0

/-- A uniform choice of tape operations across all models. -/
abbrev Family := ∀ M : Uniform.Model, Tape M

/-- Uniform arithmetic definability of a family of tape operations across all
models and uniform scenes. -/
structure Effective (T : Family) : Prop where
  nil : ∀ {C : Scene}, C.Val (fun M _ => (T M).nil)
  push : ∀ {C : Scene} {i j}, C.Val i → C.Val j →
    C.Val (fun M s => (T M).push (i M s) (j M s))
  pref : ∀ {C : Scene} {i j}, C.Val i → C.Val j →
    C.Ar (fun M s => (T M).pref (i M s) (j M s))
  gap : ∀ {C : Scene} {i j}, C.Val i → C.Val j →
    C.Val (fun M s => (T M).gap (i M s) (j M s))
  cat : ∀ {C : Scene} {i j}, C.Val i → C.Val j →
    C.Val (fun M s => (T M).cat (i M s) (j M s))
  last : ∀ {C : Scene} {i}, C.Val i →
    C.Val (fun M s => (T M).last (i M s))

/-- Fixed-context arithmetic readability of the graphs of a tape's operations
on `ColumnDescent.Context.Tm` arguments (with the result argument last for each
function). -/
class Readable {M : Uniform.Model} (t : Tape M) : Prop where
  nil : ∀ {C : Context M} {z}, C.Tm z →
    C.Ar (fun x => t.nil = z x)
  push : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => t.push (a x) (b x) = z x)
  pref : ∀ {C : Context M} {a b}, C.Tm a → C.Tm b →
    C.Ar (fun x => t.pref (a x) (b x))
  gap : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => t.gap (a x) (b x) = z x)
  cat : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => t.cat (a x) (b x) = z x)
  last : ∀ {C : Context M} {a z}, C.Tm a → C.Tm z →
    C.Ar (fun x => t.last (a x) = z x)

/-- Any uniformly effective tape family is readable in every model. -/
theorem Effective.readable {T : Family} (e : Effective T) (M : Uniform.Model) : Order.Readable (T M) := by
  constructor
  · intro C _ hz
    obtain ⟨z, ez⟩ := hz
    simpa only [ez] using
      specialize C (e.nil.eq (term z))
  · intro C _ _ _ hi hj hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨j, ej⟩ := hj
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ej, ez] using
      specialize C ((e.push (term i) (term j)).eq (term z))
  · intro C _ _ hi hj
    obtain ⟨i, ei⟩ := hi
    obtain ⟨j, ej⟩ := hj
    simpa only [ei, ej] using
      specialize C (e.pref (term i) (term j))
  · intro C _ _ _ hi hj hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨j, ej⟩ := hj
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ej, ez] using
      specialize C ((e.gap (term i) (term j)).eq (term z))
  · intro C _ _ _ hi hj hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨j, ej⟩ := hj
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ej, ez] using
      specialize C ((e.cat (term i) (term j)).eq (term z))
  · intro C _ _ hi hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ez] using
      specialize C ((e.last (term i)).eq (term z))

private theorem prefix_iff_take (p x : List ℕ) :
    x.take p.length = p ↔ List.IsPrefix p x := by
  constructor
  · intro h
    refine ⟨x.drop p.length, ?_⟩
    calc p ++ x.drop p.length
        = x.take p.length ++ x.drop p.length := by rw [h]
      _ = x := List.take_append_drop p.length x
  · rintro ⟨t, rfl⟩
    exact List.take_left

private structure Programs where
  push : FunctionCode (fun x : ℕ × ℕ => encode (Word.digits x.1 ++ [x.2]))
  pref : TestCode (fun x : ℕ × ℕ => List.IsPrefix (Word.digits x.1) (Word.digits x.2))
  gap : FunctionCode (fun x : ℕ × ℕ => (Word.digits x.2).length - (Word.digits x.1).length)
  cat : FunctionCode (fun x : ℕ × ℕ => encode (Word.digits x.1 ++ Word.digits x.2))
  last : FunctionCode (fun v : ℕ => (Word.digits v).getLast?.getD 0)

private theorem programs : Nonempty Programs := by
  open Primrec in
    have push : Primrec (fun x : ℕ × ℕ => encode (Word.digits x.1 ++ [x.2])) :=
      Primrec.encode.comp
        (list_append.comp (Word.readDigits.comp fst) (list_cons.comp snd (const [])))
    have pref : PrimrecPred (fun x : ℕ × ℕ =>
        List.IsPrefix (Word.digits x.1) (Word.digits x.2)) :=
      (Primrec.eq.comp
        (list_take.comp (list_length.comp (Word.readDigits.comp fst)) (Word.readDigits.comp snd))
        (Word.readDigits.comp fst)).of_eq
        (fun x => prefix_iff_take (Word.digits x.1) (Word.digits x.2))
    have gap : Primrec (fun x : ℕ × ℕ => (Word.digits x.2).length - (Word.digits x.1).length) :=
      nat_sub.comp (list_length.comp (Word.readDigits.comp snd))
        (list_length.comp (Word.readDigits.comp fst))
    have cat : Primrec (fun x : ℕ × ℕ => encode (Word.digits x.1 ++ Word.digits x.2)) :=
      Primrec.encode.comp
        (list_append.comp (Word.readDigits.comp fst) (Word.readDigits.comp snd))
    have last : Primrec (fun v : ℕ => (Word.digits v).getLast?.getD 0) :=
      (option_getD.comp (list_head?.comp (list_reverse.comp Word.readDigits)) (const 0)).of_eq
        (fun v => by simp [List.head?_reverse])
    obtain ⟨a⟩ := functionCode push
    obtain ⟨b⟩ := testCode pref
    obtain ⟨c⟩ := functionCode gap
    obtain ⟨d⟩ := functionCode cat
    obtain ⟨e⟩ := functionCode last
    exact ⟨a, b, c, d, e⟩

private noncomputable def Programs.family (c : Programs) : Family := fun M =>
  { nil := number M (encode ([] : List ℕ))
    push := fun i j => c.push.op M (pack i j)
    pref := fun i j => c.pref.op M (pack i j)
    gap := fun i j => c.gap.op M (pack i j)
    cat := fun i j => c.cat.op M (pack i j)
    last := fun i => c.last.op M i }

private theorem Programs.effective (c : Programs) : Effective c.family where
  nil := (Scene.Tm.number _ _).val
  push hi hj := c.push.val (pack_val hi hj)
  pref hi hj := c.pref.ar (pack_val hi hj)
  gap hi hj := c.gap.val (pack_val hi hj)
  cat hi hj := c.cat.val (pack_val hi hj)
  last hi := c.last.val hi

private theorem Programs.standard (c : Programs) : c.family fullModel = tapeNat := by
  rw [family, tapeNat, Tape.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Picture.number_std _
  · funext i j
    rw [pack2]
    exact c.push.std (i, j)
  · funext i j
    rw [pack2]
    exact propext (c.pref.std (i, j))
  · funext i j
    rw [pack2]
    exact c.gap.std (i, j)
  · funext i j
    rw [pack2]
    exact c.cat.std (i, j)
  · funext i
    exact c.last.std i

/-- Existence of a uniformly effective tape family matching `tapeNat` on `fullModel`. -/
theorem tapes : ∃ T : Family, Effective T ∧ T fullModel = tapeNat := by
  obtain ⟨c⟩ := programs
  exact ⟨c.family, c.effective, c.standard⟩

end TR0.Order
