import Forest.Guard
import Forest.Localize

/-!
# Internal finite-word gear codes

Defines the structure `Gear M` of internal word-lifting and stripping
operations on the number domain of a model `M`, its standard realization
`gearNat` on `fullModel` via `Word.word`, `Word.digits`, `Word.rename`,
`Word.insert`, and `Encodable.encode`, the uniform family abbreviation
`Gear.Family`, the uniform arithmeticity predicate `Gear.Effective`, the
fixed-context graph readability class `Gear.Readable`, the localization
theorem `Gear.Effective.readable`, and the existence theorem `gears`
producing a uniformly effective family matching `gearNat`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num)
open BMSBounds.ColumnDescent (Context)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Scene FunctionCode functionCode pack pack_val
  pack2 pack3 term specialize)
open Encodable (encode)

/-- Internal gear operations on the number domain of `M`: bar header code,
unit header code, word boost (depth shift and header rename), and strip
interleaving. -/
structure Gear (M : Uniform.Model) where
  bar : Num M → Num M
  one : Num M → Num M
  boost : Num M → Num M → Num M → Num M
  strip : Num M → Num M → Num M

/-- A uniform choice of gear operations across all models. -/
abbrev Gear.Family := ∀ M : Uniform.Model, Gear M

/-- Shifts depths in `w` by `m - i` (clamped at `0` before adding `m`) and
renames every header along `Word.insert i m`. -/
def raiseText (i m : ℕ) (w : Word.Text) : Word.Text :=
  w.map (fun x => (m + (x.1 - i), Word.rename (Word.insert i m) x.2))

/-- Encoded constant bar header of length `h + 1` with entry `d + 1`. -/
def barCode (h d : ℕ) :=
  Encodable.encode (List.replicate (h + 1) (d + 1))

/-- Interleaves `(d + 2, barCode h d)` before each decoded word in `us`. -/
def stripText (h d : ℕ) (us : List ℕ) : Word.Text :=
  us.flatMap (fun y => (d + 2, barCode h d) :: Word.word y)

/-- Concrete gear operations on `fullModel` at height parameter `h`. -/
def gearNat (h : Nat) : Gear fullModel where
  bar := barCode h
  one d := encode ((d + 1) :: List.replicate h 0)
  boost i m f := encode (raiseText i m (Word.word f))
  strip d u := encode (stripText h d (Word.digits u))

/-- Uniform arithmetic definability of a family of gear operations across all
models and uniform scenes. -/
structure Gear.Effective (J : Gear.Family) : Prop where
  bar : ∀ {C : Scene} {i}, C.Val i →
    C.Val (fun M s => (J M).bar (i M s))
  one : ∀ {C : Scene} {i}, C.Val i →
    C.Val (fun M s => (J M).one (i M s))
  boost : ∀ {C : Scene} {i j k}, C.Val i → C.Val j → C.Val k →
    C.Val (fun M s => (J M).boost (i M s) (j M s) (k M s))
  strip : ∀ {C : Scene} {i j}, C.Val i → C.Val j →
    C.Val (fun M s => (J M).strip (i M s) (j M s))

/-- Fixed-context arithmetic readability of the graphs of a gear's operations
on `ColumnDescent.Context.Tm` arguments (with the result argument last). -/
class Gear.Readable {M : Uniform.Model} (J : Gear M) : Prop where
  bar : ∀ {C : Context M} {a z}, C.Tm a → C.Tm z →
    C.Ar (fun x => J.bar (a x) = z x)
  one : ∀ {C : Context M} {a z}, C.Tm a → C.Tm z →
    C.Ar (fun x => J.one (a x) = z x)
  boost : ∀ {C : Context M} {a b c z}, C.Tm a → C.Tm b → C.Tm c → C.Tm z →
    C.Ar (fun x => J.boost (a x) (b x) (c x) = z x)
  strip : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => J.strip (a x) (b x) = z x)

/-- Any uniformly effective gear family is readable in every model. -/
theorem Gear.Effective.readable {J : Gear.Family} (e : Gear.Effective J) (M : Uniform.Model) :
    Gear.Readable (J M) := by
  constructor
  · intro C _ _ hi hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ez] using
      specialize C ((e.bar (term i)).eq (term z))
  · intro C _ _ hi hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ez] using
      specialize C ((e.one (term i)).eq (term z))
  · intro C _ _ _ _ hi hj hk hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨j, ej⟩ := hj
    obtain ⟨k, ek⟩ := hk
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ej, ek, ez] using
      specialize C ((e.boost (term i) (term j) (term k)).eq (term z))
  · intro C _ _ _ hi hj hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨j, ej⟩ := hj
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ej, ez] using
      specialize C ((e.strip (term i) (term j)).eq (term z))

private theorem replicate_pr (k : ℕ) : Primrec (fun a : ℕ => List.replicate k a) := by
  apply (Primrec.list_map (Primrec.const (List.range k)) Primrec.fst.to₂).of_eq
  intro a
  simp [List.map_const']

private theorem bar_pr (h : ℕ) : Primrec (barCode h) :=
  Primrec.encode.comp ((replicate_pr (h + 1)).comp Primrec.succ)

private theorem one_pr (h : ℕ) : Primrec (fun d : ℕ => encode ((d + 1) :: List.replicate h 0)) :=
  Primrec.encode.comp (Primrec.list_cons.comp Primrec.succ (Primrec.const (List.replicate h 0)))

private theorem boost_pr :
    Primrec (fun x : ℕ × ℕ × ℕ => encode (raiseText x.1 x.2.1 (Word.word x.2.2))) := by
  open Primrec in
  have hpoint : Primrec₂ (fun (x : ℕ × ℕ × ℕ) (p : Word.Point) =>
      (x.2.1 + (p.1 - x.1), Word.rename (Word.insert x.1 x.2.1) p.2)) :=
    (Primrec.pair
      (nat_add.comp (fst.comp (snd.comp fst)) (nat_sub.comp (fst.comp snd) (fst.comp fst)))
      (Word.rename_pr.comp (Word.insert_pr.comp (fst.comp fst) (fst.comp (snd.comp fst)))
        (snd.comp snd))).to₂
  exact Primrec.encode.comp (list_map (Word.readWord.comp (snd.comp snd)) hpoint)

private theorem stripText_pr (h : ℕ) : Primrec₂ (stripText h) := by
  open Primrec in
  have step : Primrec₂ (fun (q : ℕ × List ℕ) (p : ℕ × Word.Text) =>
      (q.1 + 2, barCode h q.1) :: (Word.word p.1 ++ p.2)) :=
    (list_cons.comp
      (Primrec.pair (nat_add.comp (fst.comp fst) (const 2)) ((bar_pr h).comp (fst.comp fst)))
      (list_append.comp (Word.readWord.comp (fst.comp snd)) (snd.comp snd))).to₂
  exact (list_foldr snd (const []) step).to₂.of_eq fun d us => by
    induction us with
    | nil => rfl
    | cons y ys ih => simpa [stripText, List.flatMap_cons] using ih

private theorem strip_pr (h : ℕ) :
    Primrec (fun x : ℕ × ℕ => encode (stripText h x.1 (Word.digits x.2))) :=
  Primrec.encode.comp ((stripText_pr h).comp Primrec.fst (Word.readDigits.comp Primrec.snd))

private structure GearPrograms (h : Nat) where
  bar : FunctionCode (barCode h)
  one : FunctionCode (fun d : ℕ => encode ((d + 1) :: List.replicate h 0))
  boost : FunctionCode (fun x : ℕ × ℕ × ℕ => encode (raiseText x.1 x.2.1 (Word.word x.2.2)))
  strip : FunctionCode (fun x : ℕ × ℕ => encode (stripText h x.1 (Word.digits x.2)))

private theorem gearPrograms (h : Nat) : Nonempty (GearPrograms h) := by
  obtain ⟨a⟩ := functionCode (bar_pr h)
  obtain ⟨b⟩ := functionCode (one_pr h)
  obtain ⟨c⟩ := functionCode boost_pr
  obtain ⟨d⟩ := functionCode (strip_pr h)
  exact ⟨a, b, c, d⟩

private noncomputable def GearPrograms.family {h : Nat} (c : GearPrograms h) : Gear.Family :=
  fun M =>
    { bar := fun i => c.bar.op M i
      one := fun i => c.one.op M i
      boost := fun i j k => c.boost.op M (pack i (pack j k))
      strip := fun i j => c.strip.op M (pack i j) }

private theorem GearPrograms.effective {h : Nat} (c : GearPrograms h) :
    Gear.Effective c.family where
  bar hi := c.bar.val hi
  one hi := c.one.val hi
  boost hi hj hk := c.boost.val (pack_val hi (pack_val hj hk))
  strip hi hj := c.strip.val (pack_val hi hj)

private theorem GearPrograms.standard {h : Nat} (c : GearPrograms h) :
    c.family fullModel = gearNat h := by
  rw [family, gearNat, Gear.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    exact c.bar.std i
  · funext i
    exact c.one.std i
  · funext i j k
    rw [pack3]
    exact c.boost.std (i, j, k)
  · funext i j
    rw [pack2]
    exact c.strip.std (i, j)

/-- Existence of a uniformly effective gear family matching `gearNat h` on `fullModel`. -/
theorem gears (h : Nat) :
    ∃ J : ∀ M : Uniform.Model, Gear M, Gear.Effective J ∧ J fullModel = gearNat h := by
  obtain ⟨c⟩ := gearPrograms h
  exact ⟨c.family, c.effective, c.standard⟩

#print axioms Gear.Effective.readable
#print axioms gears

end TR0.LowerBound
