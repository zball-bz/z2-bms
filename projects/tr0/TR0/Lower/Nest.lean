import TR0.Lower.Gear
import TR0.Lower.Vectors

/-!
# Internal finite-word nested-branch codes

Defines the structure `Nest M` of internal nested-branch word operations on
the number domain of a model `M` (header mixing with `barCode`, diagonal
insertion map, and iterated branch grafting), its standard realization
`nestNat` on `fullModel`, the uniform family abbreviation `Nest.Family`, the
uniform arithmeticity predicate `Nest.Effective`, the fixed-context graph
readability class `Nest.Readable`, the localization theorem
`Nest.Effective.readable`, the existence theorem `nests` via
`Uniform.functionCode`, and the extended arithmetic tactic macro `nest_numeric`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num)
open BMSBounds.ColumnDescent (Context)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Scene FunctionCode functionCode pack pack_val
  pack2 pack5 term specialize)
open Encodable (encode)

/-- Internal nested-branch word operations on the number domain of `M`:
header mixing with a bar code, diagonal index insertion, and iterated branch
grafting. -/
structure Nest (M : Uniform.Model) where
  tall : Num M → Num M → Num M
  ins : Num M → Num M
  run : Num M → Num M → Num M → Num M → Num M → Num M

/-- A uniform choice of nested-branch operations across all models. -/
abbrev Nest.Family := ∀ M : Uniform.Model, Nest M

/-- Concrete nested-branch operations on `fullModel` at height parameter `h`. -/
def nestNat (h : Nat) : Nest fullModel where
  tall d f := Word.mix h f (barCode h d)
  ins d := Word.insert d (d + 1)
  run B d l a m := encode (Word.branches (Word.word B) d l a m)

/-- Uniform arithmetic definability of a family of nested-branch operations
across all models and uniform scenes. -/
structure Nest.Effective (N : Nest.Family) : Prop where
  tall : ∀ {C : Scene} {i j}, C.Val i → C.Val j →
    C.Val (fun M s => (N M).tall (i M s) (j M s))
  ins : ∀ {C : Scene} {i}, C.Val i →
    C.Val (fun M s => (N M).ins (i M s))
  run : ∀ {C : Scene} {i j k l m},
    C.Val i → C.Val j → C.Val k → C.Val l → C.Val m →
    C.Val (fun M s => (N M).run (i M s) (j M s) (k M s) (l M s) (m M s))

/-- Fixed-context arithmetic readability of the graphs of a `Nest`'s operations
on `ColumnDescent.Context.Tm` arguments (with the result argument last). -/
class Nest.Readable {M : Uniform.Model} (N : Nest M) : Prop where
  tall : ∀ {C : Context M} {a b z}, C.Tm a → C.Tm b → C.Tm z →
    C.Ar (fun x => N.tall (a x) (b x) = z x)
  ins : ∀ {C : Context M} {a z}, C.Tm a → C.Tm z →
    C.Ar (fun x => N.ins (a x) = z x)
  run : ∀ {C : Context M} {a b c d e z},
    C.Tm a → C.Tm b → C.Tm c → C.Tm d → C.Tm e → C.Tm z →
    C.Ar (fun x => N.run (a x) (b x) (c x) (d x) (e x) = z x)

/-- Any uniformly effective nested-branch family is readable in every model. -/
theorem Nest.Effective.readable {N : Nest.Family} (e : Nest.Effective N) (M : Uniform.Model) :
    Nest.Readable (N M) := by
  constructor
  · intro C _ _ _ hi hj hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨j, ej⟩ := hj
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ej, ez] using
      specialize C ((e.tall (term i) (term j)).eq (term z))
  · intro C _ _ hi hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ez] using
      specialize C ((e.ins (term i)).eq (term z))
  · intro C _ _ _ _ _ _ hi hj hk hl hm hz
    obtain ⟨i, ei⟩ := hi
    obtain ⟨j, ej⟩ := hj
    obtain ⟨k, ek⟩ := hk
    obtain ⟨l, el⟩ := hl
    obtain ⟨m, em⟩ := hm
    obtain ⟨z, ez⟩ := hz
    simpa only [ei, ej, ek, el, em, ez] using
      specialize C ((e.run (term i) (term j) (term k) (term l) (term m)).eq (term z))

private theorem replicate_pr (k : ℕ) : Primrec (fun a : ℕ => List.replicate k a) := by
  apply (Primrec.list_map (Primrec.const (List.range k)) Primrec.fst.to₂).of_eq
  intro a
  simp [List.map_const']

private theorem bar_pr (h : ℕ) : Primrec (barCode h) :=
  Primrec.encode.comp ((replicate_pr (h + 1)).comp Primrec.succ)

private theorem tall_pr (h : ℕ) :
    Primrec (fun x : ℕ × ℕ => Word.mix h x.2 (barCode h x.1)) :=
  Word.mix_pr (Primrec.const h) Primrec.snd ((bar_pr h).comp Primrec.fst)

private theorem ins_pr : Primrec (fun d : ℕ => Word.insert d (d + 1)) :=
  Word.insert_pr.comp Primrec.id Primrec.succ

private theorem run_pr :
    Primrec (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      encode (Word.branches (Word.word x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) :=
  Primrec.encode.comp
    (Word.branches_pr
      (Word.readWord.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private structure NestPrograms (h : Nat) where
  tall : FunctionCode (fun x : ℕ × ℕ => Word.mix h x.2 (barCode h x.1))
  ins : FunctionCode (fun d : ℕ => Word.insert d (d + 1))
  run : FunctionCode (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
    encode (Word.branches (Word.word x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))

private theorem nestPrograms (h : Nat) : Nonempty (NestPrograms h) := by
  obtain ⟨a⟩ := functionCode (tall_pr h)
  obtain ⟨b⟩ := functionCode ins_pr
  obtain ⟨c⟩ := functionCode run_pr
  exact ⟨a, b, c⟩

private noncomputable def NestPrograms.family {h : Nat} (c : NestPrograms h) : Nest.Family :=
  fun M =>
    { tall := fun i j => c.tall.op M (pack i j)
      ins := fun i => c.ins.op M i
      run := fun i j k l m => c.run.op M (pack i (pack j (pack k (pack l m)))) }

private theorem NestPrograms.effective {h : Nat} (c : NestPrograms h) :
    Nest.Effective c.family where
  tall hi hj := c.tall.val (pack_val hi hj)
  ins hi := c.ins.val hi
  run hi hj hk hl hm := c.run.val (pack_val hi (pack_val hj (pack_val hk (pack_val hl hm))))

private theorem NestPrograms.standard {h : Nat} (c : NestPrograms h) :
    c.family fullModel = nestNat h := by
  rw [family, nestNat, Nest.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    rw [pack2]
    exact c.tall.std (i, j)
  · funext i
    exact c.ins.std i
  · funext i j k l m
    rw [pack5]
    exact c.run.std (i, j, k, l, m)

/-- Existence of a uniformly effective nested-branch family matching `nestNat h`
on `fullModel`. -/
theorem nests (h : Nat) :
    ∃ N : Nest.Family, Nest.Effective N ∧ N fullModel = nestNat h := by
  obtain ⟨c⟩ := nestPrograms h
  exact ⟨c.family, c.effective, c.standard⟩

/-- Reusable uniform-arithmeticity tactic extending `gear_numeric` with
`Nest.Effective` witnesses. -/
macro "nest_numeric" e:ident j:ident t:ident a:ident : tactic => `(tactic|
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
    | apply TR0.LowerBound.Nest.Effective.tall $a
    | apply TR0.LowerBound.Nest.Effective.ins $a
    | apply TR0.LowerBound.Nest.Effective.run $a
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

#print axioms Nest.Effective.readable
#print axioms nests

end TR0.LowerBound
