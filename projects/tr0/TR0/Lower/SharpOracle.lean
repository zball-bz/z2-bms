import TR0.Lower.Action
import TR0.Lower.SharpLaws
import Forest.Protected

/-!
# Uniformly arithmetical oracle for the sharpened forest algebra

Upgrades the chosen `BMSBounds.Forest.Uniform.Programs.ops` algebra by replacing
only its `step` field with `openStepCode`, keeping every other operation
definitionally equal to the baseline `Programs.ops`.

Provides:
- `sharp_effective : Uniform.Effective sharpOps`
- `sharp_standard : sharpOps fullModel = sharpGround`
- `sharp_protect (h : Nat) : Uniform.Guard (fun M => Rules (sharpOps M) h)`
- `sharp_zero`: definitional agreement of `(sharpOps M).step (zero M)` with
  `sharpAction.step M`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds.Forest

/-- Chosen baseline primitive recursive programs for all non-`step` operations. -/
noncomputable def sharpPrograms : Uniform.Programs :=
  Classical.choice Uniform.programs

/-- Uniform forest algebra upgrading `sharpPrograms.ops` with `openStepCode`
for `step` and leaving every other field definitionally unchanged. -/
noncomputable def sharpOps : Uniform.Algebra := fun M =>
  { sharpPrograms.ops M with
    step := fun d g z => openStepCode.op M (Uniform.pack d (Uniform.pack g z)) }

/-- Uniform arithmeticity of every field of `sharpOps`. -/
theorem sharp_effective : Uniform.Effective sharpOps where
  nil := sharpPrograms.effective.nil
  valid := sharpPrograms.effective.valid
  edge := sharpPrograms.effective.edge
  join := sharpPrograms.effective.join
  node := sharpPrograms.effective.node
  emb := sharpPrograms.effective.emb
  idx := sharpPrograms.effective.idx
  move := sharpPrograms.effective.move
  step hi hj hk := openStepCode.ar (Uniform.pack_val hi (Uniform.pack_val hj hk))
  hole := sharpPrograms.effective.hole
  atTime := sharpPrograms.effective.atTime

/-- In the standard model, `sharpOps` coincides with `sharpGround`. -/
theorem sharp_standard : sharpOps fullModel = sharpGround := by
  have hstep :
      (fun d g z => openStepCode.op fullModel (Uniform.pack d (Uniform.pack g z))) =
        (fun d g z => SharpStep d (Word.word g) (Word.word z)) :=
    funext fun d => funext fun g => funext fun z => propext (openStepCode_std d g z)
  dsimp only [sharpOps, sharpGround]
  rw [sharpPrograms.standard, hstep]

/-- Real arithmetic guard witnessing `Rules (sharpOps M) h` for every height `h`. -/
theorem sharp_protect (h : Nat) : Uniform.Guard (fun M => Rules (sharpOps M) h) :=
  Uniform.protectRules sharp_effective (sharp_standard.symm ▸ sharp_rules h)

/-- Real arithmetic guard witnessing that depth-`0` steps of `sharpOps` agree
with `sharpAction.step` (definitionally, since `sharpStepCode` specializes
`openStepCode` at `DiagramColumns.zero`). -/
theorem sharp_zero :
    Uniform.Guard (fun M => ∀ g z,
      (sharpOps M).step (DiagramColumns.zero M) g z ↔ sharpAction.step M g z) :=
  Uniform.Guard.ofTrue fun _ _ _ => Iff.rfl

end TR0.LowerBound
