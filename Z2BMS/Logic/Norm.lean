import Z2BM4.Equality
import Z2BM4.Source.Foundation.Logic.FirstOrder.Completeness.StrongCompleteness
import Z2BM4.Source.Foundation.Automation.SyntaxNatCoding

/-!
# Shared well-order norm for theories in the two-sorted arithmetic signature

Generalizes `Z2BM4.Presentation` and `Z2BM4.z2Ordinal` from `Z2` to an arbitrary
`T : Theory sig`, keeping `Presentation T` free of soundness proofs, extra `Z2`
derivations, guards, or well-order assumptions.

Also provides Henkin strong completeness (`derive`) in the style of
`Z2BM4.NativeCompleteness` for arbitrary `T : Theory sig`.
-/

namespace Z2BMS.Logic

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge

/-- An arithmetic, recursive, transitive, total linear order presentation on `ℕ`
equipped with a `T`-derivation of its minimum principle. -/
structure Presentation (T : Theory sig) where
  formula : Item1IntrinsicSevenChallenger.FormulaR
  arithmetic : Item1IntrinsicArithmeticLeaves.Arithmetic formula
  recursive : ComputablePred (fun p : Nat × Nat => Z2BM4.interprets formula p.1 p.2)
  transitive : ∀ {x y z}, Z2BM4.interprets formula x y → Z2BM4.interprets formula y z →
    Z2BM4.interprets formula x z
  comparable : ∀ x y, x = y ∨ Z2BM4.interprets formula x y ∨ Z2BM4.interprets formula y x
  derivation : HilbertDerivation T [] (Item1IntrinsicSevenChallenger.sentence formula)

/-- The binary relation on `ℕ` interpreted by a presentation. -/
abbrev Presentation.lt {T : Theory sig} (p : Presentation T) :=
  Z2BM4.interprets p.formula

/-- Any presentation of a theory modeled by `fullModel` is well-founded, by
Hilbert soundness of its minimum-principle derivation. -/
theorem Presentation.wellFounded {T : Theory sig} (p : Presentation T)
    (sound : Theory.Models fullModel T) : WellFounded p.lt := by
  have valid := p.derivation.sound sound Env.empty
  have minimum := (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership
    p.formula fullModel).mp ((Item1CounterexampleSource.satisfies_iff_minimumSentence
    language.toMembership p.formula fullModel).mpr valid)
  have least : ∀ P : Nat → Prop, (∃ n, P n) → ∃ x, P x ∧ ∀ y, p.lt y x → ¬ P y := minimum
  constructor
  intro n
  apply Classical.byContradiction
  intro bad
  obtain ⟨x, hx, none⟩ := least (fun i => ¬ Acc p.lt i) ⟨n, bad⟩
  apply hx
  exact Acc.intro _ fun y hy => Classical.byContradiction (none y hy)

private theorem isWellOrderOf {α : Type} {r : α → α → Prop} (wf : WellFounded r)
    (total : ∀ x y, x = y ∨ r x y ∨ r y x) : IsWellOrder α r where
  wf := wf
  trichotomous x y noXY noYX := (total x y).resolve_right (fun cases => cases.elim noXY noYX)

/-- Well-order structure on `ℕ` induced by a presentation of a sound theory. -/
theorem Presentation.isWellOrder {T : Theory sig} (p : Presentation T)
    (sound : Theory.Models fullModel T) : IsWellOrder Nat p.lt :=
  isWellOrderOf (p.wellFounded sound) p.comparable

/-- The order type of a presentation under soundness of `T` in `fullModel`. -/
noncomputable def Presentation.type {T : Theory sig} (p : Presentation T)
    (sound : Theory.Models fullModel T) : Ordinal.{0} :=
  letI := p.isWellOrder sound
  Ordinal.type p.lt

/-- The supremum of order types of all `T`-provable recursive arithmetic
presentations on `ℕ`. -/
noncomputable def norm (T : Theory sig) (sound : Theory.Models fullModel T) : Ordinal.{0} :=
  ⨆ p : Presentation T, p.type sound

/-- Every presentation's order type lies at or below `norm T sound`. -/
theorem presentation_le {T : Theory sig} (p : Presentation T)
    (sound : Theory.Models fullModel T) : p.type sound ≤ norm T sound :=
  Ordinal.le_iSup (fun q : Presentation T => q.type sound) p

/-- Upper-bound characterization of `norm T sound`. -/
theorem norm_le_iff {T : Theory sig} (sound : Theory.Models fullModel T) {o : Ordinal.{0}} :
    norm T sound ≤ o ↔ ∀ p : Presentation T, p.type sound ≤ o :=
  ⟨fun h p => (presentation_le p sound).trans h, Ordinal.iSup_le⟩

/-- Transport a Hilbert derivation along an axiom inclusion `T₁ ⊆ T₂`. -/
def mapDerivation {T₁ T₂ : Theory sig}
    (incl : ∀ {s : Sentence sig}, T₁ s → T₂ s)
    {free : SortContext sig} {φ : OpenFormula sig free} :
    HilbertDerivation T₁ free φ → HilbertDerivation T₂ free φ
  | .logical_axiom ax => .logical_axiom ax
  | .theory_axiom hs => .theory_axiom (incl hs)
  | .modus_ponens d₁ d₂ => .modus_ponens (mapDerivation incl d₁) (mapDerivation incl d₂)
  | .forall_generalization d => .forall_generalization (mapDerivation incl d)
  | .free_strengthening d => .free_strengthening (mapDerivation incl d)
  | .free_substitution subst d => .free_substitution subst (mapDerivation incl d)

/-- Transport a presentation along any map of sentence derivations, preserving
the formula and order witnesses verbatim. -/
def Presentation.map {T₁ T₂ : Theory sig}
    (f : ∀ {s : Sentence sig}, HilbertDerivation T₁ [] s → HilbertDerivation T₂ [] s)
    (p : Presentation T₁) : Presentation T₂ where
  formula := p.formula
  arithmetic := p.arithmetic
  recursive := p.recursive
  transitive := p.transitive
  comparable := p.comparable
  derivation := f p.derivation

/-- Monotonicity of `norm` along any map of sentence derivations. -/
theorem norm_mono_of_map {T₁ T₂ : Theory sig}
    (sound₁ : Theory.Models fullModel T₁)
    (sound₂ : Theory.Models fullModel T₂)
    (f : ∀ {s : Sentence sig}, HilbertDerivation T₁ [] s → HilbertDerivation T₂ [] s) :
    norm T₁ sound₁ ≤ norm T₂ sound₂ := by
  rw [norm_le_iff]
  intro p
  exact presentation_le (p.map f) sound₂

/-- Monotonicity of `norm` along axiom inclusion `T₁ ⊆ T₂`. -/
theorem norm_mono {T₁ T₂ : Theory sig}
    (incl : ∀ {s : Sentence sig}, T₁ s → T₂ s)
    (sound₁ : Theory.Models fullModel T₁)
    (sound₂ : Theory.Models fullModel T₂) :
    norm T₁ sound₁ ≤ norm T₂ sound₂ :=
  norm_mono_of_map sound₁ sound₂ (mapDerivation incl)

/-- Forward witness mapping from `Presentation Z2` to `Z2BM4.Presentation`. -/
def Presentation.toZ2BM4 (p : Presentation Z2) : Z2BM4.Presentation where
  formula := p.formula
  arithmetic := p.arithmetic
  recursive := p.recursive
  transitive := p.transitive
  comparable := p.comparable
  derivation := p.derivation

/-- Backward witness mapping from `Z2BM4.Presentation` to `Presentation Z2`. -/
def Presentation.ofZ2BM4 (p : Z2BM4.Presentation) : Presentation Z2 where
  formula := p.formula
  arithmetic := p.arithmetic
  recursive := p.recursive
  transitive := p.transitive
  comparable := p.comparable
  derivation := p.derivation

/-- At `T = Z2`, `norm` equals `Z2BM4.z2Ordinal`. -/
theorem norm_z2 : norm Z2 fullModel_models = Z2BM4.z2Ordinal := by
  apply le_antisymm
  · rw [norm_le_iff]
    intro p
    exact Ordinal.le_iSup (fun q : Z2BM4.Presentation => Ordinal.type q.lt) p.toZ2BM4
  · apply Ordinal.iSup_le
    intro p
    exact presentation_le (Presentation.ofZ2BM4 p) fullModel_models

private def symbols : YesMetaZFC.Automation.SyntaxNatCoding.SymbolCoding sig where
  sort := ⟨fun s => match s with | .num => 0 | .set => 1, by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  function := ⟨fun f => match f with | .zero => 0 | .succ => 1 | .add => 2 | .mul => 3, by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  relation := ⟨fun _ => 0, by intro a b _; cases a; cases b; rfl⟩

/-- Henkin completeness for an arbitrary theory in the two-sorted arithmetic
signature, following `Z2BM4.NativeCompleteness.derive`. -/
noncomputable def derive {T : Theory sig} {s : Sentence sig}
    (entails : ∀ M : Structure.{0, 0, 0, 0} sig, Theory.Models M T → s.TrueIn M) :
    HilbertDerivation T [] s :=
  Classical.choice
    (Completeness.strong_completeness
      (YesMetaZFC.Automation.SyntaxNatCoding.schedule symbols) entails)

end Z2BMS.Logic
