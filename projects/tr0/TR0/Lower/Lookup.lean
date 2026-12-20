import TR0.Calibration
import Ramified.First

/-!
# Transfinite recursion solutions for agenda lookup complements

Inside an arbitrary model `M` of `TR0.theory n` with `1 ≤ n` (with no
external well-foundedness or standardness assumption), we instantiate the
literal transfinite recursion scheme `TR0.scheme` to tabulate the complement
of feasibility for `BMSBounds.Ramified.First.agenda` along any internal
strict well-order `(D, R)`, passing both a test-oracle parameter `X : Real M`
and an independent constant parameter `P : Real M` paired with the recursion
history `Y : Real M` as `mix (bits P) (bits Y)`.

Main results:
- `lookupContext X P`: the `ColumnDescent.Context M` matching `TR0.evalOp` for
  parameters `X P : Real M`, with free context `[N, N, S, S, S]` ordered
  `i, bit, Y, P, X`.
- `lookupOp_univ`: shows `lookupOp X P a` is `BMSBounds.Ramified.Univ` of
  height `1` over `lookupContext X P`, via `mixAr`, `First.feasibleSigma`, two
  applications of `Proj.num`, `Proj.both`, `Proj.ar`, and `Proj.neg`.
- `exists_lookup_solution`: lowers the operator from height `1` to `n` via
  `TR0.prefix_mono` (iterated `BMSBounds.Prefix.weaken`) and invokes
  `TR0.models_iff` to produce a single `H : Real M` with
  `Solution D R (lookupOp X P a) H`.
- `previous_unique`, `lookup_column_iff`, `lookup_table_of_solution`: for each
  `i ∈ D` and `Y` satisfying `Previous D R H i Y`, deduces uniqueness of `Y`
  from base extensionality, recovers feasibility of
  `agenda (bits X) (mix (bits P) (bits Y)) a` from `¬ column H i (pair t c)`
  via `FragmentPairing.injective`, and links it to `First.lookup` (via
  `present_mix`) without choosing a fresh history `H`.
- `exists_column_complement`, `exists_column_complement_table`,
  `exists_lookup_table_complement`: constructs coded complement reals and a
  single global complement table `K : Real M` whose columns `part (bits K) i`
  directly realize the agenda lookup tables at every stage `i ∈ D`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column pair)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.Ramified (Exist Univ Proj mix mixAr present_mix)
open BMSBounds.Ramified.First (agenda feasibleSigma)

variable {M : Structure.{0, 0, 0, 0} sig}

/-- The `Π¹₁` recursion operator whose value at `(i, bit, Y)` asserts that
`bit` is not a pair `(t, c)` feasible for
`agenda (bits X) (mix (bits P) (bits Y)) a`. -/
def lookupOp (X P : Real M) (a : RelativeChains.Program)
    (_i bit : Num M) (Y : Real M) : Prop :=
  ¬ ∃ t c : Num M, bit = pair t c ∧
    (agenda (bits X) (mix (bits P) (bits Y)) a).feasible t c

/-- Parameter context matching `TR0.evalOp` for parameters `X P : Real M`:
domain entries `(i, bit, Y)` with free context `[N, N, S, S, S]`, pushing
`X`, `P`, `Y`, `bit`, `i` in that order. -/
def lookupContext (X P : Real M) : Context M where
  D := Num M × Num M × Real M
  B := []
  F := [N, N, S, S, S]
  atEnv p :=
    ((((Env.empty (M := M)).pushFree (sort := S) X).pushFree (sort := S) P).pushFree
      (sort := S) p.2.2).pushFree (sort := N) p.2.1 |>.pushFree (sort := N) p.1

/-- `lookupOp X P a` is `Univ` of height `1` in `lookupContext X P`. -/
theorem lookupOp_univ {n : Nat} (hm : Theory.Models M (TR0.theory n))
    (X P : Real M) (a : RelativeChains.Program) :
    Univ (lookupContext X P) 1 (fun p => lookupOp X P a p.1 p.2.1 p.2.2) := by
  let C := lookupContext X P
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  let bitTm : C.Tm (fun p => p.2.1) := ⟨.fvar (.there .here), fun _ => rfl⟩
  let xV : C.V (fun _ => bits X) :=
    V.ofTerm (C := C) (.fvar (.there (.there (.there (.there .here)))))
  let pV : C.V (fun _ => bits P) :=
    V.ofTerm (C := C) (.fvar (.there (.there (.there .here))))
  let yV : C.V (fun p => bits p.2.2) :=
    V.ofTerm (C := C) (.fvar (.there (.there .here)))
  let pyV : C.V (fun p => mix (bits P) (bits p.2.2)) := mixAr pV yV
  let tTm : C.more.more.Tm (fun q => q.1.2) := (Tm.last C).wk
  let cTm : C.more.more.Tm (fun q => q.2) := Tm.last C.more
  have hfeas :
      Exist C.more.more 1 (fun q =>
        (agenda (bits X) (mix (bits P) (bits q.1.1.2.2)) a).feasible q.1.2 q.2) :=
    feasibleSigma xV.wk.wk pyV.wk.wk tTm cTm
  have heq :
      Exist C.more.more 1 (fun q => q.1.1.2.1 = pair q.1.2 q.2) :=
    Proj.ar (Ar.eq bitTm.wk.wk (tTm.pair cTm))
  have hex :
      Exist C 1 (fun p =>
        ∃ t c : Num M, p.2.1 = pair t c ∧
          (agenda (bits X) (mix (bits P) (bits p.2.2)) a).feasible t c) :=
    Proj.num hm' (Proj.num hm' (heq.both hfeas))
  exact hex.neg

/-- Derive a single transfinite recursion solution `H : Real M` for
`lookupOp X P a` along any internal strict well-order `(D, R)` from the native
recursion schema in `TR0.theory n` (`1 ≤ n`). -/
theorem exists_lookup_solution {n : Nat} (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (D R X P : Real M) (hwo : InternalWO D R) (a : RelativeChains.Program) :
    ∃ H : Real M, Solution D R (lookupOp X P a) H := by
  obtain ⟨opF, ok1, hsat⟩ := lookupOp_univ hm X P a
  have okn : BMSBounds.Prefix true n opF := TR0.prefix_mono hn ok1
  let η : Env M [] [S, S] :=
    ((Env.empty (M := M)).pushFree (sort := S) X).pushFree (sort := S) P
  obtain ⟨H, hrange, hstage⟩ := ((TR0.models_iff n).mp hm).2 opF okn η D R hwo
  refine ⟨H, hrange, fun i hi => ?_⟩
  obtain ⟨Y, hprev, hcol⟩ := hstage i hi
  exact ⟨Y, hprev, fun bit => (hcol bit).trans (hsat (i, bit, Y))⟩

/-- `Previous D R H i` uniquely determines its coding real by base
extensionality. -/
theorem previous_unique {n : Nat} (hm : Theory.Models M (TR0.theory n))
    {D R H Y₁ Y₂ : Real M} {i : Num M}
    (h₁ : Previous D R H i Y₁) (h₂ : Previous D R H i Y₂) : Y₁ = Y₂ :=
  ((TR0.models_iff n).mp hm).1 _ .extensionality Y₁ Y₂
    (fun c => (h₁ c).trans (h₂ c).symm)

/-- At every stage `i ∈ D` of a `lookupOp X P a` solution `H`, the complement
of column `i` on paired coordinates computes feasibility for
`mix (bits P) (bits Y)` where `Y` is the `Previous` set. -/
theorem lookup_column_iff {n : Nat} (hm : Theory.Models M (TR0.theory n))
    {D R X P H Y : Real M} {a : RelativeChains.Program}
    (hsol : Solution D R (lookupOp X P a) H) {i : Num M} (hi : member i D)
    (hprev : Previous D R H i Y) (t c : Num M) :
    ¬ column H i (pair t c) ↔
      (agenda (bits X) (mix (bits P) (bits Y)) a).feasible t c := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  obtain ⟨Y₀, hprev₀, hcol₀⟩ := hsol.2 i hi
  have hY : Y = Y₀ := previous_unique hm hprev hprev₀
  subst hY
  rw [hcol₀ (pair t c)]
  unfold lookupOp
  constructor
  · intro hnn
    by_contra hnot
    apply hnn
    rintro ⟨t', c', heq, hf⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm' heq
    exact hnot hf
  · intro hf hno
    exact hno ⟨t, c, rfl, hf⟩

/-- For any solution `H` of `lookupOp X P a`, any `i ∈ D`, and any `Y` with
`Previous D R H i Y`, there is a lookup table `V'` for
`agenda (bits X) (mix (bits P) (bits Y)) a` agreeing on all pairs with the
complement of column `i` of `H`. -/
theorem lookup_table_of_solution {n : Nat} (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    {D R X P H Y : Real M} {a : RelativeChains.Program}
    (hsol : Solution D R (lookupOp X P a) H) {i : Num M} (hi : member i D)
    (hprev : Previous D R H i Y) :
    ∃ V', (agenda (bits X) (mix (bits P) (bits Y)) a).Table V' ∧
      ∀ t c, RelativeChains.graph V' t c ↔ ¬ column H i (pair t c) := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  obtain ⟨V', htab⟩ :=
    BMSBounds.Ramified.First.lookup hm' hn ⟨X, rfl⟩
      (present_mix hm' ⟨P, rfl⟩ ⟨Y, rfl⟩) a
  refine ⟨V', htab, fun t c => ?_⟩
  exact (htab.read t c).trans (lookup_column_iff hm hsol hi hprev t c).symm

/-- Existence of a coded complement `W : Real M` of column `i` of `H : Real M`. -/
theorem exists_column_complement {n : Nat} (hm : Theory.Models M (TR0.theory n))
    (H : Real M) (i : Num M) :
    ∃ W : Real M, (∀ bit, member bit W ↔ ¬ column H i bit) ∧
      ∀ t c, RelativeChains.graph (bits W) t c ↔ ¬ column H i (pair t c) := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  obtain ⟨C, ⟨z⟩, hH, _, hi, _, _, _⟩ := Context.parameters H H i i i i
  obtain ⟨W, hW⟩ :=
    Context.line (C := C) hm' z (fun bit => ¬ column H i bit)
      (Ar.neg (hH.wk.atTm (hi.wk.pair (Tm.last C))))
  exact ⟨W, hW, fun t c => hW (pair t c)⟩

/-- Existence of a single coded table `K : Real M` whose `i`-th column is the
complement of the `i`-th column of `H : Real M`. -/
theorem exists_column_complement_table {n : Nat} (hm : Theory.Models M (TR0.theory n))
    (H : Real M) :
    ∃ K : Real M, (∀ i bit, column K i bit ↔ ¬ column H i bit) ∧
      ∀ i t c, RelativeChains.graph (part (bits K) i) t c ↔ ¬ column H i (pair t c) := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  let z0 := Z2BM4.DiagramColumns.zero M
  obtain ⟨C, ⟨z⟩, hH, _, _, _, _, _⟩ := Context.parameters H H z0 z0 z0 z0
  obtain ⟨K, hK⟩ :=
    Context.tab₂ (C := C) hm' z (fun i bit => ¬ column H i bit)
      (Ar.neg (hH.wk.wk.wk.atTm ((Tm.last C.more).wk.pair (Tm.last C.more.more))))
  exact ⟨K, hK, fun i t c => hK i (pair t c)⟩

/-- Combined recursion solution `H : Real M` and global coded column-complement
table `K : Real M`: at every stage `i ∈ D` and its `Previous` real `Y`,
`part (bits K) i` is directly a lookup table for
`agenda (bits X) (mix (bits P) (bits Y)) a` matching
`¬ column H i (pair t c)`. -/
theorem exists_lookup_table_complement {n : Nat} (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (D R X P : Real M) (hwo : InternalWO D R) (a : RelativeChains.Program) :
    ∃ H K : Real M, Solution D R (lookupOp X P a) H ∧
      (∀ i bit, column K i bit ↔ ¬ column H i bit) ∧
      ∀ i Y, member i D → Previous D R H i Y →
        (agenda (bits X) (mix (bits P) (bits Y)) a).Table (part (bits K) i) ∧
        ∀ t c, RelativeChains.graph (part (bits K) i) t c ↔ ¬ column H i (pair t c) := by
  obtain ⟨H, hsol⟩ := exists_lookup_solution hm hn D R X P hwo a
  obtain ⟨K, hK, hKgraph⟩ := exists_column_complement_table hm H
  refine ⟨H, K, hsol, hK, fun i Y hi hprev => ?_⟩
  obtain ⟨W, hW, _⟩ := exists_column_complement hm H i
  obtain ⟨V', htab, _⟩ := lookup_table_of_solution hm hn hsol hi hprev
  have hreal : BMSBounds.ColumnDescent.Present (part (bits K) i) :=
    ⟨W, funext fun bit => propext ((hW bit).trans (hK i bit).symm)⟩
  have hread : ∀ t c,
      RelativeChains.graph (part (bits K) i) t c ↔
        (agenda (bits X) (mix (bits P) (bits Y)) a).feasible t c :=
    fun t c => (hKgraph i t c).trans (lookup_column_iff hm hsol hi hprev t c)
  exact ⟨⟨hreal, hread, htab.start, htab.total⟩, hKgraph i⟩

end TR0.LowerBound
