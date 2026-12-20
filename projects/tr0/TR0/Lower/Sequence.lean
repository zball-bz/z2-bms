import TR0.Lower.Lookup
import TR0.Lower.Decode

/-!
# Uniform internal sequence of first-level reflection models

Inside any model `M` of `TR0.theory n` with `1 ≤ n`, combines the single
program from `BMSBounds.Ramified.First.program`, the single global lookup
complement table from `exists_lookup_table_complement`, and the deterministic
decoder `recover` from `TR0.Lower.Decode` via a single parameterized `Σ¹₁`
comprehension (`Proj.collect`) to obtain a single coded sequence `U : Real M`
without external choice over nonstandard columns.

Main results:
- `recover_exist`: shows `recover (f p) (z p)` is `Exist` of height `1` in any
  context `C` with `C.V f` and `C.Tm z`, expanding `recover` and
  `Problem.digit` into numeric witnesses around `Problem.reachSigma`.
- `exists_recover_sequence`: for any `K : Real M`, constructs a single
  `U : Real M` with `∀ i, part (bits U) i = recover (part (bits K) i)` via
  `∃ i z, c = pair i z ∧ recover (part (bits K) i) z`.
- `exists_first_sequence_with_table`: for any internal strict well-order
  `(D, R)`, test parameter `X : Real M`, and independent constant parameter
  `P : Real M`, produces one program `a` and reals `H K U : Real M` satisfying
  the recursion solution for `lookupOp X P a`, global complement relation,
  columnwise equality with `recover`, lookup table witnesses for
  `agenda (bits X) (mix (bits P) (bits Y)) a` at every `Previous` real `Y`,
  stagewise ownership of `bits P` (via `fst`) and `bits Y` (via `snd`), and
  all first-level reflection properties at every stage `i ∈ D`.
- `exists_first_sequence`: projects `exists_first_sequence_with_table` to
  `H U : Real M` with the stagewise reflection properties, `bits P` ownership,
  and `Previous` ownership.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair zero succ)
open FormalEndpoint (number)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present Context)
open BMSBounds.ColumnDescent.Context (Tm)
open BMSBounds.RelativeChains (graph Program eligible)
open BMSBounds.Ramified (Exist Proj Correct Saturates mix fst_mix snd_mix present_rich)
open BMSBounds.Ramified.First (agenda dataTime testsTask Problem)

variable {M : Structure.{0, 0, 0, 0} sig}

/-- `recover (f p) (z p)` is `Exist` of height `1` in any context `C`
providing a set column `f` and a numeric term `z`, by expanding `recover` and
`Problem.digit` into numeric witnesses around `Problem.reachSigma`. -/
theorem recover_exist {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {C : Context M} {f : C.D → Bits M} {z : C.D → Num M}
    (hV : C.V f) (hz : C.Tm z) :
    Exist C 1 (fun p => recover (f p) (z p)) := by
  unfold recover Problem.digit
  apply Proj.num hm
  apply Proj.num hm
  apply Proj.both
  · exact Proj.ar (Context.Ar.eq hz.wk.wk ((Tm.last C).wk.pair (Tm.last C.more)))
  apply Proj.num hm
  apply Proj.num hm
  let jTm := (Tm.last C).wk.wk.wk
  let kTm := (Tm.last C.more).wk.wk
  let tTm := (Tm.last C.more.more).wk
  let aTm := Tm.last C.more.more.more
  let z0Tm := Tm.zero C.more.more.more.more
  let jkTm := jTm.pair (z0Tm.pair kTm)
  let dtTm := jkTm.succ.pair jkTm.succ.succ
  exact Problem.reachSigma hV.wk.wk.wk.wk dtTm.succ (aTm.pair (z0Tm.pair tTm))

/-- Uniform internal decoding sequence: for any global table `K : Real M`,
`Σ¹₁` comprehension (`Proj.collect`) yields a single `U : Real M` whose `i`-th
column equals `recover (part (bits K) i)` for every `i : Num M` (including
nonstandard indices), without external choice. -/
theorem exists_recover_sequence {n : Nat} (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (K : Real M) :
    ∃ U : Real M, ∀ i, part (bits U) i = recover (part (bits K) i) := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  let z0 := zero M
  obtain ⟨C, ⟨x0⟩, hK, _, _, _, _, _⟩ := Context.parameters K K z0 z0 z0 z0
  have hEx : Exist C.more 1 (fun p => ∃ i z, p.2 = pair i z ∧ recover (part (bits K) i) z) := by
    apply Proj.num hm'
    apply Proj.num hm'
    let cTm := (Tm.last C).wk.wk
    let iTm := (Tm.last C.more).wk
    let zTm := Tm.last C.more.more
    apply Proj.both
    · exact Proj.ar (Context.Ar.eq cTm (iTm.pair zTm))
    exact recover_exist hm' (hK.wk.wk.wk.part iTm) zTm
  obtain ⟨U, hU⟩ := Proj.collect hm' hn hEx x0
  refine ⟨U, fun i => funext fun z => propext ?_⟩
  change member (pair i z) U ↔ recover (part (bits K) i) z
  rw [hU (pair i z)]
  constructor
  · rintro ⟨i', z', heq, hr⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm' heq
    exact hr
  · intro hr
    exact ⟨i, z, rfl, hr⟩

/-- Stronger uniform internal sequence theorem retaining the single program `a`,
the recursion solution `H`, the global complement table `K`, the exact
columnwise equality `part (bits U) i = recover (part (bits K) i)`, the global
complement relation between `K` and `H`, stagewise ownership of `bits P`, and
the lookup table witness and `bits Y` ownership for every `Previous` real `Y`
at each stage `i ∈ D` (for subsequent nesting). -/
theorem exists_first_sequence_with_table {n : Nat}
    (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (D R X P : Real M) (hwo : InternalWO D R) :
    ∃ (a : Program) (H K U : Real M),
      testsTask (bits X) a ∧
      Solution D R (lookupOp X P a) H ∧
      (∀ i bit, column K i bit ↔ ¬ column H i bit) ∧
      (∀ i, part (bits U) i = recover (part (bits K) i)) ∧
      ∀ i, member i D →
        Present (part (bits U) i) ∧
        eligible (bits X) (part (bits U) i) ∧
        Correct (bits X) 1 Present (part (bits U) i) ∧
        Saturates (bits X) 1 (owns (part (bits U) i)) Present ∧
        owns (part (bits U) i) (bits P) ∧
        (∀ Y : Real M, Previous D R H i Y →
          (agenda (bits X) (mix (bits P) (bits Y)) a).Table (part (bits K) i) ∧
          (∀ t c, graph (part (bits K) i) t c ↔ ¬ column H i (pair t c)) ∧
          owns (part (bits U) i) (bits Y)) ∧
        (∃ Y : Real M, Previous D R H i Y ∧ owns (part (bits U) i) (bits Y)) := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  have hX : Present (bits X) := ⟨X, rfl⟩
  obtain ⟨a, ha⟩ := BMSBounds.Ramified.First.program hm' hX
  obtain ⟨H, K, hsol, hcomp, htab⟩ := exists_lookup_table_complement hm hn D R X P hwo a
  obtain ⟨U, hU⟩ := exists_recover_sequence hm hn K
  refine ⟨a, H, K, U, ha, hsol, hcomp, hU, fun i hi => ?_⟩
  have hstage : ∀ Y : Real M, Previous D R H i Y →
      Present (part (bits U) i) ∧
      eligible (bits X) (part (bits U) i) ∧
      Correct (bits X) 1 Present (part (bits U) i) ∧
      Saturates (bits X) 1 (owns (part (bits U) i)) Present ∧
      owns (part (bits U) i) (bits P) ∧
      (agenda (bits X) (mix (bits P) (bits Y)) a).Table (part (bits K) i) ∧
      (∀ t c, graph (part (bits K) i) t c ↔ ¬ column H i (pair t c)) ∧
      owns (part (bits U) i) (bits Y) := by
    intro Y hprev
    obtain ⟨ht, hg⟩ := htab i Y hi hprev
    obtain ⟨hpr, helig, hcorr, howns, hsat⟩ := recover_model hm' hn hX ha ht
    rw [← hU i] at hpr helig hcorr howns hsat
    have hrich := hsat.rich hm' (present_rich hm' hX) helig.2
    have hownP : owns (part (bits U) i) (bits P) :=
      fst_mix hm' (bits P) (bits Y) ▸ hrich.project hm' howns (number M 0)
    have hownY : owns (part (bits U) i) (bits Y) :=
      snd_mix hm' (bits P) (bits Y) ▸ hrich.project hm' howns (number M 1)
    exact ⟨hpr, helig, hcorr, hsat, hownP, ht, hg, hownY⟩
  obtain ⟨Y₀, hprev₀, _⟩ := hsol.2 i hi
  obtain ⟨hpr, helig, hcorr, hsat, hownP, _, _, hownY₀⟩ := hstage Y₀ hprev₀
  exact ⟨hpr, helig, hcorr, hsat, hownP,
    fun Y hprev =>
      let ⟨_, _, _, _, _, ht, hg, hownY⟩ := hstage Y hprev
      ⟨ht, hg, hownY⟩,
    ⟨Y₀, hprev₀, hownY₀⟩⟩

/-- Uniform internal sequence of first-level reflection models along any
internal strict well-order `(D, R)` over test parameter `X : Real M` and
constant parameter `P : Real M`, using one program and one global complement
table across all stages. -/
theorem exists_first_sequence {n : Nat}
    (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (D R X P : Real M) (hwo : InternalWO D R) :
    ∃ H U : Real M, ∀ i, member i D →
      Present (part (bits U) i) ∧
      eligible (bits X) (part (bits U) i) ∧
      Correct (bits X) 1 Present (part (bits U) i) ∧
      Saturates (bits X) 1 (owns (part (bits U) i)) Present ∧
      owns (part (bits U) i) (bits P) ∧
      (∃ Y : Real M, Previous D R H i Y ∧ owns (part (bits U) i) (bits Y)) := by
  obtain ⟨_, H, _, U, _, _, _, _, h⟩ := exists_first_sequence_with_table hm hn D R X P hwo
  exact ⟨H, U, fun i hi =>
    let ⟨hpr, helig, hcorr, hsat, hownP, _, hex⟩ := h i hi
    ⟨hpr, helig, hcorr, hsat, hownP, hex⟩⟩

end TR0.LowerBound
