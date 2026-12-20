import TR0.Lower.Trace
import Ramified.Rich

/-!
# Uniform greedy traces across columns and rich domains

Given a coded family `P` of lookup tables, `all_traces` collects the reachable
greedy states of every column via a single `Σ¹₁` comprehension (`Proj.collect`)
into one `Present` set `W` such that `part W j` is a `Trace (part P j)` for
every column carrying a `Problem.Table`. As a consequence, `rich_traces` uses
`Rich.choose` and arithmeticality of `Trace` (`trace_ar`) to realize traces
inside any `Rich X A` domain simultaneously for all columns indexed by `B ∈ A`.

Main results:
- `all_traces`: single `Present` `W` giving `Trace (part P j) (part W j)` for
  every column `j` with `L.Table (part P j)`.
- `rich_traces`: for any `Rich X A`, `P, B ∈ A` with `B`-indexed tables in `P`,
  there exists `W ∈ A` with `∀ j, B j → Trace (part P j) (part W j)`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member pair zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part Present Context ArithmeticMatrix Matrix)
open BMSBounds.ColumnDescent.Context (Tm)
open BMSBounds.RelativeChains (graph Domain)
open BMSBounds.Ramified
open BMSBounds.Ramified.First
open Search (chosen)

variable {M : Structure.{0, 0, 0, 0} sig} {n : Nat}

/-- Collect the greedy reachability graphs of all columns of `P` into a single
`Present` set `W` so that every column carrying a `Problem.Table` receives a
`Trace` in `part W j`. -/
theorem all_traces (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    {P : Bits M} (hp : Present P) :
    ∃ W : Bits M, Present W ∧
      ∀ j (L : Problem M), L.Table (part P j) → Trace (part P j) (part W j) := by
  obtain ⟨C, ⟨x0⟩, hP, _⟩ := room (zero M) (zero M) (zero M) hp hp hp hp
  have hEx : Exist C.more 1
      (fun p => ∃ j i c, p.2 = pair j (pair i c) ∧ Problem.reach (part P j) i c) := by
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.num hm
    let zTm := (Tm.last C).wk.wk.wk
    let jTm := (Tm.last C.more).wk.wk
    let iTm := (Tm.last C.more.more).wk
    let cTm := Tm.last C.more.more.more
    apply Proj.both
    · exact Proj.ar (Context.Ar.eq zTm (jTm.pair (iTm.pair cTm)))
    exact Problem.reachSigma (hP.wk.wk.wk.wk.part jTm) iTm cTm
  obtain ⟨W, hW⟩ := Proj.collect hm hn hEx x0
  have hgraph : ∀ j i c, graph (part (bits W) j) i c ↔ Problem.reach (part P j) i c := by
    intro j i c
    change member (pair j (pair i c)) W ↔ Problem.reach (part P j) i c
    rw [hW (pair j (pair i c))]
    constructor
    · rintro ⟨j', i', c', heq, hr⟩
      obtain ⟨rfl, heq'⟩ := FragmentPairing.injective hm heq
      obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq'
      exact hr
    · intro hr
      exact ⟨j, i, c, rfl, hr⟩
  refine ⟨bits W, ⟨W, rfl⟩, fun j L ht => ?_⟩
  obtain ⟨W', pw', hfull, hzero, hstep⟩ := exists_trace hm hn ht
  have hpath : ∀ {i c}, chosen W' i c → Path (leastStep (part P j)) W' i c := fun hc =>
    ⟨hzero, hc, fun k _ => hstep k⟩
  have hgw : ∀ i c, graph (part (bits W) j) i c ↔ graph W' i c := by
    intro i c
    rw [hgraph j i c]
    constructor
    · rintro ⟨u, pu, p⟩
      obtain ⟨c', hc'⟩ := hfull i
      have eq : c = c' :=
        greedy_agree hm pu pw' p (hpath hc') (.inr rfl) (.inr rfl) p.2.1 hc'
      exact eq ▸ hc'.1
    · intro hg
      obtain ⟨c', hc'⟩ := hfull i
      have eq : c = c' := hc'.2 c hg
      exact ⟨W', pw', hpath (eq ▸ hc')⟩
  have hch : ∀ i c, chosen (part (bits W) j) i c ↔ chosen W' i c := fun i c =>
    and_congr (hgw i c) (forall_congr' fun _ => imp_congr_left (hgw i _))
  refine ⟨?_, (hch _ _).mpr hzero, ?_⟩
  · intro i
    obtain ⟨c, hc⟩ := hfull i
    exact ⟨c, (hch i c).mpr hc⟩
  · intro i
    obtain ⟨a, d, ha, hsd, hls⟩ := hstep i
    exact ⟨a, d, (hch i a).mpr ha, (hch (succ i) (pair a d)).mpr hsd, hls⟩

/-- In any `Rich X A` domain, if `P` and `B` lie in `A` and every `j ∈ B`
indexes a `Problem.Table` in `part P j`, then `A` contains a single set `W`
providing a greedy trace `Trace (part P j) (part W j)` for every `j ∈ B`. -/
theorem rich_traces {X : Bits M} {A : Domain M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (r : Rich X A) {P B : Bits M} (hp : A P) (hb : A B)
    (tables : ∀ j, B j → ∃ L : Problem M, L.Table (part P j)) :
    ∃ W : Bits M, A W ∧ ∀ j, B j → Trace (part P j) (part W j) := by
  let F : Matrix M := fun _ p W => ∀ j, snd p j → Trace (part (fst p) j) (part W j)
  have ar : ArithmeticMatrix X F := by
    intro C a p W _ _ ep eW
    unfold F fst snd
    repeat' with_reducible (first | apply trace_ar | col_atom)
  have e : ∀ v, F (zero M) (mix P B) v ↔ ∀ j, B j → Trace (part P j) (part v j) := fun v => by
    simp only [F, fst_mix hm, snd_mix hm]
  obtain ⟨W0, pW0, hW0⟩ := all_traces hm hn (r.real hp)
  have hex : ∃ v, Present v ∧ F (zero M) (mix P B) v :=
    ⟨W0, pW0, (e W0).mpr fun j hj =>
      let ⟨L, hL⟩ := tables j hj
      hW0 j L hL⟩
  obtain ⟨W, hWA, hWF⟩ := r.choose (r.join hp hb) ar (zero M) hex
  exact ⟨W, hWA, (e W).mp hWF⟩

end TR0.LowerBound
