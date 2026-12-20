import TR0.Lower.Decode

/-!
# Explicit greedy trace and arithmetical output predicate

Given a lookup table `V` for `BMSBounds.Ramified.First.Problem`, a set `W` is a
`Trace V W` when `Search.chosen W` encodes a total greedy path starting at
`(zero M, zero M)` and advancing at every number `i` by `leastStep V i a d`.
The predicate `output W` reads each `(j, k)` entry directly from `graph W`,
without invoking `Problem.reach`.

Main results:
- `Trace`, `output`: definitions of the greedy trace relation and output map.
- `exists_trace`: every `Problem.Table V` admits a `Present` `W` with `Trace V W`.
- `output_eq_recover`: for any `Present` `W` with `Trace V W`, `output W = recover V`.
- `trace_ar`, `output_ar`: arithmeticality of `Trace` and `output`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits Present Context)
open BMSBounds.RelativeChains (graph graphAr)
open BMSBounds.Ramified
open BMSBounds.Ramified.First
open Search (chosen chosenAr)

variable {M : Structure.{0, 0, 0, 0} sig} {n : Nat}

/-- `W` records the total greedy path of `leastStep V`, choosing a unique code
at every index, starting at `(zero M, zero M)`, and advancing by `leastStep V`. -/
def Trace (V W : Bits M) : Prop :=
  (∀ i, ∃ c, Search.chosen W i c) ∧
    Search.chosen W (zero M) (zero M) ∧
    ∀ i, ∃ a d, Search.chosen W i a ∧ Search.chosen W (succ i) (pair a d) ∧ leastStep V i a d

/-- Read the encoded output matrix directly from a trace `W` at each
`succ (dataTime j (pair (zero M) k))`. -/
def output (W : Bits M) : Bits M :=
  fun z => ∃ j k, z = pair j k ∧
    ∃ t a, graph W (succ (dataTime j (pair (zero M) k))) (pair a (pair (zero M) t))

/-- Every `Problem.Table V` admits a `Present` greedy trace `W`. -/
theorem exists_trace (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    {P : Problem M} {V : Bits M} (h : P.Table V) :
    ∃ W, Present W ∧ Trace V W := by
  obtain ⟨C, ⟨z⟩, a, _⟩ := room (zero M) (zero M) (zero M) h.real h.real h.real h.real
  obtain ⟨W, pw, rw⟩ :=
    Proj.tab (C := C) (h := 0) hm z (Problem.reach V)
      (by apply Problem.reachSigma a.wk.wk.wk <;> col_arith) hn
  have huniq : ∀ {i c c'}, Problem.reach V i c → Problem.reach V i c' → c = c' := by
    intro i c c' ⟨u, pu, p⟩ ⟨v, pv, q⟩
    exact greedy_agree hm pu pv p q (.inr rfl) (.inr rfl) p.2.1 q.2.1
  have hchosen : ∀ i c, chosen W i c ↔ Problem.reach V i c := fun i c =>
    ⟨fun hc => (rw i c).mp hc.1,
     fun hr => ⟨(rw i c).mpr hr, fun c' hc' => huniq ((rw i c').mp hc') hr⟩⟩
  refine ⟨W, pw, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨c, _, hr⟩ := h.paths hm hn i
    exact ⟨c, (hchosen i c).mpr hr⟩
  · obtain ⟨w, pw', _⟩ := h.start
    exact (hchosen (zero M) (zero M)).mpr (First.start hm pw' (leastStep V))
  · intro i
    obtain ⟨c, _, u, pu, p⟩ := h.paths hm hn (succ i)
    obtain ⟨b, d, hb, hsd, hls⟩ := p.2.2 i (at_succ hm i)
    refine ⟨b, d, ?_, ?_, hls⟩
    · exact (hchosen i b).mpr ⟨u, pu, p.take hm (.inl (at_succ hm i)) hb⟩
    · exact (hchosen (succ i) (pair b d)).mpr ⟨u, pu, p.take hm (.inr rfl) hsd⟩

/-- For any `Present` trace `W` of `V`, `output W` agrees with `recover V`. -/
theorem output_eq_recover (hm : Theory.Models M (BMSBounds.theory n)) {V W : Bits M}
    (pw : Present W) (tr : Trace V W) :
    output W = recover V := by
  obtain ⟨hfull, hzero, hstep⟩ := tr
  have hpath : ∀ {i c}, chosen W i c → Path (leastStep V) W i c := fun hc =>
    ⟨hzero, hc, fun j _ => hstep j⟩
  have hreach : ∀ i c, graph W i c ↔ Problem.reach V i c := by
    intro i c
    constructor
    · intro hg
      obtain ⟨c', hc'⟩ := hfull i
      have eq : c = c' := hc'.2 c hg
      exact ⟨W, pw, hpath (eq ▸ hc')⟩
    · rintro ⟨u, pu, p⟩
      obtain ⟨c', hc'⟩ := hfull i
      have eq : c = c' :=
        greedy_agree hm pu pw p (hpath hc') (.inr rfl) (.inr rfl) p.2.1 hc'
      exact eq ▸ hc'.1
  funext z
  apply propext
  unfold output recover Problem.digit
  simp only [hreach]

/-- `Trace` is arithmetical. -/
theorem trace_ar {C : Context M} {f g} (x : C.V f) (y : C.V g) :
    C.Ar (fun p => Trace (f p) (g p)) := by
  unfold Trace leastStep
  repeat' with_reducible (first | apply chosenAr | apply graphAr | col_atom)

/-- `output` is arithmetical. -/
theorem output_ar {C : Context M} {f t} (x : C.V f) (z : C.Tm t) :
    C.Ar (fun p => output (f p) (t p)) := by
  unfold output dataTime
  repeat' with_reducible (first | apply graphAr | col_atom)

end TR0.LowerBound
