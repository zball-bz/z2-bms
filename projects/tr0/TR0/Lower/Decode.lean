import Ramified.First

/-!
# Deterministic decoding of a first-level lookup table

Given a `BMSBounds.Ramified.First.Problem.Table` realization `V` for
`agenda X Y a`, the formula `recover V` deterministically extracts the output
columns directly from `Problem.digit V` without any arbitrary global selector
over streams.

Main results:
- `recover`: explicit bit predicate reading each `(j, k)` entry from
  `Problem.digit V (dataTime j (pair (zero M) k)) (pair (zero M) t)`.
- `recover_congr`: `recover` depends only on `graph V`.
- `table_stream_digits`: adapts `BMSBounds.Ramified.First.Problem.Table.stream`
  to expose both `P.Stream s` and `∀ i d, graph s i d ↔ Problem.digit V i d`
  from the same `table_digits` stream.
- `recover_part_eq_out` and `recover_present`: for any decoded stream agreeing
  with `Problem.digit V`, `recover V` is `Present` (by comprehension with
  parameter `s`) and its `j`-th column equals `out R j`.
- `recover_saturates` and `recover_model`: proves `Present (recover V)`,
  `eligible X (recover V)`, `owns (recover V) Y`,
  `Ramified.Correct X 1 Present (recover V)`, and
  `Ramified.Saturates X 1 (owns (recover V)) Present`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present)
open BMSBounds.ColumnDescent.Context (line)
open BMSBounds.RelativeChains (graph Program eligible)
open BMSBounds.Ramified
open BMSBounds.Ramified.First

variable {M : Structure.{0, 0, 0, 0} sig} {n : Nat}

/-- Deterministically recover the encoded output matrix from a lookup table `V`
by reading the greedy `Problem.digit` at each `dataTime j (pair (zero M) k)`. -/
def recover (V : Bits M) : Bits M :=
  fun z => ∃ j k, z = pair j k ∧ ∃ t, Problem.digit V (dataTime j (pair (zero M) k)) (pair (zero M) t)

/-- `recover` depends only on the graph relation encoded by `V`. -/
theorem recover_congr {V V' : Bits M} (h : ∀ i d, graph V i d ↔ graph V' i d) :
    recover V = recover V' := by
  have hstep : leastStep V = leastStep V' := by
    funext i a d
    apply propext
    unfold leastStep
    exact and_congr (h _ _) (forall_congr' fun _ => imp_congr_right fun _ => not_congr (h _ _))
  have hreach : ∀ i c, Problem.reach V i c = Problem.reach V' i c := fun i c => by
    unfold Problem.reach
    rw [hstep]
  have hdigit : ∀ i d, Problem.digit V i d = Problem.digit V' i d := fun i d => by
    unfold Problem.digit
    simp only [hreach]
  funext z
  unfold recover
  simp only [hdigit]

/-- Adapted from `BMSBounds.Ramified.First.Problem.Table.stream` so that the
same `Problem.table_digits` stream exposes both `P.Stream s` and the exact
equivalence `graph s i d ↔ Problem.digit V i d`. -/
theorem table_stream_digits (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    {P : Problem M} {V : Bits M} (v : P.Table V) :
    ∃ s, P.Stream s ∧ ∀ i d, graph s i d ↔ Problem.digit V i d := by
  obtain ⟨s, ps, read⟩ := Problem.table_digits hm hn v.real
  refine ⟨s, ⟨ps, ?_, ?_, ?_⟩, read⟩
  · intro i
    obtain ⟨c, _, u, pu, p⟩ := v.paths hm hn (succ i)
    obtain ⟨a, d, _, w, _⟩ := p.2.2 _ (at_succ hm i)
    have h := Problem.read_digit hm pu p (at_succ hm i) w
    exact ⟨d, (read _ _).mpr h, fun e g => Problem.digit_unique hm ((read _ _).mp g) h⟩
  · intro r
    obtain ⟨c, g, u, pu, p⟩ := v.paths hm hn r
    obtain ⟨w, pw, t, pt, ok, q⟩ := (v.read _ _).mp g
    refine ⟨w, pw, ok, ?_⟩
    intro i ir d m
    obtain ⟨a, e, _, f, _⟩ := p.2.2 _ ir
    obtain rfl := Problem.digit_unique hm ((read _ _).mp m) (Problem.read_digit hm pu p ir f)
    exact p.transfer hm pu pt q ir f
  · intro w pw ok i approx d e g fit lt
    obtain ⟨a, u, pu, p⟩ := (read _ _).mp g
    obtain ⟨b, t, x, y, k⟩ := p.2.2 _ (at_succ hm i)
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm (p.2.1.unique y)
    have q : Path (fun j _ => P.fit w j) u i a := by
      refine ⟨p.1, x, ?_⟩
      intro j ji
      have l := FragmentPairing.below_trans hm ji (at_succ hm i)
      obtain ⟨c, f, z, m, _⟩ := p.2.2 _ l
      exact ⟨c, f, z, m, approx _ ji _ ((read _ _).mpr (Problem.read_digit hm pu p l m))⟩
    obtain ⟨h, ph, u'⟩ := q.append hm pu fit
    exact k.2 e lt ((v.read _ _).mpr ⟨w, pw, h, ph, ok, u'⟩)

/-- For any decoded stream `s` whose graph agrees with `Problem.digit V`, each
column `part (recover V) j` equals `out R j`. -/
theorem recover_part_eq_out (hm : Theory.Models M (theory n)) {s R V : Bits M}
    (read : ∀ i d, graph s i d ↔ Problem.digit V i d) (r : Decode s R) (j : Num M) :
    part (recover V) j = out R j := by
  funext k
  apply propext
  constructor
  · rintro ⟨j', k', eq, t, dt⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm eq
    exact (r.bit j (pair (zero M) k)).mpr ⟨t, (read _ _).mpr dt⟩
  · intro h
    obtain ⟨t, gt⟩ := (r.bit j (pair (zero M) k)).mp h
    exact ⟨j, k, rfl, t, (read _ _).mp gt⟩

/-- `recover V` is `Present` via arithmetic comprehension with parameter `s`. -/
theorem recover_present (hm : Theory.Models M (theory n)) {s V : Bits M}
    (ps : Present s) (read : ∀ i d, graph s i d ↔ Problem.digit V i d) :
    Present (recover V) := by
  obtain ⟨C, ⟨z⟩, u, _⟩ := room (zero M) (zero M) (zero M) ps ps ps ps
  obtain ⟨U, f⟩ := line (C := C) hm z
    (fun w => ∃ j k, w = pair j k ∧ ∃ t, graph s (dataTime j (pair (zero M) k)) (pair (zero M) t))
    (by unfold dataTime graph; col_arith)
  refine ⟨U, funext fun w => propext ?_⟩
  refine (f w).trans ?_
  constructor
  · rintro ⟨j, k, eq, t, gt⟩
    exact ⟨j, k, eq, t, (read _ _).mp gt⟩
  · rintro ⟨j, k, eq, t, dt⟩
    exact ⟨j, k, eq, t, (read _ _).mpr dt⟩

/-- `recover V` is `Present`, owns `X` and `Y`, and is `Saturates X 1 _ Present`. -/
theorem recover_saturates (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    {X Y V : Bits M} {a : Program}
    (t : testsTask X a) (v : (agenda X Y a).Table V) :
    Present (recover V) ∧ owns (recover V) X ∧ owns (recover V) Y ∧
      Saturates X 1 (owns (recover V)) Present := by
  obtain ⟨s, h, read⟩ := table_stream_digits hm hn v
  obtain ⟨R, r⟩ := decode hm h.real
  have pr : Present (recover V) := recover_present hm h.real read
  have e : ∀ j, part (recover V) j = out R j := recover_part_eq_out hm read r
  have m := limit_valid hm h r
  refine ⟨pr, ⟨_, (e _).trans m.1⟩, ⟨_, (e _).trans m.2.1⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact pr.part hm i
  · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ b yes
    rw [e, e] at yes ⊢
    exact ⟨_, ⟨pos i k b, e _⟩, solved hm t h r yes⟩

/-- Main decoding theorem: for any `Table` realization `V` of `agenda X Y a`,
the deterministic set `recover V` is `Present`, `eligible X (recover V)`,
correct at level `1` over `Present`, owns `Y`, and saturates `X` at level `1`. -/
theorem recover_model (hm : Theory.Models M (theory n)) (hn : 1 ≤ n)
    {X Y V : Bits M} {a : Program}
    (cx : Present X) (t : testsTask X a) (v : (agenda X Y a).Table V) :
    Present (recover V) ∧ eligible X (recover V) ∧
      Correct X 1 Present (recover V) ∧ owns (recover V) Y ∧
      Saturates X 1 (owns (recover V)) Present := by
  obtain ⟨pr, ox, oy, sat⟩ := recover_saturates hm hn t v
  have g := goodCode hm sat (present_rich hm cx) ox
  exact ⟨pr, g.1, g.2, oy, sat⟩

end TR0.LowerBound
