import TR0.Order.Tree
import TR0.Order.Internal

/-!
# Internal transition runs over finite-word tapes

Defines the state predicate `At`, valid transition tickets `Ticket`, and run
validity `Run` for a graph `E` from initial state `s` over a `Tape M`. Proves
basic structural laws from `Tree` and `FragmentPairing`, arithmetic coding
(`at_coded`, `run_present`) for readable tapes, and cofinal ticket size
(`ticket_large`).
-/

namespace TR0.Order

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column below zero succ pair)
open BMSBounds.ColumnDescent (Bits bits Present Context)
open BMSBounds.RelativeChains (Graph graph)
open BMSBounds.Forest

variable {M : Uniform.Model}

/-- Active state `u` of a run starting at `s` after reading history word `x`. -/
def At (t : Tape M) (s x u : Num M) : Prop :=
  (x = t.nil ∧ u = s) ∨ (x ≠ t.nil ∧ ∃ j, t.last x = pair j (succ u))

/-- Valid transition ticket `a` from state `u` in graph `E`:
either terminal (`pair j 0`) or a labelled edge (`pair j (succ v)`) with `E u v`. -/
def Ticket (E : Graph M) (u a : Num M) : Prop :=
  ∃ j, a = pair j (zero M) ∨ ∃ v, a = pair j (succ v) ∧ E u v

/-- A history word `x` is a valid run of graph `E` from initial state `s` on tape `t`. -/
def Run (t : Tape M) (E : Graph M) (s x : Num M) : Prop :=
  ∀ p a q, t.push p a = q → t.pref q x → ∃ u, At t s p u ∧ Ticket E u a

/-- `At` assigns at most one state to any history word. -/
theorem at_unique {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} {s x u v : Num M} (hu : At t s x u) (hv : At t s x v) : u = v := by
  rcases hu with ⟨hx, rfl⟩ | ⟨hne, j, hj⟩
  · rcases hv with ⟨_, rfl⟩ | ⟨hne, _⟩
    · rfl
    · exact (hne hx).elim
  · rcases hv with ⟨hx, _⟩ | ⟨_, k, hk⟩
    · exact (hne hx).elim
    · have heq : pair j (succ u) = pair k (succ v) := hj.symm.trans hk
      have hs : succ u = succ v := (BMSBounds.FragmentPairing.injective hm heq).2
      exact hm _ .injective u v hs

/-- At the empty history word, the run is at the initial state `s`. -/
theorem at_nil {t : Tape M} {s : Num M} : At t s t.nil s :=
  Or.inl ⟨rfl, rfl⟩

/-- After appending ticket `a`, the active state is `v` iff `a = pair j (succ v)`. -/
theorem at_push_iff {t : Tape M} (ht : Tree t) {s p a v : Num M} :
    At t s (t.push p a) v ↔ ∃ j, a = pair j (succ v) := by
  have hne : t.push p a ≠ t.nil := fun h => ht.strict p a (h ▸ ht.nil p)
  simp only [At, hne, false_and, false_or, ne_eq, not_false_eq_true, true_and, ht.last]

/-- The empty history word is always a valid run. -/
theorem run_nil {t : Tape M} (ht : Tree t) {E : Graph M} {s : Num M} : Run t E s t.nil := by
  intro p a q hp hq
  subst hp
  exact (ht.strict p a (ht.trans hq (ht.nil p))).elim

/-- Prefixes of valid runs are valid runs. -/
theorem Run.prefix_of {t : Tape M} (ht : Tree t) {E : Graph M} {s x p : Num M}
    (hr : Run t E s x) (hp : t.pref p x) : Run t E s p :=
  fun p' a q hq hqp => hr p' a q hq (ht.trans hqp hp)

/-- Extending a run by one ticket `a` is valid iff the prior word is a run and `a`
is a valid ticket from an active state of that word. -/
theorem run_push_iff {t : Tape M} (ht : Tree t) {E : Graph M} {s p a : Num M} :
    Run t E s (t.push p a) ↔ Run t E s p ∧ ∃ u, At t s p u ∧ Ticket E u a := by
  constructor
  · intro hr
    exact ⟨hr.prefix_of ht (ht.up p a), hr p a (t.push p a) rfl (ht.refl _)⟩
  · rintro ⟨hr, hstep⟩ p' a' q hq hpref
    subst hq
    rcases ht.short hpref with heq | hpref'
    · obtain ⟨rfl, rfl⟩ := ht.inj heq
      exact hstep
    · exact hr p' a' (t.push p' a') rfl hpref'

/-- For any readable tape `t`, the state relation `At t s` is coded in `M`. -/
theorem at_coded {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    (t : Tape M) [Readable t] (s : Num M) : Coded (At t s) := by
  let C : Context M :=
    ⟨Unit, [], [DiagramFormula.N], fun _ => (Env.empty (M := M)).pushFree (sort := DiagramFormula.N) s⟩
  have hs : C.Tm (fun _ => s) := ⟨.fvar .here, fun _ => rfl⟩
  let hx : C.more.more.more.Tm (fun v => v.1.2) := (Context.Tm.last C.more).wk
  let hu : C.more.more.more.Tm (fun v => v.2) := Context.Tm.last C.more.more
  have hnil : C.more.more.more.Ar (fun v => v.1.2 = t.nil) :=
    (Readable.nil hx).congr fun _ => eq_comm
  have hbase : C.more.more.more.Ar (fun v => v.1.2 = t.nil ∧ v.2 = s) :=
    hnil.and (Context.Ar.eq hu hs.wk.wk.wk)
  have hstep : C.more.more.more.Ar
      (fun v => v.1.2 ≠ t.nil ∧ ∃ j, t.last v.1.2 = pair j (succ v.2)) :=
    hnil.neg.and (Context.Ar.ex (Readable.last hx.wk ((Context.Tm.last _).pair hu.wk.succ)))
  exact coded_of_ar hm () (At t s) (hbase.or hstep)

private theorem graph_ar {C : Context M} {R : Real M} {E : Graph M}
    (hR : C.V (fun _ => bits R)) (hE : ∀ x y, graph (bits R) x y ↔ E x y)
    {f g : C.D → Num M} (hf : C.Tm f) (hg : C.Tm g) :
    C.Ar (fun w => E (f w) (g w)) :=
  (hR.atTm (hf.pair hg)).congr fun w => hE (f w) (g w)

private theorem ticket_ar {C : Context M} {R : Real M} {E : Graph M}
    (hR : C.V (fun _ => bits R)) (hE : ∀ x y, graph (bits R) x y ↔ E x y)
    {f g : C.D → Num M} (hf : C.Tm f) (hg : C.Tm g) :
    C.Ar (fun w => Ticket E (f w) (g w)) := by
  let hj : C.more.Tm (fun w => w.2) := Context.Tm.last C
  have hterm : C.more.Ar (fun w => g w.1 = pair w.2 (zero M)) :=
    Context.Ar.eq hg.wk (hj.pair (Context.Tm.zero _))
  have hedge : C.more.Ar (fun w => ∃ v, g w.1 = pair w.2 (succ v) ∧ E (f w.1) v) := by
    apply Context.Ar.ex
    let hv : C.more.more.Tm (fun w => w.2) := Context.Tm.last C.more
    exact (Context.Ar.eq hg.wk.wk (hj.wk.pair hv.succ)).and
      (graph_ar hR.wk.wk hE hf.wk.wk hv)
  exact Context.Ar.ex (hterm.or hedge)

/-- For any readable tape `t` and coded graph `E`, the run predicate `Run t E s`
is present in `M`. -/
theorem run_present {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    (t : Tape M) [Readable t] {E : Graph M} (hc : Coded E) (s : Num M) :
    Present (Run t E s) := by
  obtain ⟨UA, ⟨RA, rfl⟩, hA⟩ := at_coded hm t s
  obtain ⟨UE, ⟨RE, rfl⟩, hE⟩ := hc
  obtain ⟨C, ⟨w⟩, hRA, hRE, _⟩ :=
    Context.parameters RA RE (zero M) (zero M) (zero M) (zero M)
  have har : C.more.Ar (fun v => Run t E s v.2) := by
    apply Context.Ar.all
    apply Context.Ar.all
    apply Context.Ar.all
    let hx : C.more.more.more.more.Tm (fun v => v.1.1.1.2) :=
      (Context.Tm.last C).wk.wk.wk
    let hp : C.more.more.more.more.Tm (fun v => v.1.1.2) :=
      (Context.Tm.last C.more).wk.wk
    let ha : C.more.more.more.more.Tm (fun v => v.1.2) :=
      (Context.Tm.last C.more.more).wk
    let hq : C.more.more.more.more.Tm (fun v => v.2) :=
      Context.Tm.last C.more.more.more
    refine (Readable.push hp ha hq).imp ((Readable.pref hq hx).imp ?_)
    apply Context.Ar.ex
    let hu : C.more.more.more.more.more.Tm (fun v => v.2) :=
      Context.Tm.last C.more.more.more.more
    exact (graph_ar hRA.wk.wk.wk.wk.wk hA hp.wk hu).and
      (ticket_ar hRE.wk.wk.wk.wk.wk hE hu ha.wk)
  obtain ⟨R, hR⟩ := Context.line hm w (Run t E s) har
  exact ⟨R, funext fun i => propext (hR i)⟩

private theorem zero_add {n : Nat} (hm : Theory.Models M (BMSBounds.theory n)) (a : Num M) :
    DiagramPairing.add (zero M) a = a := by
  let C : Context M := ⟨Unit, [], [], fun _ => Env.empty⟩
  apply Context.ind (C := C) hm () (fun x => DiagramPairing.add (zero M) x = x)
  · exact Context.Ar.eq ((Context.Tm.zero C.more).add (Context.Tm.last C)) (Context.Tm.last C)
  · exact hm _ .addZero (zero M)
  · intro i ih
    exact (hm _ .addSucc (zero M) i).trans (congrArg succ ih)

private theorem succ_add {n : Nat} (hm : Theory.Models M (BMSBounds.theory n)) (a b : Num M) :
    DiagramPairing.add (succ a) b = succ (DiagramPairing.add a b) := by
  let C : Context M :=
    ⟨Unit, [], [DiagramFormula.N], fun _ => (Env.empty (M := M)).pushFree (sort := DiagramFormula.N) a⟩
  have ha : C.Tm (fun _ => a) := ⟨.fvar .here, fun _ => rfl⟩
  apply Context.ind (C := C) hm () (fun x => DiagramPairing.add (succ a) x = succ (DiagramPairing.add a x))
  · exact Context.Ar.eq (ha.wk.succ.add (Context.Tm.last C)) (ha.wk.add (Context.Tm.last C)).succ
  · exact (hm _ .addZero (succ a)).trans (congrArg succ (hm _ .addZero a).symm)
  · intro i ih
    exact (hm _ .addSucc (succ a) i).trans
      ((congrArg succ ih).trans (congrArg succ (hm _ .addSucc a i).symm))

private theorem add_comm {n : Nat} (hm : Theory.Models M (BMSBounds.theory n)) (a b : Num M) :
    DiagramPairing.add a b = DiagramPairing.add b a := by
  let C : Context M :=
    ⟨Unit, [], [DiagramFormula.N], fun _ => (Env.empty (M := M)).pushFree (sort := DiagramFormula.N) a⟩
  have ha : C.Tm (fun _ => a) := ⟨.fvar .here, fun _ => rfl⟩
  apply Context.ind (C := C) hm () (fun x => DiagramPairing.add a x = DiagramPairing.add x a)
  · exact Context.Ar.eq (ha.wk.add (Context.Tm.last C)) ((Context.Tm.last C).add ha.wk)
  · exact (hm _ .addZero a).trans (zero_add hm a).symm
  · intro i ih
    exact (hm _ .addSucc a i).trans ((congrArg succ ih).trans (succ_add hm i a).symm)

/-- For any threshold `a` and target `b`, there is a repeat index `j` with `a < pair j b`. -/
theorem ticket_large {n : Nat} (hm : Theory.Models M (BMSBounds.theory n)) (a b : Num M) :
    ∃ j, below a (pair j b) := by
  refine ⟨succ a, ?_⟩
  have hlt : below a (succ a) := (BMSBounds.FiniteLabels.below_succ hm a a).mpr (.inr rfl)
  change below a (DiagramPairing.add _ (succ a))
  rw [add_comm hm]
  rcases BMSBounds.FragmentPairing.below_trichotomy hm (succ a) (DiagramPairing.add (succ a) _) with
    h | h | h
  · exact BMSBounds.FragmentPairing.below_trans hm hlt h
  · exact h ▸ hlt
  · exact (BMSBounds.FragmentPairing.not_add_below hm _ _ h).elim

end TR0.Order
