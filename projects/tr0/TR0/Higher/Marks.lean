import Ramified.Chart.Supply

/-!
# Marks on coded frame decks

Defines the arithmetic mark predicate on a deck `E` over oracle `X`, shows that
every live row of a valid master-backed frame contains an entry distinct from
`X`, and characterizes marks on `deck X L a T` as indices reaching a proper
predecessor of `a` along the term graph `T`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero succ)
open BMSBounds.ColumnDescent (Bits bits part Present Context Matrix ArithmeticMatrix)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (graph Program)
open BMSBounds.Ramified (Master fst)
open BMSBounds.Ramified.Chart (Frame Valid Value Locates deck missing found evalAt emit_pick)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Index `i` is marked in deck `E` over `X` when some successor-paired slot
`(i, j)` carries a real distinct from `X`. -/
def mark (X E : Bits M) (i : Num M) : Prop :=
  ∃ j, part E (succ (pair i j)) ≠ X

/-- Every live row of a valid frame backed by a master program contains an
entry distinct from `X`. -/
theorem row_other {X : Bits M} {h : Nat} {p : Program} {L : Frame M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (mp : Master X p) (v : Valid X h p L)
    {d : Num M} (fd : L.field d) :
    ∃ j, L.entry d j ≠ X := by
  obtain ⟨T, t⟩ := evalAt hm hn cx v.internal h d
  have col0 : part (deck X L d T) (zero M) = X :=
    missing hm X fun ⟨_, _, _, e, _⟩ => BMSBounds.Ramified.nonzero hm _ e.symm
  let F : Matrix M := fun _ u w => ∀ i, w i ↔ ¬u i
  have ar : ArithmeticMatrix X F := by
    intro C b u w _ _ hu hw
    exact Ar.all (Ar.iff (hw.wk.atTm (Tm.last C)) (hu.wk.atTm (Tm.last C)).neg)
  obtain ⟨q, hq⟩ := mp.solve hm cx cx ar (zero M)
  have wit : ∃ w, Present w ∧ F (zero M) X w := by
    obtain ⟨R, rfl⟩ := cx
    obtain ⟨C, ⟨c⟩, hr, _⟩ := Context.parameters R R (zero M) (zero M) (zero M) (zero M)
    refine ⟨fun i => ¬bits R i, ?_, fun _ => Iff.rfl⟩
    exact V.realize hm (X := fun _ i => ¬bits R i) ((hr.wk.atTm (Tm.last C)).neg) c
  have k := (v.follows d fd).law t
  let A := L.entry d (BMSBounds.Ramified.slot 2 (zero M))
  let w := BMSBounds.Ramified.Chart.answer A (zero M) q
  let s := BMSBounds.Ramified.Chart.record A (zero M) q
  have pw : Present w :=
    (((v.internal.entry hm d _).part hm (zero M)).part hm q).part hm _
  have pick : BMSBounds.Ramified.Search.Pick p ⟨X, X, q⟩ w s := by
    simpa [col0, A, w, s] using k.1.2 (zero M) q
  have hneg : ∀ i, fst w i ↔ ¬X i := hq w s pw pick wit
  have entry_eq : L.entry d (BMSBounds.Ramified.slot 4 (pair (zero M) q)) = fst w :=
    (k.2 _).trans (emit_pick hm X (deck X L d T) A (zero M) q)
  refine ⟨BMSBounds.Ramified.slot 4 (pair (zero M) q), ?_⟩
  rw [entry_eq]
  intro heq
  have h0 := hneg (zero M)
  rw [heq] at h0
  exact iff_not_self h0

/-- On the deck of a term evaluation `T` at `a`, index `i` is marked iff `T`
maps `i` to some strict predecessor of `a`. -/
theorem mark_iff {X T : Bits M} {h : Nat} {p : Program} {L : Frame M} {a i : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (mp : Master X p) (v : Valid X h p L)
    (t : Value X h L a T) :
    mark X (deck X L a T) i ↔ ∃ d, graph T i d ∧ L.lt d a := by
  constructor
  · rintro ⟨j, hne⟩
    by_cases e : ∃ d k, Locates L a T (succ (pair i j)) d k
    · obtain ⟨d, k, r, eq, g, lt⟩ := e
      obtain ⟨rfl, rfl⟩ := BMSBounds.FragmentPairing.injective hm (BMSBounds.Ramified.inject hm eq)
      exact ⟨d, g, lt⟩
    · exact (hne (missing hm X e)).elim
  · rintro ⟨d, g, lt⟩
    obtain ⟨j, hne⟩ := row_other hm hn cx mp v lt.1
    refine ⟨j, ?_⟩
    rw [found hm v.toOrder t ⟨i, rfl, g, lt⟩]
    exact hne

/-- The mark predicate is arithmetic for varying `X`, `E`, and `i`. -/
theorem mark_ar {C : Context M} {X E : C.D → Bits M} {i : C.D → Num M}
    (hx : C.V X) (he : C.V E) (hi : C.Tm i) :
    C.Ar (fun z => mark (X z) (E z) (i z)) := by
  unfold mark
  exact Ar.ex (Ar.neg ((he.wk.part ((hi.wk.pair (Tm.last C)).succ)).eq hx.wk))

end TR0.Higher
