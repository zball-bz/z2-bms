import TR0.Higher.Marks

/-!
# Term-level comparison on coded frame decks

Defines the comparison term `cmpTerm i j` and the arithmetic predicate
`earlierTerm X E i j`, and proves that on `deck X L a T` it holds iff the
frame value denoted by `i` precedes the frame value denoted by `j`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero succ)
open BMSBounds.ColumnDescent (Bits part Present Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (graph Program)
open BMSBounds.Ramified (Master slot slotTerm disjoint nonzero Task)
open BMSBounds.Ramified.Chart
  (Frame Valid Value deck missing evalAt emit_deck requestKey branch branch_inj taskCandidate select)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Term code querying `L.entry b (slot 1 0)` for its column `0` at row `c`,
witnessed iff `b < c`. -/
def cmpTerm (i j : Num M) : Num M :=
  let u := slot 1 (zero M)
  branch j i i (requestKey u u u)

/-- Arithmetic predicate asserting that `cmpTerm i j` is marked on deck `E`
over oracle `X`. -/
def earlierTerm (X E : Bits M) (i j : Num M) : Prop :=
  mark X E (cmpTerm i j)

/-- On the deck of a term evaluation `T` at `a`, `earlierTerm` compares the
frame positions assigned to `i` and `j`. -/
theorem earlierTerm_iff {X T : Bits M} {h : Nat} {p : Program} {L : Frame M}
    {a i j b c : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (mp : Master X p) (v : Valid X h p L)
    (t : Value X h L a T) (gi : graph T i b) (gj : graph T j c) :
    earlierTerm X (deck X L a T) i j ↔ L.lt b c := by
  unfold earlierTerm
  rw [mark_iff hm hn cx mp v t]
  constructor
  · rintro ⟨d, gd, _⟩
    unfold cmpTerm at gd
    rcases (t.solves _ _).mp gd with ⟨e, _⟩ | ⟨i', j', k', t', u', v', w', e, gi', gj', gk', act⟩
    · exact (nonzero hm _ e).elim
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := branch_inj hm e
      have hu : u' = c := t.fn hm v.toOrder gi' gj
      have hv : v' = b := t.fn hm v.toOrder gj' gi
      have hw : w' = b := t.fn hm v.toOrder gk' gi
      rw [hu, hv, hw] at act
      exact (act.2.1.2.2.2.2 _ _ _ rfl).1
  · intro lt
    let u := slot 1 (zero M)
    obtain ⟨Tb, tb⟩ := evalAt hm hn cx v.internal h b
    have col0 : part (deck X L b Tb) (zero M) = X :=
      missing hm X fun ⟨_, _, _, e, _⟩ => nonzero hm _ e.symm
    have hb_deck : L.entry b u = deck X L b Tb :=
      (((v.follows b lt.1).law tb).2 _).trans (emit_deck hm _ _ _)
    have hb_seed : L.entry b (slot 0 (zero M)) = X :=
      v.seed hm hn cx lt.1
    have task : Task X h (L.domain c) (L.entry b u) (L.entry b u) u (L.entry b (slot 0 (zero M))) := by
      refine ⟨fun e => ?_, fun r e => ?_, fun _ e => ?_, fun _ _ _ e => ?_⟩
      all_goals try cases (disjoint hm e).1
      have hr : r = zero M := (disjoint hm e).2.symm
      rw [hr, hb_seed, hb_deck, col0]
    obtain ⟨d, s⟩ := select hm v.toOrder cx ⟨b, taskCandidate hm lt lt lt task⟩
    have da : L.lt d a := by
      rcases t.bounded hm v.toOrder ⟨j, gj⟩ with hca | rfl
      · exact v.toOrder.tr s.lt hca
      · exact s.lt
    exact ⟨d, t.apply_act gj gi gi s, da⟩

/-- The `earlierTerm` predicate is arithmetic for varying `X`, `E`, `i`, and `j`. -/
theorem earlierTerm_ar {C : Context M} {X E : C.D → Bits M} {i j : C.D → Num M}
    (hx : C.V X) (he : C.V E) (hi : C.Tm i) (hj : C.Tm j) :
    C.Ar (fun z => earlierTerm (X z) (E z) (i z) (j z)) := by
  unfold earlierTerm
  have hu : C.Tm (fun _ => slot 1 (zero M)) := slotTerm 1 (Tm.zero C)
  have ht : C.Tm (fun z => cmpTerm (i z) (j z)) :=
    (hj.pair (hi.pair (hi.pair (slotTerm 4 (hu.pair (hu.pair hu)))))).succ
  exact mark_ar hx he ht

end TR0.Higher
