import TR0.Higher.Compare

/-!
# Canonical positions on coded frame decks

Defines the arithmetic predicates `liveTerm` and `position` on a deck `E` over
oracle `X`, characterizes live terms as defined terms of a root evaluation `T`,
identifies canonical positions with the field of a normal frame `L`, recovers
the frame order from `earlierTerm`, and reads nonroot rows directly from `E`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero succ below)
open BMSBounds.ColumnDescent (Bits part Present Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (graph Program)
open BMSBounds.Ramified (Master)
open BMSBounds.Ramified.Chart (Frame Normal Value Names deck found)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Term index `i` is live on deck `E` over `X` if it is the root `0` or marked. -/
def liveTerm (X E : Bits M) (i : Num M) : Prop :=
  i = zero M ∨ mark X E i

/-- Term index `i` is a canonical position if it is live and comparable under
`earlierTerm` with every strictly smaller live term. -/
def position (X E : Bits M) (i : Num M) : Prop :=
  liveTerm X E i ∧
    ∀ j, below j i → liveTerm X E j → earlierTerm X E i j ∨ earlierTerm X E j i

/-- On the root evaluation deck, a term index is live iff it evaluates to some
position in the evaluation graph `T`. -/
theorem liveTerm_iff {X T : Bits M} {h : Nat} {p : Program} {L : Frame M} {i : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (mp : Master X p) (l : Normal X h p L)
    (t : Value X h L (zero M) T) :
    liveTerm X (deck X L (zero M) T) i ↔ ∃ d, graph T i d := by
  constructor
  · rintro (rfl | mk)
    · exact ⟨zero M, t.root⟩
    · obtain ⟨d, gd, _⟩ := (mark_iff hm hn cx mp l.toValid t).mp mk
      exact ⟨d, gd⟩
  · rintro ⟨d, gd⟩
    rcases (t.solves i d).mp gd with ⟨hi, _⟩ | ⟨i', _, _, _, u', _, _, _, gi', _, _, act⟩
    · exact Or.inl hi
    · have da : L.lt d (zero M) :=
        (t.bounded hm l.toOrder ⟨i', gi'⟩).elim
          (fun hlt => l.toOrder.tr act.lt hlt)
          (fun heq => heq ▸ act.lt)
      exact Or.inr ((mark_iff hm hn cx mp l.toValid t).mpr ⟨d, gd, da⟩)

/-- On the root evaluation deck of a normal frame, `position` characterizes the
field of the frame. -/
theorem position_iff {X T : Bits M} {h : Nat} {p : Program} {L : Frame M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (mp : Master X p) (l : Normal X h p L)
    (t : Value X h L (zero M) T) (i : Num M) :
    position X (deck X L (zero M) T) i ↔ L.field i := by
  constructor
  · rintro ⟨li, cmp⟩
    obtain ⟨d, gd⟩ := (liveTerm_iff hm hn cx mp l t).mp li
    have fd : L.field d := t.on hm l.toOrder l.root ⟨i, gd⟩
    have ni : Names T i d := by
      refine ⟨gd, fun j hj gj => ?_⟩
      have lj : liveTerm X (deck X L (zero M) T) j :=
        (liveTerm_iff hm hn cx mp l t).mpr ⟨d, gj⟩
      rcases cmp j hj lj with hij | hji
      · exact l.toOrder.irr d ((earlierTerm_iff hm hn cx mp l.toValid t gd gj).mp hij)
      · exact l.toOrder.irr d ((earlierTerm_iff hm hn cx mp l.toValid t gj gd).mp hji)
    have eq : i = d := Names.unique hm ni (l.names t fd)
    exact eq ▸ fd
  · intro fi
    have ni : Names T i i := l.names t fi
    refine ⟨(liveTerm_iff hm hn cx mp l t).mpr ⟨i, ni.1⟩, fun j hj lj => ?_⟩
    obtain ⟨d, gd⟩ := (liveTerm_iff hm hn cx mp l t).mp lj
    have fd : L.field d := t.on hm l.toOrder l.root ⟨j, gd⟩
    rcases l.toOrder.cmp fi fd with hlt | rfl | hgt
    · exact Or.inl ((earlierTerm_iff hm hn cx mp l.toValid t ni.1 gd).mpr hlt)
    · exact (ni.2 j hj gd).elim
    · exact Or.inr ((earlierTerm_iff hm hn cx mp l.toValid t gd ni.1).mpr hgt)

/-- On the root evaluation deck of a normal frame, `L.lt` agrees with
`earlierTerm` restricted to canonical positions. -/
theorem order_iff {X T : Bits M} {h : Nat} {p : Program} {L : Frame M} {i j : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (mp : Master X p) (l : Normal X h p L)
    (t : Value X h L (zero M) T) :
    L.lt i j ↔
      position X (deck X L (zero M) T) i ∧
      position X (deck X L (zero M) T) j ∧
      earlierTerm X (deck X L (zero M) T) i j := by
  constructor
  · intro lt
    have gi : graph T i i := (l.names t lt.1).1
    have gj : graph T j j := (l.names t lt.2.1).1
    exact ⟨(position_iff hm hn cx mp l t i).mpr lt.1,
           (position_iff hm hn cx mp l t j).mpr lt.2.1,
           (earlierTerm_iff hm hn cx mp l.toValid t gi gj).mpr lt⟩
  · rintro ⟨pi, pj, hij⟩
    have fi : L.field i := (position_iff hm hn cx mp l t i).mp pi
    have fj : L.field j := (position_iff hm hn cx mp l t j).mp pj
    have gi : graph T i i := (l.names t fi).1
    have gj : graph T j j := (l.names t fj).1
    exact (earlierTerm_iff hm hn cx mp l.toValid t gi gj).mp hij

/-- Every entry of a nonroot row of a normal frame can be read directly from
its root evaluation deck. -/
theorem row_read {X T : Bits M} {h : Nat} {p : Program} {L : Frame M} {i k : Num M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (l : Normal X h p L)
    (t : Value X h L (zero M) T) (fi : L.field i) (ne : i ≠ zero M) :
    L.entry i k = part (deck X L (zero M) T) (succ (pair i k)) := by
  have lt : L.lt i (zero M) := (l.top hm hn cx fi).resolve_right ne
  have gi : graph T i i := (l.names t fi).1
  exact (found hm l.toOrder t ⟨i, rfl, gi, lt⟩).symm

/-- The `liveTerm` predicate is arithmetic for varying `X`, `E`, and `i`. -/
theorem liveTerm_ar {C : Context M} {X E : C.D → Bits M} {i : C.D → Num M}
    (hx : C.V X) (he : C.V E) (hi : C.Tm i) :
    C.Ar (fun z => liveTerm (X z) (E z) (i z)) := by
  unfold liveTerm
  exact Ar.or (Ar.eq hi (Tm.zero C)) (mark_ar hx he hi)

/-- The `position` predicate is arithmetic for varying `X`, `E`, and `i`. -/
theorem position_ar {C : Context M} {X E : C.D → Bits M} {i : C.D → Num M}
    (hx : C.V X) (he : C.V E) (hi : C.Tm i) :
    C.Ar (fun z => position (X z) (E z) (i z)) := by
  unfold position
  exact Ar.and (liveTerm_ar hx he hi)
    (Ar.all (Ar.imp (Ar.below (Tm.last C) hi.wk)
      (Ar.imp (liveTerm_ar hx.wk he.wk (Tm.last C))
        (Ar.or (earlierTerm_ar hx.wk he.wk hi.wk (Tm.last C))
          (earlierTerm_ar hx.wk he.wk (Tm.last C) hi.wk)))))

end TR0.Higher
