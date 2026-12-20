import Ramified.Chart.Supply

/-!
# Arithmetic validation of canonical chart names

Unfolds `(Chart.names X h p).ok s` by replacing every ambient set quantifier
(`Founded`, `Follows`, `Numbered`, and both branches of `Search.Pick`) with
explicit checks against two real inputs `T` and `Y` (splitting `Y` via
`fst Y` and `snd Y` so a single pair independently tests both disjuncts of
`Search.Pick`). Proves exact equivalence, uniform arithmeticity in `X, s, T, Y`,
and the resulting bad-code matrix representation.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair below zero succ)
open DiagramFormula (S)
open FormalEndpoint (number)
open BMSBounds.ColumnDescent (Bits bits part Present Context Matrix ArithmeticMatrix)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (graph Program graphAr)
open BMSBounds.Ramified
open BMSBounds.Ramified.Chart
  (Frame Symbols name view names Linear Founded Follows Law Advice clean answer record emit
   Solves deck Names Tidy Numbered nameV linearAr tidyAr
   solvesAr namesAr deckV cleanV emitV fstV sndV)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Non-quantified base clause of `Search.Outcome`. -/
def outcomeBase (a : Program) (c : Search.Query M) (v s : Bits M) : Prop :=
  Search.valid a c v ∧ Search.trim s ∧
    ∀ k, ∃ d, Search.chosen s k d ∧ Search.fits a c v k d

/-- `Search.best` at every coordinate specialized to a candidate real `y`. -/
def bestAt (a : Program) (c : Search.Query M) (s y : Bits M) : Prop :=
  ∀ k, Search.valid a c y → Search.before a c y s k →
    ∀ d e, graph s k d → Search.fits a c y k e → ¬below e d

/-- `Search.Pick` specialized to a pair of counterexamples `(fst Y, snd Y)`. -/
def pickAt (a : Program) (c : Search.Query M) (v s Y : Bits M) : Prop :=
  (outcomeBase a c v s ∧ bestAt a c s (fst Y)) ∨
  (Search.Empty v ∧ Search.Empty s ∧ ¬Search.valid a c (snd Y))

/-- `Chart.Advice` with every `Search.Pick` specialized to `Y`. -/
def adviceAt (X : Bits M) (p : Program) (E A Y : Bits M) : Prop :=
  clean A = A ∧
    ∀ i q, pickAt p ⟨X, part E i, q⟩ (answer A i q) (record A i q) Y

/-- `Chart.Law` with `Advice` specialized to `Y`. -/
def lawAt (X : Bits M) (p : Program) (E : Bits M) (g : Num M → Bits M) (Y : Bits M) : Prop :=
  adviceAt X p E (g (slot 2 (zero M))) Y ∧
    ∀ k, g k = emit X E (g (slot 2 (zero M))) k

/-- `Chart.Founded` specialized to a single subset `T`. -/
def foundedAt (L : Frame M) (T : Bits M) : Prop :=
  (∃ i, L.field i ∧ T i) →
    ∃ i, L.field i ∧ T i ∧ ∀ j, L.lt j i → ¬T j

/-- `Chart.Follows` at every position specialized to an evaluation `T` and advice test `Y`. -/
def followsAt (X : Bits M) (h : Nat) (p : Program) (L : Frame M) (T Y : Bits M) : Prop :=
  ∀ a, L.field a → Solves X h L a T → lawAt X p (deck X L a T) (L.entry a) Y

/-- `Chart.Numbered` specialized to a single root evaluation `T`. -/
def numberedAt (X : Bits M) (h : Nat) (L : Frame M) (T : Bits M) : Prop :=
  Solves X h L (zero M) T → ∀ i, L.field i → Names T i i

/-- Arithmetic inspection of a candidate canonical name `s` against test reals `T` and `Y`. -/
def inspect (X : Bits M) (h : Nat) (p : Program) (s T Y : Bits M) : Prop :=
  (∃ j, s = name (view s) j) ∧
  Linear (view s) ∧
  foundedAt (view s) T ∧
  followsAt X h p (view s) T Y ∧
  Tidy (view s) ∧
  (view s).field (zero M) ∧
  numberedAt X h (view s) T

private theorem pickAt_iff (hm : Theory.Models M (BMSBounds.theory n))
    {a : Program} {c : Search.Query M} {v s : Bits M} :
    Search.Pick a c v s ↔ ∀ Y, Present Y → pickAt a c v s Y := by
  constructor
  · rintro (⟨hv, ht, hc, hb⟩ | ⟨ev, es, hnv⟩) Y pY
    · exact Or.inl ⟨⟨hv, ht, hc⟩, fun k vy bf d e gd fe => hb k (fst Y) (pY.part hm _) vy bf d e gd fe⟩
    · exact Or.inr ⟨ev, es, hnv (snd Y) (pY.part hm _)⟩
  · intro h
    obtain ⟨R⟩ := M.nonempty S
    have h0 : Present (bits R) := ⟨R, rfl⟩
    by_contra hno
    have hL : ¬(outcomeBase a c v s ∧ ∀ y, Present y → bestAt a c s y) := fun ⟨hb, hall⟩ =>
      hno (Or.inl ⟨hb.1, hb.2.1, hb.2.2, fun k y py vy bf d e gd fe => hall y py k vy bf d e gd fe⟩)
    have hR : ¬(Search.Empty v ∧ Search.Empty s ∧ ∀ z, Present z → ¬Search.valid a c z) := fun hr =>
      hno (Or.inr hr)
    have exL : ∃ y, Present y ∧ ¬(outcomeBase a c v s ∧ bestAt a c s y) := by
      by_cases hb : outcomeBase a c v s
      · have hnb : ¬∀ y, Present y → bestAt a c s y := fun hall => hL ⟨hb, hall⟩
        push Not at hnb
        obtain ⟨y, py, ny⟩ := hnb
        exact ⟨y, py, fun hc => ny hc.2⟩
      · exact ⟨bits R, h0, fun hc => hb hc.1⟩
    have exR : ∃ z, Present z ∧ ¬(Search.Empty v ∧ Search.Empty s ∧ ¬Search.valid a c z) := by
      by_cases he : Search.Empty v ∧ Search.Empty s
      · have hnv : ¬∀ z, Present z → ¬Search.valid a c z := fun hall => hR ⟨he.1, he.2, hall⟩
        push Not at hnv
        obtain ⟨z, pz, vz⟩ := hnv
        exact ⟨z, pz, fun hc => hc.2.2 vz⟩
      · exact ⟨bits R, h0, fun hc => he ⟨hc.1, hc.2.1⟩⟩
    obtain ⟨y, py, ny⟩ := exL
    obtain ⟨z, pz, nz⟩ := exR
    have hyz := h (mix y z) (present_mix hm py pz)
    unfold pickAt at hyz
    rw [fst_mix hm, snd_mix hm] at hyz
    exact hyz.elim ny nz

/-- `inspect` over all present pairs `(T, Y)` characterizes `(Chart.names X h p).ok s`. -/
theorem inspect_iff (hm : Theory.Models M (BMSBounds.theory n))
    (X : Bits M) (h : Nat) (p : Program) (s : Bits M) :
    (names X h p).ok s ↔ ∀ T Y, Present T → Present Y → inspect X h p s T Y := by
  constructor
  · rintro ⟨hname, ⟨hlin, hfd, hfol⟩, htidy, hroot, hnum⟩ T Y pT pY
    refine ⟨hname, hlin, hfd T pT, ?_, htidy, hroot, fun hsol => hnum T pT hsol⟩
    intro a fa hsol
    obtain ⟨⟨hclean, hpick⟩, hemit⟩ := hfol a fa T pT hsol
    exact ⟨⟨hclean, fun i q => (pickAt_iff hm).mp (hpick i q) Y pY⟩, hemit⟩
  · intro hall
    obtain ⟨R⟩ := M.nonempty S
    have h0 : Present (bits R) := ⟨R, rfl⟩
    have base := hall (bits R) (bits R) h0 h0
    refine ⟨base.1, ⟨base.2.1, ?_, ?_⟩, base.2.2.2.2.1, base.2.2.2.2.2.1, ?_⟩
    · intro T pT
      exact (hall T (bits R) pT h0).2.2.1
    · intro a fa T pT hsol
      have hlaw := fun Y pY => (hall T Y pT pY).2.2.2.1 a fa hsol
      have hlaw0 := hlaw (bits R) h0
      refine ⟨⟨hlaw0.1.1, fun i q => (pickAt_iff hm).mpr fun Y pY => (hlaw Y pY).1.2 i q⟩, hlaw0.2⟩
    · intro T pT hsol
      exact (hall T (bits R) pT h0).2.2.2.2.2.2 hsol

theorem outcomeBase_ar {C : Context M} {a : Program} {c : C.D → Search.Query M} {v s : C.D → Bits M}
    (hc : Search.Params C c) (hv : C.V v) (hs : C.V s) :
    C.Ar (fun z => outcomeBase a (c z) (v z) (s z)) := by
  unfold outcomeBase
  refine Ar.and (Search.validAr hc hv) (Ar.and ?_ ?_)
  · unfold Search.trim; col_arith
  · apply Ar.all
    apply Ar.ex
    exact Ar.and (Search.chosenAr hs.wk.wk (Tm.last C).wk (Tm.last C.more))
      (Search.fitsAr hc.wk.wk hv.wk.wk (Tm.last C).wk (Tm.last C.more))

theorem bestAt_ar {C : Context M} {a : Program} {c : C.D → Search.Query M} {s y : C.D → Bits M}
    (hc : Search.Params C c) (hs : C.V s) (hy : C.V y) :
    C.Ar (fun z => bestAt a (c z) (s z) (y z)) := by
  unfold bestAt
  apply Ar.all
  refine Ar.imp (Search.validAr hc.wk hy.wk) ?_
  refine Ar.imp (Search.beforeAr hc.wk hy.wk hs.wk (Tm.last C)) ?_
  apply Ar.all
  apply Ar.all
  refine Ar.imp (graphAr hs.wk.wk.wk (Tm.last C).wk.wk (Tm.last C.more).wk) ?_
  refine Ar.imp (Search.fitsAr hc.wk.wk.wk hy.wk.wk.wk (Tm.last C).wk.wk (Tm.last C.more.more)) ?_
  exact (Ar.below (Tm.last C.more.more) (Tm.last C.more).wk).neg

theorem pickAt_ar {C : Context M} {a : Program} {c : C.D → Search.Query M}
    {v s Y : C.D → Bits M} (hc : Search.Params C c) (hv : C.V v) (hs : C.V s) (hY : C.V Y) :
    C.Ar (fun z => pickAt a (c z) (v z) (s z) (Y z)) := by
  unfold pickAt
  refine Ar.or (Ar.and (outcomeBase_ar hc hv hs) (bestAt_ar hc hs (fstV hY))) ?_
  refine Ar.and ?_ (Ar.and ?_ (Search.validAr hc (sndV hY)).neg)
  · unfold Search.Empty; col_arith
  · unfold Search.Empty; col_arith

theorem adviceAt_ar {C : Context M} (p : Program) {X E A Y : C.D → Bits M}
    (hx : C.V X) (hE : C.V E) (hA : C.V A) (hY : C.V Y) :
    C.Ar (fun z => adviceAt (X z) p (E z) (A z) (Y z)) := by
  unfold adviceAt
  refine Ar.and ((cleanV hA).eq hA) ?_
  apply Ar.all
  apply Ar.all
  have hc : Search.Params C.more.more (fun z => ⟨X z.1.1, part (E z.1.1) z.1.2, z.2⟩) :=
    ⟨hx.wk.wk, hE.wk.wk.part (Tm.last C).wk, Tm.last C.more⟩
  have hraw : C.more.more.V (fun z => answer (A z.1.1) z.1.2 z.2) :=
    fstV ((hA.wk.wk.part (Tm.last C).wk).part (Tm.last C.more))
  have hrec : C.more.more.V (fun z => record (A z.1.1) z.1.2 z.2) :=
    sndV ((hA.wk.wk.part (Tm.last C).wk).part (Tm.last C.more))
  exact pickAt_ar hc hraw hrec hY.wk.wk

theorem lawAt_ar {C : Context M} (p : Program) {X E Y : C.D → Bits M}
    {L : C.D → Frame M} {a : C.D → Num M}
    (hx : C.V X) (hE : C.V E) (hl : Symbols C L) (ha : C.Tm a) (hY : C.V Y) :
    C.Ar (fun z => lawAt (X z) p (E z) ((L z).entry (a z)) (Y z)) := by
  unfold lawAt
  have hslot : C.Tm (fun _ => slot 2 (zero M)) := by unfold slot; col_arith
  refine Ar.and (adviceAt_ar p hx hE (hl.entry ha hslot) hY) ?_
  apply Ar.all
  exact (hl.wk.entry ha.wk (Tm.last C)).eq (emitV hx.wk hE.wk (hl.wk.entry ha.wk hslot.wk) (Tm.last C))

theorem foundedAt_ar {C : Context M} {L : C.D → Frame M} {T : C.D → Bits M}
    (hl : Symbols C L) (hT : C.V T) :
    C.Ar (fun z => foundedAt (L z) (T z)) := by
  unfold foundedAt
  frame_arith

theorem followsAt_ar {C : Context M} (h : Nat) (p : Program)
    {X T Y : C.D → Bits M} {L : C.D → Frame M}
    (hx : C.V X) (hl : Symbols C L) (hT : C.V T) (hY : C.V Y) :
    C.Ar (fun z => followsAt (X z) h p (L z) (T z) (Y z)) := by
  unfold followsAt
  apply Ar.all
  refine Ar.imp (hl.wk.on (Tm.last C)) ?_
  refine Ar.imp (solvesAr h hx.wk hl.wk (Tm.last C) hT.wk) ?_
  exact lawAt_ar p hx.wk (deckV hx.wk hl.wk (Tm.last C) hT.wk) hl.wk (Tm.last C) hY.wk

theorem numberedAt_ar {C : Context M} (h : Nat) {X T : C.D → Bits M} {L : C.D → Frame M}
    (hx : C.V X) (hl : Symbols C L) (hT : C.V T) :
    C.Ar (fun z => numberedAt (X z) h (L z) (T z)) := by
  unfold numberedAt
  refine Ar.imp (solvesAr h hx hl (Tm.zero C) hT) ?_
  apply Ar.all
  refine Ar.imp (hl.wk.on (Tm.last C)) ?_
  exact namesAr hT.wk (Tm.last C) (Tm.last C)

/-- `inspect` is uniformly arithmetic in varying `X, s, T, Y`. -/
theorem inspect_ar {C : Context M} (h : Nat) (p : Program)
    {X s T Y : C.D → Bits M}
    (hx : C.V X) (hs : C.V s) (hT : C.V T) (hY : C.V Y) :
    C.Ar (fun z => inspect (X z) h p (s z) (T z) (Y z)) := by
  have hv := Symbols.view hs
  unfold inspect
  refine Ar.and (Ar.ex (hs.wk.eq (nameV hv.wk (Tm.last C)))) ?_
  refine Ar.and (linearAr hv) ?_
  refine Ar.and (foundedAt_ar hv hT) ?_
  refine Ar.and (followsAt_ar h p hx hv hT hY) ?_
  refine Ar.and (tidyAr hv) ?_
  exact Ar.and (hv.on (Tm.zero C)) (numberedAt_ar h hx hv hT)

/-- Validity of canonical chart names is `Π¹₁` over `X`, presented as the complement
of an arithmetic bad-code matrix. -/
theorem name_bad_code (hm : Theory.Models M (BMSBounds.theory n))
    (X : Bits M) (h : Nat) (p : Program) :
    ∃ F : Matrix M, ArithmeticMatrix X F ∧
      ∀ s, (names X h p).ok s ↔ ¬∃ v, Present v ∧ F (zero M) s v := by
  refine ⟨fun _ s v => ¬inspect X h p s (fst v) (snd v), ?_, ?_⟩
  · intro C d s v hx _ hs hv
    exact (inspect_ar h p hx hs (fstV hv) (sndV hv)).neg
  · intro s
    rw [inspect_iff hm X h p s]
    constructor
    · intro hall ⟨v, pv, hbad⟩
      exact hbad (hall (fst v) (snd v) (pv.part hm _) (pv.part hm _))
    · intro hno T Y pT pY
      by_contra hbad
      refine hno ⟨mix T Y, present_mix hm pT pY, ?_⟩
      simpa only [fst_mix hm, snd_mix hm] using hbad

end TR0.Higher
