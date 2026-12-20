import TR0.Higher.Positions

/-!
# Rebuilding normal chart names from their spans

Characterizes a normal chart name `s = name L j` arithmetically from its root
evaluation deck `E` and root advice real `R`, proves this characterization is
unique and arithmetic, and deduces that every present valid name belongs to any
`Rich X A` domain containing its span (and in particular to `(names X h p).dom`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero succ)
open BMSBounds.ColumnDescent (Bits part Present Context Matrix ArithmeticMatrix)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (Domain Program)
open BMSBounds.Ramified (Master Rich fst snd mix fst_mix snd_mix slot)
open BMSBounds.Ramified.Chart
  (Normal Tidy name view emit emitV names Symbols nameV tidyAr evalAt unpack view_name
   span_eq adequate)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Arithmetic predicate asserting that `s` is the canonical chart name at top
column `j` of the tidy frame determined by root evaluation deck `E` and root
advice real `R`. -/
def Matches (X E R : Bits M) (j : Num M) (s : Bits M) : Prop :=
  s = name (view s) j ∧
  Tidy (view s) ∧
  (∀ i, (view s).field i ↔ position X E i) ∧
  (∀ i k, (view s).lt i k ↔ position X E i ∧ position X E k ∧ earlierTerm X E i k) ∧
  (∀ k, (view s).entry (zero M) k = emit X E R k) ∧
  (∀ i, (view s).field i → i ≠ zero M → ∀ k, (view s).entry i k = part E (succ (pair i k)))

/-- Any two reals matching the same `(X, E, R, j)` are equal. -/
theorem matches_unique {X E R s t : Bits M} {j : Num M}
    (hs : Matches X E R j s) (ht : Matches X E R j t) : s = t := by
  have hfield : (view s).field = (view t).field :=
    funext fun i => propext ((hs.2.2.1 i).trans (ht.2.2.1 i).symm)
  have hlt : ∀ i k, (view s).field i → (view s).field k →
      ((view s).lt i k ↔ (view t).lt i k) :=
    fun i k _ _ => (hs.2.2.2.1 i k).trans (ht.2.2.2.1 i k).symm
  have hentry : ∀ i, (view s).field i → (view s).entry i = (view t).entry i := by
    intro i fi
    by_cases hi : i = zero M
    · rw [hi]
      funext k
      rw [hs.2.2.2.2.1 k, ht.2.2.2.2.1 k]
    · funext k
      rw [hs.2.2.2.2.2 i fi hi k, ht.2.2.2.2.2 i (hfield ▸ fi) hi k]
  have hview : view s = view t := hs.2.1.ext ht.2.1 hfield hlt hentry
  rw [hs.1, ht.1, hview]

/-- The checking predicate `Matches` is uniformly arithmetic in `j`, `p = mix E R`,
and `s`. -/
theorem matches_ar (X : Bits M) :
    ArithmeticMatrix X (fun j p s => Matches X (fst p) (snd p) j s) := by
  intro C j p s hx hj hp hs
  let hv := Symbols.view hs
  let hE : C.V (fun z => fst (p z)) := BMSBounds.Ramified.Chart.fstV hp
  let hR : C.V (fun z => snd (p z)) := BMSBounds.Ramified.Chart.sndV hp
  unfold Matches
  refine Ar.and (hs.eq (nameV hv hj)) ?_
  refine Ar.and (tidyAr hv) ?_
  refine Ar.and (Ar.all (Ar.iff (hv.wk.on (Tm.last C))
    (position_ar hx.wk hE.wk (Tm.last C)))) ?_
  refine Ar.and (Ar.all (Ar.all (Ar.iff (hv.wk.wk.lt (Tm.last C).wk (Tm.last C.more))
    (Ar.and (position_ar hx.wk.wk hE.wk.wk (Tm.last C).wk)
      (Ar.and (position_ar hx.wk.wk hE.wk.wk (Tm.last C.more))
        (earlierTerm_ar hx.wk.wk hE.wk.wk (Tm.last C).wk (Tm.last C.more))))))) ?_
  refine Ar.and (Ar.all ((hv.wk.entry (Tm.zero C.more) (Tm.last C)).eq
    (emitV hx.wk hE.wk hR.wk (Tm.last C)))) ?_
  exact Ar.all (Ar.imp (hv.wk.on (Tm.last C))
    (Ar.imp (Ar.eq (Tm.last C) (Tm.zero C.more)).neg
      (Ar.all ((hv.wk.wk.entry (Tm.last C).wk (Tm.last C.more)).eq
        (hE.wk.wk.part (((Tm.last C).wk.pair (Tm.last C.more)).succ))))))

/-- Every present valid chart name lies in any `Rich X A` domain containing its
entire span. -/
theorem name_in_span {X : Bits M} {h : Nat} {p : Program}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (mp : Master X p) {A : Domain M} (rich : Rich X A)
    {s : Bits M} (ps : Present s) (os : (names X h p).ok s)
    (sub : ∀ v, (names X h p).span s v → A v) : A s := by
  obtain ⟨L, j, l, rfl⟩ := unpack hm ps os
  obtain ⟨T, t⟩ := evalAt hm hn cx l.internal h (zero M)
  let E := BMSBounds.Ramified.Chart.deck X L (zero M) T
  let R := L.entry (zero M) (slot 2 (zero M))
  have hE : A E := sub E (by
    rw [span_eq hm l]
    exact l.toValid.has_deck hm l.root t)
  have hR : A R := sub R (by
    rw [span_eq hm l]
    exact ⟨zero M, slot 2 (zero M), l.root, rfl⟩)
  have hmatch : Matches X E R j (name L j) := by
    refine ⟨by rw [view_name hm], ?_, ?_, ?_, ?_, ?_⟩
    · rw [view_name hm]
      exact l.tidy
    · intro i
      rw [view_name hm]
      exact (position_iff hm hn cx mp l t i).symm
    · intro i k
      rw [view_name hm]
      exact order_iff hm hn cx mp l t
    · intro k
      rw [view_name hm]
      exact ((l.follows (zero M) l.root).law t).2 k
    · intro i fi ne k
      rw [view_name hm] at fi ⊢
      exact row_read hm hn cx l t fi ne
  have wit : Matches X (fst (mix E R)) (snd (mix E R)) j (name L j) := by
    simpa only [fst_mix hm, snd_mix hm] using hmatch
  obtain ⟨v, hv, hmv⟩ := rich.choose (F := fun j p s => Matches X (fst p) (snd p) j s)
    (rich.join hE hR) (matches_ar X) j ⟨name L j, ps, wit⟩
  simp only [fst_mix hm, snd_mix hm] at hmv
  exact matches_unique hmv hmatch ▸ hv

/-- Every present valid chart name belongs to `(names X h p).dom`. -/
theorem name_in_catalogue {X : Bits M} {h : Nat} {p : Program}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 2 ≤ n)
    (cx : Present X) (mp : Master X p)
    {s : Bits M} (ps : Present s) (os : (names X h p).ok s) :
    (names X h p).dom s := by
  have ad := adequate hm hn cx h mp
  exact name_in_span hm (by omega) cx mp ad.rich ps os
    (fun v ⟨i, hi⟩ => hi ▸ ad.nested.sub ps os i)

end TR0.Higher
