import TR0.Higher.Maps
import TR0.Higher.Boolean
import TR0.Higher.Captured

/-!
# Indexing tasks, catalogue validity, and arithmetic tests

Packages `BMSBounds.Ramified.Task` as an `Indexed` query at level `d + 1`
(matching `Task` depth `d + 2`) via `probe_universal`, catalogue validity
`K.ok` at level `1` via `Library.bad` and `Rich.choose`, and arithmetic tests
at level `0` via `Indexed.matrix` and `Rich.seed`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num Real pair zero below)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part Present Matrix FilterTest ArithmeticMatrix ArithmeticFilter)
open ColumnDescent.Context (Ar Tm)
open RelativeChains (Domain)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- `Task` at depth `d + 2` over arithmetic parameter maps is `Indexed` at level `d + 1`. -/
theorem indexed_task (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M} (d : Nat)
    {x y : Num M → Bits M → Bits M} {b : Num M → Bits M → Num M} {w : Num M → Bits M → Bits M}
    (ax : AMap (bits X) x) (ay : AMap (bits X) y)
    (nb : NMap (bits X) b) (aw : AMap (bits X) w) :
    Indexed X (d + 1) (fun A t p => Task (bits X) (d + 2) A (x t p) (y t p) (b t p) (w t p)) := by
  let ok : Matrix M := fun t p v =>
    v = fst (w t p) ∧ script (bits X) (d + 2) (x t p) (y t p) (b t p) (w t p)
  let ban : FilterTest M := fun t p _ l j i e =>
    ∃ k u a, b t p = query k u a ∧ below k (number M (d + 2)) ∧ marked (w t p) k u l j i e
  have hok : ArithmeticMatrix (bits X) ok := by
    intro C t p v hX ht hp hv
    refine (hv.eq (aw.fst hX ht hp)).and ?_
    apply nb.bind hX ht hp
      (P := fun z u => script (bits X) (d + 2) (x (t z) (p z)) (y (t z) (p z)) u (w (t z) (p z)))
    exact scriptAr (d + 2) hX.wk (ax hX ht hp).wk (ay hX ht hp).wk (Tm.last C) (aw hX ht hp).wk
  have hban : ArithmeticFilter (bits X) ban := by
    intro C t p _ l j i e hX ht hp _ hl hj hi he
    apply nb.bind hX ht hp
      (P := fun z r => ∃ k u a, r = query k u a ∧ below k (number M (d + 2)) ∧
        marked (w (t z) (p z)) k u (l z) (j z) (i z) (e z))
    let C1 := C.more.more
    let C2 := C1.more
    let C3 := C2.more
    have tk : C3.Tm (fun z => z.1.1.2) := (Tm.last C.more).wk.wk
    have tu : C3.Tm (fun z => z.1.2) := (Tm.last C1).wk
    have ta : C3.Tm (fun z => z.2) := Tm.last C2
    have tr : C3.Tm (fun z => z.1.1.1.2) := (Tm.last C).wk.wk.wk
    have tq : C3.Tm (fun z => query z.1.1.2 z.1.2 z.2) :=
      (Tm.number C3 3).pair (tk.pair (tu.pair ta))
    exact Ar.ex (Ar.ex (Ar.ex
      ((Ar.eq tr tq).and
        ((Ar.below tk (Tm.number C3 (d + 2))).and
          (markedAr (aw hX ht hp).wk.wk.wk.wk tk tu
            hl.wk.wk.wk.wk hj.wk.wk.wk.wk hi.wk.wk.wk.wk he.wk.wk.wk.wk)))))
  obtain ⟨d', hd', spec⟩ := probe_universal hm (X := X) (d + 1) ok ban hok hban
  refine ⟨d', hd', fun A r t p ap => (spec A r t p ap).trans ?_⟩
  have hagree : ∀ {k u l j i e}, below k (number M (d + 2)) →
      marked (w t p) k u l j i e →
      below l (number M (d + 1)) ∧
        (probe (bits X) A (d + 2) l e (input (w t p) j i) ↔
         probe (bits X) A (d + 1) l e (input (w t p) j i)) := by
    intro k u l j i e hk hm'
    have hl : below l (number M (d + 1)) := sub_level hm hk hm'.1
    exact ⟨hl, restrict hm (Nat.le_succ (d + 1)) hl⟩
  constructor
  · rintro ⟨v, _, ⟨rfl, hs⟩, hfilt⟩
    refine ⟨hs.1, hs.2.1, hs.2.2.1, fun k u a eq hk => ⟨hs.2.2.2 k u a eq hk, ?_⟩⟩
    rintro ⟨l, j, i, e, hm', hp⟩
    obtain ⟨hl, heq⟩ := hagree hk hm'
    exact hfilt l hl j i e ⟨k, u, a, eq, hk, hm'⟩ (heq.mpr hp)
  · intro ht
    refine ⟨fst (w t p), AMap.mem (f := fun t p => fst (w t p)) hm aw.fst r ap t,
      ⟨rfl, ht.1, ht.2.1, ht.2.2.1, fun k u a eq hk => (ht.2.2.2 k u a eq hk).1⟩, ?_⟩
    rintro l _ j i e ⟨k, u, a, eq, hk, hm'⟩ hp
    obtain ⟨_, heq⟩ := hagree hk hm'
    exact (ht.2.2.2 k u a eq hk).2 ⟨l, j, i, e, hm', heq.mp hp⟩

/-- Catalogue validity `K.ok` composed with an `AMap` is `Indexed` at level `1`. -/
theorem indexed_ok (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {K : Catalogue M} {H : Nat} (lib : Library X K H)
    {s : Num M → Bits M → Bits M} (as : AMap (bits X) s) :
    Indexed X 1 (fun _ b p => K.ok (s b p)) := by
  obtain ⟨F, hF, hok⟩ := lib.bad
  let G : Matrix M := fun b p v => F (zero M) (s b p) v
  have hG : ArithmeticMatrix (bits X) G :=
    fun {C} _ _ _ hX hb hp hv => hF hX (Tm.zero C) (as hX hb hp) hv
  refine ((Indexed.matrix hm hG).neg hm).congr fun A r b p ap => ?_
  rw [hok (s b p)]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨v, av, hv⟩
    exact ⟨v, r.real av, hv⟩
  · exact r.choose (as.mem hm r ap b) hF (zero M)

/-- An arithmetic test `ATest` is `Indexed` at level `0`. -/
theorem indexed_ar (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {f : Num M → Bits M → Prop} (af : ATest (bits X) f) :
    Indexed X 0 (fun _ b p => f b p) := by
  let G : Matrix M := fun b p _ => f b p
  have hG : ArithmeticMatrix (bits X) G :=
    fun hX hb hp _ => af hX hb hp
  exact (Indexed.matrix hm hG).congr fun _ r _ _ _ =>
    ⟨fun ⟨_, _, hf⟩ => hf, fun hf => ⟨bits X, r.seed, hf⟩⟩

end TR0.Higher
