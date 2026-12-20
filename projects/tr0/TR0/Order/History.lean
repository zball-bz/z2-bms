import TR0.Order.KB
import TR0.Order.Run
import TR0.Order.Cascade

/-!
# Kleene-Brouwer well-ordering and density of transition histories

Proves that whenever a readable tape `t` satisfies `Tree t`, `E` is coded, and
`s` is internally reachable in `E`, the Kleene-Brouwer order `KB t` is an
internal well-order on the valid runs `Run t E s` (`history_wo`). Also proves
that live runs have strict valid predecessors (`history_below`), strict valid
interpolants below any live run (`history_fresh`), and cofinal extensions along
edges of `E` (`history_cofinal`).
-/

namespace TR0.Order

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num zero succ pair)
open BMSBounds.ColumnDescent (Bits bits Present Context)
open BMSBounds.RelativeChains (Graph)

variable {M : Structure.{0, 0, 0, 0} sig}

private theorem at_ar {t : Tape M} [Readable t] {C : Context M}
    {fs fx fu : C.D → Num M} (hs : C.Tm fs) (hx : C.Tm fx) (hu : C.Tm fu) :
    C.Ar (fun v => At t (fs v) (fx v) (fu v)) := by
  have hnil : C.Ar (fun v => fx v = t.nil) :=
    (Readable.nil hx).congr fun _ => eq_comm
  have hbase : C.Ar (fun v => fx v = t.nil ∧ fu v = fs v) :=
    hnil.and (Context.Ar.eq hu hs)
  have hstep : C.Ar (fun v => fx v ≠ t.nil ∧ ∃ j, t.last (fx v) = pair j (succ (fu v))) :=
    hnil.neg.and (Context.Ar.ex (Readable.last hx.wk ((Context.Tm.last C).pair hu.wk.succ)))
  exact hbase.or hstep

/-- A readable tree's Kleene-Brouwer order well-orders the valid runs of any
coded graph `E` starting from an internally reachable state `s`. -/
theorem history_wo {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} [Readable t] (ht : Tree t) {E : Graph M} {s : Num M}
    (hc : Coded E) (hr : Reached E s) : WO (Run t E s) (KB t) := by
  have hlin := kb_linear hm ht (Run t E s)
  have hdom : Present (Run t E s) := run_present hm t hc s
  have hrel : Coded (KB t) := kb_coded hm t
  refine ⟨hlin, hdom, hrel, ?_⟩
  intro P hP hex
  let S : Bits M := fun x => Run t E s x ∧ P x
  have hS : Present S := by
    obtain ⟨RR, hRR⟩ := hdom
    obtain ⟨RP, hRP⟩ := hP
    obtain ⟨C, ⟨w⟩, hRV, hPV, _⟩ :=
      Context.parameters RR RP (zero M) (zero M) (zero M) (zero M)
    have tx : C.more.Tm (fun v => v.2) := Context.Tm.last C
    have har : C.more.Ar (fun v => S v.2) :=
      ((hRV.wk.atTm tx).congr fun _ => by rw [hRR]).and
        ((hPV.wk.atTm tx).congr fun _ => by rw [hRP])
    obtain ⟨RS, hRS⟩ := Context.line hm w S har
    exact ⟨RS, funext fun x => propext (hRS x)⟩
  let Q : Bits M := fun u => ∀ p, Run t E s p → At t s p u → Good t S p
  have hQ : Present Q := by
    obtain ⟨RR, hRR⟩ := hdom
    obtain ⟨RG, hRG⟩ := present_good hm t hS
    obtain ⟨C, ⟨w⟩, hRV, hGV, hs, _⟩ :=
      Context.parameters RR RG s (zero M) (zero M) (zero M)
    have tu : C.more.more.Tm (fun v => v.1.2) := (Context.Tm.last C).wk
    have tp : C.more.more.Tm (fun v => v.2) := Context.Tm.last C.more
    have hRp : C.more.more.Ar (fun v => Run t E s v.2) :=
      (hRV.wk.wk.atTm tp).congr fun _ => by rw [hRR]
    have hGp : C.more.more.Ar (fun v => Good t S v.2) :=
      (hGV.wk.wk.atTm tp).congr fun _ => by rw [hRG]
    have hAtp : C.more.more.Ar (fun v => At t s v.2 v.1.2) :=
      at_ar hs.wk.wk tp tu
    have har : C.more.Ar (fun v => Q v.2) := (hRp.imp (hAtp.imp hGp)).all
    obtain ⟨RQ, hRQ⟩ := Context.line hm w Q har
    exact ⟨RQ, funext fun u => propext (hRQ u)⟩
  have hQprog : ∀ u, (∀ v, E u v → Q v) → Q u := by
    intro u ih p hp hat
    apply good_of_children hm ht hS
    intro a
    by_cases hgood : Run t E s (t.push p a)
    · obtain ⟨_, u', hat', j, htick⟩ := (run_push_iff ht).mp hgood
      have hu' : u' = u := at_unique hm hat' hat
      subst u'
      rcases htick with hterm | ⟨v, hv, huv⟩
      · have hnoext : ∀ x, t.pref (t.push p a) x → Run t E s x → x = t.push p a := by
          intro x hsub hxR
          by_contra hne
          obtain ⟨b, hpb⟩ := ht.next hsub (Ne.symm hne)
          obtain ⟨_, w, hatw, _⟩ := (run_push_iff ht).mp (hxR.prefix_of ht hpb)
          obtain ⟨k, hk⟩ := (at_push_iff ht).mp hatw
          have hzw : zero M = succ w :=
            (BMSBounds.FragmentPairing.injective hm (hterm.symm.trans hk)).2
          exact hm _ .nonzero w hzw.symm
        intro ⟨x, hsub, hxS⟩
        have hx_eq : x = t.push p a := hnoext x hsub hxS.1
        subst hx_eq
        refine ⟨t.push p a, ht.refl _, hxS, fun y hpy hyx hyS => ?_⟩
        have hy_eq : y = t.push p a := hnoext y hpy hyS.1
        subst hy_eq
        exact hlin.irr hxS.1 hyx
      · exact ih v huv (t.push p a) hgood ((at_push_iff ht).mpr ⟨j, hv⟩)
    · intro ⟨x, hsub, hxS⟩
      exact (hgood (hxS.1.prefix_of ht hsub)).elim
  have hGnil : Good t S t.nil := hr Q hQ hQprog t.nil (run_nil ht) at_nil
  obtain ⟨x, _, ⟨hxR, hxP⟩, hmin⟩ :=
    hGnil (by obtain ⟨x, hxR, hxP⟩ := hex; exact ⟨x, ht.nil x, hxR, hxP⟩)
  exact ⟨x, hxR, hxP, fun y hyR hyx hyP => hmin y (ht.nil y) hyx ⟨hyR, hyP⟩⟩

private theorem kb_push_parent {t : Tape M} (ht : Tree t) (p c : Num M) :
    KB t (t.push p c) p :=
  kb_iff.mpr (Or.inl ⟨ht.up p c, fun h => ht.strict p c (h ▸ ht.refl p)⟩)

private theorem push_between {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} (ht : Tree t) {i p b : Num M} (hip : KB t i p) :
    ∃ j, KB t i (t.push p (pair j b)) ∧ KB t (t.push p (pair j b)) p := by
  rcases kb_iff.mp hip with ⟨hpi, hne⟩ | ⟨r, a, c, hi, hp, hac⟩
  · obtain ⟨a, hpa⟩ := ht.next hpi hne
    obtain ⟨j, hlt⟩ := ticket_large hm a b
    exact ⟨j, kb_iff.mpr (Or.inr ⟨p, a, pair j b, hpa, ht.refl _, hlt⟩), kb_push_parent ht p _⟩
  · exact ⟨zero M, kb_iff.mpr (Or.inr ⟨r, a, c, hi, ht.trans hp (ht.up p _), hac⟩), kb_push_parent ht p _⟩

/-- Every live valid run has a strict valid predecessor via a terminal ticket. -/
theorem history_below {t : Tape M} (ht : Tree t) {E : Graph M} {s p x : Num M}
    (hp : Run t E s p) (hat : At t s p x) :
    ∃ q, Run t E s q ∧ KB t q p :=
  ⟨t.push p (pair (zero M) (zero M)),
    (run_push_iff ht).mpr ⟨hp, x, hat, zero M, Or.inl rfl⟩,
    kb_push_parent ht p _⟩

/-- Given any `i` strictly below a live valid run `p`, there is a valid run `q`
strictly between `i` and `p` obtained by appending a terminal ticket. -/
theorem history_fresh {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} (ht : Tree t) {E : Graph M} {s p x i : Num M}
    (hp : Run t E s p) (hat : At t s p x) (hip : KB t i p) :
    ∃ q, Run t E s q ∧ KB t i q ∧ KB t q p := by
  obtain ⟨j, hiq, hqp⟩ := push_between hm ht hip (b := zero M)
  exact ⟨t.push p (pair j (zero M)),
    (run_push_iff ht).mpr ⟨hp, x, hat, j, Or.inl rfl⟩, hiq, hqp⟩

/-- Given any `i` strictly below a live valid run `p` at state `x` and an edge
`E x y`, there is a valid run `q` at state `y` strictly between `i` and `p`. -/
theorem history_cofinal {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {t : Tape M} (ht : Tree t) {E : Graph M} {s p x i y : Num M}
    (hp : Run t E s p) (hat : At t s p x) (hip : KB t i p) (hxy : E x y) :
    ∃ q, Run t E s q ∧ At t s q y ∧ KB t i q ∧ KB t q p := by
  obtain ⟨j, hiq, hqp⟩ := push_between hm ht hip (b := succ y)
  exact ⟨t.push p (pair j (succ y)),
    (run_push_iff ht).mpr ⟨hp, x, hat, j, Or.inr ⟨y, rfl, hxy⟩⟩,
    (at_push_iff ht).mpr ⟨j, rfl⟩, hiq, hqp⟩

end TR0.Order
