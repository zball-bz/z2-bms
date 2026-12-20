import Forest.Closure
import Ramified.Rich

/-!
# Absoluteness of the least-closure predicate `W`

Defines `Absolute`, which quantifies over all `Present` inductive families
rather than only the coded columns of a single parameter `u`, and proves that
it agrees with `W` over any `Rich` domain `owns u` containing the anchor `a`
(without assuming `u` itself is `Present`).

Main results:
- `Absolute`: domain-independent closure predicate over all `Present`
  inductive families.
- `absolute_iff`: `Absolute D L P a d p f ↔ W D L P u a d p f` for any
  `Rich (bits X) (owns u)` with `owns u a`.
- `transfer_W`: `W D L P u a d p f ↔ W D L P v a d p f` between any two
  rich domains owning `a`.
- `Absolute.weaken`, `Absolute.test`, `absolute_inductive`: closure properties
  of `Absolute` requiring only `Maps D h`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present Language Matrix ArithmeticMatrix)
open BMSBounds.Forest
  (Family Calls CallsAr Ops Readable Stack Along Maps InductiveOn W read arg argAr arg_inj
    readAr indAr)
open BMSBounds.Ramified (Rich)

variable {M : Structure.{0, 0, 0, 0} sig} {n h : Nat}

/-- Membership in every `Present` inductive family, even after weakening
along any admissible map of parameters preserving the anchor. -/
def Absolute {X : Real M} (D : Ops M) (L : Language (bits X) h) (P : Calls M) (a : Bits M) :
    Family M :=
  fun d p f => ∀ m q t g, Stack L a m q → Along D a d p m q t → D.move t f = g →
    ∀ K : Bits M, Present K → InductiveOn D L P a (read K) → read K m q g

/-- Over any rich domain `owns u` containing `a`, `W` is independent of `u`
and agrees with `Absolute`. No assumption that `u` itself is `Present`. -/
theorem absolute_iff {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {u a : Bits M} {d p f : Num M} [Readable D]
    (hm : Theory.Models M (BMSBounds.theory n))
    (pc : CallsAr (bits X) P)
    (r : Rich (bits X) (owns u))
    (ha : owns u a) :
    Absolute D L P a d p f ↔ W D L P u a d p f := by
  constructor
  · intro hab m q t g sq ext eq l cK
    exact hab m q t g sq ext eq (part u l) (r.real ⟨l, rfl⟩) cK
  · intro hw m q t g sq ext eq K pK cK
    by_contra hnot
    let F : Matrix M := fun b a' K' =>
      InductiveOn D L P a' (read K') ∧ ∃ m' q' g', b = arg m' q' g' ∧ ¬ read K' m' q' g'
    have ar : ArithmeticMatrix (bits X) F := by
      intro C b₀ a₀ K₀ hx hb ha₀ hK
      unfold F
      repeat' with_reducible (first | apply indAr pc | apply readAr | apply argAr | col_atom)
    obtain ⟨K', ⟨l, rfl⟩, cK', m', q', g', heq, hnot'⟩ :=
      r.choose ha ar (arg m q g) ⟨K, pK, cK, m, q, g, rfl, hnot⟩
    obtain ⟨rfl, rfl, rfl⟩ := arg_inj hm heq
    exact hnot' (hw m q t g sq ext eq l cK')

/-- Transfer of `W` between any two rich domains owning `a`, without assuming
the codes `u` or `v` themselves are `Present`. -/
theorem transfer_W {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {u v a : Bits M} {d p f : Num M} [Readable D]
    (hm : Theory.Models M (BMSBounds.theory n))
    (pc : CallsAr (bits X) P)
    (r₁ : Rich (bits X) (owns u)) (r₂ : Rich (bits X) (owns v))
    (hu : owns u a) (hv : owns v a) :
    W D L P u a d p f ↔ W D L P v a d p f :=
  (absolute_iff hm pc r₁ hu).symm.trans (absolute_iff hm pc r₂ hv)

/-- `Absolute` is preserved under weakening along `Along`. -/
theorem Absolute.weaken {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {a : Bits M} {d p f m q t : Num M}
    (maps : Maps D h) (hab : Absolute D L P a d p f) (v : Along D a d p m q t) :
    Absolute D L P a m q (D.move t f) := by
  intro l r b y sr ext eq K pK cK
  obtain ⟨j, comp, move⟩ := Along.comp maps v ext
  exact hab l r j y sr comp ((move f).trans eq) K pK cK

/-- Applying `Absolute` directly at the identity map. -/
theorem Absolute.test {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {a : Bits M} {d p f : Num M} {K : Bits M}
    (maps : Maps D h) (s : Stack L a d p) (hab : Absolute D L P a d p f)
    (pK : Present K) (closed : InductiveOn D L P a (read K)) :
    read K d p f := by
  obtain ⟨t, e, fixed⟩ := Along.refl maps a d p
  exact hab d p t f s e (fixed f) K pK closed

/-- `Absolute` is itself inductive under `Maps D h`. -/
theorem absolute_inductive {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    (maps : Maps D h) (a : Bits M) :
    InductiveOn D L P a (Absolute D L P a) := by
  rintro d p f _ vf ready m q t _ s atQ rfl K pK cK
  apply cK m q _ s (maps.valid atQ.1 vf)
  intro k r b y sr ext eq z mv
  obtain ⟨j, comp, move⟩ := Along.comp maps atQ ext
  exact Absolute.test maps sr (ready k r j y sr comp ((move f).trans eq) z mv) pK cK

#print axioms absolute_iff
#print axioms transfer_W
#print axioms Absolute.weaken
#print axioms Absolute.test
#print axioms absolute_inductive

end TR0.LowerBound
