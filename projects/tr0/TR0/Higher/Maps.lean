import Ramified.Witnesses

/-!
# Arithmetic maps, number selectors, and tests

Defines `AMap`, `NMap`, and `ATest` over an oracle `X`, proves presence and
`Rich X A` closure for `AMap`, adds existential binding and pairing/projection
combinators for `NMap` (using noncomputable pair selectors `numL` and `numR`),
and provides the basic `AMap` constructors.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num pair zero)
open FormalEndpoint (number)
open ColumnDescent (Bits part Present Context Matrix ArithmeticMatrix)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (Domain)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- An arithmetic map sending a number and a real (over oracle `X`) to a real. -/
def AMap (X : Bits M) (f : Num M → Bits M → Bits M) :=
  ∀ {C : ColumnDescent.Context M} {b p},
    C.V (fun _ => X) → C.Tm b → C.V p → C.V (fun z => f (b z) (p z))

/-- An arithmetic selector sending a number and a real (over oracle `X`) to a number. -/
def NMap (X : Bits M) (f : Num M → Bits M → Num M) :=
  ∀ {C : ColumnDescent.Context M} {b p v},
    C.V (fun _ => X) → C.Tm b → C.V p → C.Tm v → C.Ar (fun z => f (b z) (p z) = v z)

/-- An arithmetic predicate on a number and a real (over oracle `X`). -/
def ATest (X : Bits M) (f : Num M → Bits M → Prop) :=
  ∀ {C : ColumnDescent.Context M} {b p},
    C.V (fun _ => X) → C.Tm b → C.V p → C.Ar (fun z => f (b z) (p z))

/-- Every `AMap` preserves `Present`. -/
theorem AMap.present (hm : Theory.Models M (BMSBounds.theory n))
    {X p : Bits M} {f : Num M → Bits M → Bits M}
    (ar : AMap X f) (cx : Present X) (cp : Present p) (b : Num M) :
    Present (f b p) := by
  obtain ⟨XR, rfl⟩ := cx
  obtain ⟨PR, rfl⟩ := cp
  obtain ⟨C, ⟨c⟩, hX, hP, hb, _⟩ := Context.parameters XR PR b b b b
  exact (ar hX hb hP).realize hm c

/-- Every `AMap` maps members of a `Rich X A` domain into `A`. -/
theorem AMap.mem (hm : Theory.Models M (BMSBounds.theory n))
    {X p : Bits M} {A : Domain M} {f : Num M → Bits M → Bits M}
    (ar : AMap X f) (r : Rich X A) (ap : A p) (b : Num M) :
    A (f b p) := by
  let F : Matrix M := fun b' p' v => v = f b' p'
  have hF : ArithmeticMatrix X F := fun hX hb hp hv => hv.eq (ar hX hb hp)
  have wit : ∃ v, Present v ∧ F b p v :=
    ⟨f b p, ar.present hm (r.real r.seed) (r.real ap) b, rfl⟩
  obtain ⟨v, av, hv⟩ := r.choose ap hF b wit
  exact hv ▸ av

/-- Substitute an `NMap` result into an arithmetic predicate over `C.more`. -/
theorem NMap.bind {X : Bits M} {f : Num M → Bits M → Num M} (nf : NMap X f)
    {C : ColumnDescent.Context M} {b : C.D → Num M} {p : C.D → Bits M}
    {P : C.D → Num M → Prop}
    (hX : C.V (fun _ => X)) (hb : C.Tm b) (hp : C.V p)
    (hP : C.more.Ar (fun z => P z.1 z.2)) :
    C.Ar (fun z => P z (f (b z) (p z))) :=
  Ar.congr
    (Ar.ex (u := fun z u => f (b z) (p z) = u ∧ P z u)
      ((nf hX.wk hb.wk hp.wk (Tm.last C)).and hP))
    (fun _ => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩)

/-- Left projection of a coded pair of numbers, defaulting to `zero M`. -/
noncomputable def numL (t : Num M) : Num M :=
  open Classical in
  if h : ∃ a b, t = pair a b then h.choose else zero M

/-- Right projection of a coded pair of numbers, defaulting to `zero M`. -/
noncomputable def numR (t : Num M) : Num M :=
  open Classical in
  if h : ∃ a b, t = pair a b then h.choose_spec.choose else zero M

theorem numL_pair (hm : Theory.Models M (BMSBounds.theory n)) (a b : Num M) :
    numL (pair a b) = a := by
  classical
  have h : ∃ x y, pair a b = pair x y := ⟨a, b, rfl⟩
  simp only [numL, dif_pos h]
  exact (FragmentPairing.injective hm h.choose_spec.choose_spec).1.symm

theorem numR_pair (hm : Theory.Models M (BMSBounds.theory n)) (a b : Num M) :
    numR (pair a b) = b := by
  classical
  have h : ∃ x y, pair a b = pair x y := ⟨a, b, rfl⟩
  simp only [numR, dif_pos h]
  exact (FragmentPairing.injective hm h.choose_spec.choose_spec).2.symm

/-- Compose an `NMap` with the left pair selector `numL`. -/
theorem NMap.left (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {f : Num M → Bits M → Num M} (nf : NMap X f) :
    NMap X (fun b p => numL (f b p)) := by
  intro C b p v hX hb hp hv
  apply nf.bind hX hb hp (P := fun z u => numL u = v z)
  let D := C.more
  have hasPair : D.Ar (fun w => ∃ x y, w.2 = pair x y) :=
    Ar.ex (Ar.ex (Ar.eq (Tm.last C).wk.wk ((Tm.last D).wk.pair (Tm.last D.more))))
  have leftEq : D.Ar (fun w => ∃ x y, w.2 = pair x y ∧ x = v w.1) :=
    Ar.ex (Ar.ex ((Ar.eq (Tm.last C).wk.wk ((Tm.last D).wk.pair (Tm.last D.more))).and
      (Ar.eq (Tm.last D).wk hv.wk.wk.wk)))
  refine Ar.congr (leftEq.or (hasPair.neg.and (Ar.eq (Tm.zero D) hv.wk))) (fun w => ?_)
  by_cases h : ∃ x y, w.2 = pair x y
  · obtain ⟨x, y, heq⟩ := h
    rw [heq, numL_pair hm]
    constructor
    · rintro (⟨x', y', e, eq⟩ | ⟨no, _⟩)
      · exact (FragmentPairing.injective hm e).1.trans eq
      · exact (no ⟨x, y, rfl⟩).elim
    · intro eq
      exact .inl ⟨x, y, rfl, eq⟩
  · have hn : numL w.2 = zero M := by unfold numL; exact dif_neg h
    rw [hn]
    constructor
    · rintro (⟨x, y, e, _⟩ | ⟨_, eq⟩)
      · exact (h ⟨x, y, e⟩).elim
      · exact eq
    · intro eq
      exact .inr ⟨h, eq⟩

/-- Compose an `NMap` with the right pair selector `numR`. -/
theorem NMap.right (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {f : Num M → Bits M → Num M} (nf : NMap X f) :
    NMap X (fun b p => numR (f b p)) := by
  intro C b p v hX hb hp hv
  apply nf.bind hX hb hp (P := fun z u => numR u = v z)
  let D := C.more
  have hasPair : D.Ar (fun w => ∃ x y, w.2 = pair x y) :=
    Ar.ex (Ar.ex (Ar.eq (Tm.last C).wk.wk ((Tm.last D).wk.pair (Tm.last D.more))))
  have rightEq : D.Ar (fun w => ∃ x y, w.2 = pair x y ∧ y = v w.1) :=
    Ar.ex (Ar.ex ((Ar.eq (Tm.last C).wk.wk ((Tm.last D).wk.pair (Tm.last D.more))).and
      (Ar.eq (Tm.last D.more) hv.wk.wk.wk)))
  refine Ar.congr (rightEq.or (hasPair.neg.and (Ar.eq (Tm.zero D) hv.wk))) (fun w => ?_)
  by_cases h : ∃ x y, w.2 = pair x y
  · obtain ⟨x, y, heq⟩ := h
    rw [heq, numR_pair hm]
    constructor
    · rintro (⟨x', y', e, eq⟩ | ⟨no, _⟩)
      · exact (FragmentPairing.injective hm e).2.trans eq
      · exact (no ⟨x, y, rfl⟩).elim
    · intro eq
      exact .inl ⟨x, y, rfl, eq⟩
  · have hn : numR w.2 = zero M := by unfold numR; exact dif_neg h
    rw [hn]
    constructor
    · rintro (⟨x, y, e, _⟩ | ⟨_, eq⟩)
      · exact (h ⟨x, y, e⟩).elim
      · exact eq
    · intro eq
      exact .inr ⟨h, eq⟩

/-- Pair the results of two `NMap` selectors. -/
theorem NMap.pair {X : Bits M} {f g : Num M → Bits M → Num M}
    (nf : NMap X f) (ng : NMap X g) :
    NMap X (fun b p => DiagramColumns.pair (f b p) (g b p)) := by
  intro C b p v hX hb hp hv
  apply nf.bind hX hb hp (P := fun z x => DiagramColumns.pair x (g (b z) (p z)) = v z)
  apply ng.bind hX.wk hb.wk hp.wk (P := fun (w : C.more.D) y => DiagramColumns.pair w.2 y = v w.1)
  exact Ar.eq ((Tm.last C).wk.pair (Tm.last C.more)) hv.wk.wk

/-- The `NMap` returning its number argument. -/
theorem NMap.identity {X : Bits M} : NMap X (fun b _ => b) :=
  fun _ hb _ hv => Ar.eq hb hv

/-- The constant `NMap` returning a standard numeral `FormalEndpoint.number M k`. -/
theorem NMap.const {X : Bits M} (k : Nat) : NMap X (fun _ _ => number M k) :=
  fun {C} _ _ _ _ _ _ hv => Ar.eq (Tm.number C k) hv

/-- Compose an `AMap` with `Ramified.fst`. -/
theorem AMap.fst {X : Bits M} {f : Num M → Bits M → Bits M} (af : AMap X f) :
    AMap X (fun b p => Ramified.fst (f b p)) :=
  fun {C} _ _ hX hb hp => (af hX hb hp).part (Tm.number C 0)

/-- Compose an `AMap` with `Ramified.snd`. -/
theorem AMap.snd {X : Bits M} {f : Num M → Bits M → Bits M} (af : AMap X f) :
    AMap X (fun b p => Ramified.snd (f b p)) :=
  fun {C} _ _ hX hb hp => (af hX hb hp).part (Tm.number C 1)

/-- Combine two `AMap`s with `Ramified.mix`. -/
theorem AMap.mix {X : Bits M} {f g : Num M → Bits M → Bits M}
    (af : AMap X f) (ag : AMap X g) :
    AMap X (fun b p => Ramified.mix (f b p) (g b p)) :=
  fun hX hb hp => mixAr (af hX hb hp) (ag hX hb hp)

/-- Project a subcolumn of an `AMap` indexed by an `NMap`. -/
theorem AMap.part {X : Bits M} {f : Num M → Bits M → Bits M} {g : Num M → Bits M → Num M}
    (af : AMap X f) (ng : NMap X g) :
    AMap X (fun b p => ColumnDescent.part (f b p) (g b p)) := by
  intro C b p hX hb hp
  change C.more.Ar (fun w => f (b w.1) (p w.1) (DiagramColumns.pair (g (b w.1) (p w.1)) w.2))
  apply ng.bind hX.wk hb.wk hp.wk
    (P := fun (w : C.more.D) u => f (b w.1) (p w.1) (DiagramColumns.pair u w.2))
  exact (af hX hb hp).wk.wk.atTm ((Tm.last C.more).pair (Tm.last C).wk)

/-- The `AMap` returning its real argument. -/
theorem AMap.identity {X : Bits M} : AMap X (fun _ p => p) :=
  fun _ _ hp => hp

/-- The constant `AMap` returning the oracle `X`. -/
theorem AMap.seed {X : Bits M} : AMap X (fun _ _ => X) :=
  fun hX _ _ => hX

end TR0.Higher
