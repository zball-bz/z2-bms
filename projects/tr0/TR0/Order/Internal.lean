import TR0.Theory.Scheme
import Ramified.First

/-!
# Internal linear orders and well-orders

Internal order predicates on `Bits M` and `Graph M` bridging upstream
`BMSBounds.ColumnDescent` / `RelativeChains` interfaces with native
`TR0.InternalWO`.
-/

namespace TR0.Order

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column below zero)
open BMSBounds.ColumnDescent (Bits bits Present Context)
open BMSBounds.RelativeChains (Graph graph)

variable {M : Structure.{0, 0, 0, 0} sig}

/-- `R` is coded by some set present in `M` via `RelativeChains.graph`. -/
def Coded (R : Graph M) : Prop :=
  ∃ U : Bits M, Present U ∧ ∀ x y, graph U x y ↔ R x y

/-- Strict linear order on domain `D` inside `M`. -/
structure Linear (D : Bits M) (R : Graph M) : Prop where
  irr : ∀ {x}, D x → ¬ R x x
  trans : ∀ {x y z}, D x → D y → D z → R x y → R y z → R x z
  cmp : ∀ {x y}, D x → D y → R x y ∨ x = y ∨ R y x

/-- Internal strict well-order on coded domain `D` and coded relation `R`:
every nonempty intersection with a present predicate has an `R`-least element. -/
structure WO (D : Bits M) (R : Graph M) : Prop extends Linear D R where
  dom : Present D
  rel : Coded R
  least : ∀ {P : Bits M}, Present P → (∃ x, D x ∧ P x) →
    ∃ x, D x ∧ P x ∧ ∀ y, D y → R y x → ¬ P y

/-- Asymmetry of a strict linear order on its domain. -/
theorem Linear.asymm {D : Bits M} {R : Graph M} (lin : Linear D R)
    {x y : Num M} (hx : D x) (hy : D y) (hxy : R x y) : ¬ R y x :=
  fun hyx => lin.irr hx (lin.trans hx hy hx hxy hyx)

/-- Any arithmetic binary relation in a fixed context is coded in `M`. -/
theorem coded_of_ar {n : Nat} {C : Context M}
    (hm : Theory.Models M (BMSBounds.theory n)) (w : C.D) (R : Graph M)
    (ar : C.more.more.more.Ar (fun v => R v.1.2 v.2)) : Coded R := by
  obtain ⟨U, hU⟩ := Context.tab₂ hm w R ar
  exact ⟨bits U, ⟨U, rfl⟩, hU⟩

/-- Convert an internal `WO` into native `Real M` witnesses satisfying `TR0.InternalWO`. -/
theorem WO.toInternal {D : Bits M} {R : Graph M} (wo : WO D R) :
    ∃ d r : Real M, bits d = D ∧ (∀ x y, column r x y ↔ R x y) ∧ TR0.InternalWO d r := by
  obtain ⟨d, rfl⟩ := wo.dom
  obtain ⟨U, ⟨r, rfl⟩, hU⟩ := wo.rel
  refine ⟨d, r, rfl, hU, ?_, ?_, ?_, ?_⟩
  · intro i hi hii
    exact wo.irr hi ((hU i i).mp hii)
  · intro i j k hi hj hk hij hjk
    exact (hU i k).mpr (wo.trans hi hj hk ((hU i j).mp hij) ((hU j k).mp hjk))
  · intro i j hi hj
    rcases wo.cmp hi hj with hij | rfl | hji
    · exact .inr (.inl ((hU i j).mpr hij))
    · exact .inl rfl
    · exact .inr (.inr ((hU j i).mpr hji))
  · intro X ⟨x, hxX, hxD⟩
    obtain ⟨i, hiD, hiX, hmin⟩ := wo.least ⟨X, rfl⟩ ⟨x, hxD, hxX⟩
    exact ⟨i, hiX, hiD, fun j hjX hjD hji => hmin j hjD ((hU j i).mp hji) hjX⟩

/-- Convert a native `TR0.InternalWO` pair into `TR0.Order.WO`. -/
theorem ofInternal {d r : Real M} (hwo : TR0.InternalWO d r) : WO (bits d) (column r) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨d, rfl⟩, ⟨bits r, ⟨r, rfl⟩, fun _ _ => Iff.rfl⟩, ?_⟩
  · intro x hx
    exact hwo.1 x hx
  · intro x y z hx hy hz hxy hyz
    exact hwo.2.1 x y z hx hy hz hxy hyz
  · intro x y hx hy
    rcases hwo.2.2.1 x y hx hy with rfl | hxy | hyx
    · exact .inr (.inl rfl)
    · exact .inl hxy
    · exact .inr (.inr hyx)
  · intro P ⟨X, hX⟩ ⟨x, hxD, hxP⟩
    have hxX : member x X := by
      change bits X x
      rw [hX]
      exact hxP
    obtain ⟨i, hiX, hiD, hmin⟩ := hwo.2.2.2 X ⟨x, hxX, hxD⟩
    refine ⟨i, hiD, ?_, fun y hyD hyi hyP => ?_⟩
    · rw [← hX]
      exact hiX
    · rw [← hX] at hyP
      exact hmin y hyP hyD hyi

/-- Transfinite induction along an internal `WO` for any present predicate,
formed via its complement and least failure. -/
theorem WO.induct {n : Nat} {D : Bits M} {R : Graph M} (wo : WO D R)
    (hm : Theory.Models M (BMSBounds.theory n)) {P : Bits M} (hP : Present P)
    (step : ∀ x, D x → (∀ y, D y → R y x → P y) → P x) :
    ∀ x, D x → P x := by
  obtain ⟨Q, hQ⟩ := hP
  obtain ⟨C, ⟨w⟩, hQV, _⟩ := Context.parameters Q Q (zero M) (zero M) (zero M) (zero M)
  have hneg : C.more.Ar (fun v => ¬ P v.2) := by
    rw [← hQ]
    exact hQV.neg
  obtain ⟨K, hK⟩ := Context.line hm w (fun i => ¬ P i) hneg
  have hKbits : bits K = fun i => ¬ P i := funext fun i => propext (hK i)
  intro x hxD
  by_contra hxnp
  obtain ⟨m, hmD, hmnp, hmin⟩ := wo.least ⟨K, hKbits⟩ ⟨x, hxD, hxnp⟩
  exact hmnp (step m hmD fun y hyD hym => by_contra fun hynp => hmin y hyD hym hynp)

/-- The model's internal number order `DiagramColumns.below` is an internal `WO`
on all numbers. -/
theorem natWO {n : Nat} (hm : Theory.Models M (BMSBounds.theory n)) :
    WO (fun _ : Num M => True) DiagramColumns.below := by
  let C : Context M := ⟨Unit, [], [], fun _ => Env.empty⟩
  have hdom : Present (fun _ : Num M => True) := by
    have har : C.more.Ar (fun _ => True) :=
      (Context.Ar.false C.more).neg.congr fun _ => ⟨fun _ => trivial, fun _ h => h⟩
    obtain ⟨D, hD⟩ := Context.line hm () (fun _ => True) har
    exact ⟨D, funext fun i => propext (hD i)⟩
  have hrel : Coded (M := M) below :=
    coded_of_ar hm () below
      (Context.Ar.below (Context.Tm.last C.more).wk (Context.Tm.last C.more.more))
  refine ⟨⟨?_, ?_, ?_⟩, hdom, hrel, ?_⟩
  · intro x _
    exact BMSBounds.FragmentPairing.below_irrefl hm x
  · intro x y z _ _ _ hxy hyz
    exact BMSBounds.FragmentPairing.below_trans hm hxy hyz
  · intro x y _ _
    exact BMSBounds.FragmentPairing.below_trichotomy hm x y
  · intro P hP ⟨x, _, hx⟩
    obtain ⟨R, rfl⟩ := hP
    obtain ⟨C', ⟨w⟩, hR, _⟩ := Context.parameters R R (zero M) (zero M) (zero M) (zero M)
    obtain ⟨i, hi, hmin⟩ := Context.least hm w (bits R) hR ⟨x, hx⟩
    exact ⟨i, trivial, hi, fun y _ hy => hmin y hy⟩

end TR0.Order
