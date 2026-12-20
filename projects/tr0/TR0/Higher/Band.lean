import TR0.Higher.Many

/-!
Extends `BMSBounds.Ramified.Catalogue.saturated_family` from
`.lake/packages/bms_row_bounds/bms-bounds/Ramified/Subdomain.lean`
from a single seed to an arbitrary internal root set `B` indexed by a table `U`
(without assuming `U` itself belongs to `K`), and additionally records the
earliest qualifying catalogue name together with its full `K.span`.
-/

namespace TR0.Higher
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num pair)
open ColumnDescent (Bits part Present)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {K : Catalogue M} {X : Bits M} {d : Nat}

/-- A coded catalogue family whose domain is `(d + 2)`-saturated inside `K.dom`
and contains the entire `K.span` of the earliest qualifying name for every
satisfiable query over parameters in `f.domain`. -/
structure Band (K : Catalogue M) (X : Bits M) (d : Nat) (f : K.Family) : Prop where
  sat : Saturates X (d + 2) f.domain K.dom
  first : ∀ x, f.domain x → ∀ y, f.domain y → ∀ b,
    (∃ w, K.dom w ∧ Task X (d + 2) K.dom x y b w) →
    ∃ s, K.First (K.qualifies X d x y b) s ∧ ∀ v, K.span s v → f.domain v

/-- Generalizes `Catalogue.saturated_family` to an internal root set `B`
indexed by a present table `U` (without assuming `U` itself belongs to `K`).
Collects `K.step X d` histories from `named_roots` via `collect_many`. -/
theorem band (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (r : K.Readable X) (o : K.Ordered) (q : K.Nested) (c : Rich X K.dom)
    {U B : Bits M} (pu : Present U) (pb : Present B)
    (dom : ∀ i, B i → K.dom (part U i)) :
    ∃ f : K.Family, (∀ i, B i → f.domain (part U i)) ∧ Band K X d f := by
  have hn : 2 ≤ n := by omega
  have cx : Present X := c.real c.seed
  obtain ⟨S, pS, hS⟩ := named_roots hm hn cx r o pu dom
  have det : Path.Deterministic (K.step X d) := Catalogue.deterministic hm o X d
  obtain ⟨F, G, many⟩ := collect_many (R := K.step X d) hm le
    (Catalogue.step_level hm r d) det cx pS pb
  let f : K.Family := ⟨F, G, many.live, many.table, fun l hl => by
    obtain ⟨j, _, _, bj, reach⟩ := many.read l hl
    exact Catalogue.reaches_ok (hS j bj).1 reach⟩
  have hfirst : ∀ x, f.domain x → ∀ y, f.domain y → ∀ b,
      (∃ w, K.dom w ∧ Task X (d + 2) K.dom x y b w) →
      ∃ s, K.First (K.qualifies X d x y b) s ∧ ∀ v, K.span s v → f.domain v := by
    intro x ax y ay b yes
    obtain ⟨l, fl, ⟨a₁, rfl⟩, ⟨a₂, rfl⟩⟩ := f.two hm q ax ay
    obtain ⟨j, i, rfl, bj, reach⟩ := many.read l fl
    obtain ⟨p, pp, step, _⟩ := Catalogue.realizes hm le r o c a₁ a₂ b
      (f.subset hm q ax) (f.subset hm q ay) yes
    have hs : K.First (K.qualifies X d (K.prior (part G (pair j i)) a₁)
        (K.prior (part G (pair j i)) a₂) b) (fst p) :=
      Catalogue.selected_first hm (pp.part hm _) (Catalogue.viewStep hm pp step rfl)
    obtain ⟨fl', eq⟩ := many.covers bj (reach.more hm pp step)
    exact ⟨fst p, hs, fun v hv =>
      ⟨pair j (Path.code i (Catalogue.command a₁ a₂ b)), fl', eq.symm ▸ hv⟩⟩
  refine ⟨f, ?_, ⟨fun t => f.subset hm q t, ?_⟩, hfirst⟩
  · intro j bj
    obtain ⟨fl, eq⟩ := many.covers bj (Path.Reaches.base hm (K.step X d) (pS.part hm j))
    rw [← (hS j bj).2.1, ← eq]
    exact f.member hm q fl
  · intro x ax y ay b yes
    obtain ⟨s, hs, hspan⟩ := hfirst x ax y ay b yes
    exact ⟨K.val s, hspan _ (q.self hs.1 hs.2.1),
      (Catalogue.qualifies_iff hm c ⟨s, hs.1, hs.2.1, rfl⟩).mp hs.2.2.1⟩

end TR0.Higher
