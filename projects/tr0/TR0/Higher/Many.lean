import TR0.Higher.Roots

/-!
Generalizes `BMSBounds.Ramified.Path.collect` from
`.lake/packages/bms_row_bounds/bms-bounds/Ramified/PathTable.lean`
from a single root to an arbitrary internal root set `B` indexed by a table `S`.
-/

namespace TR0.Higher
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num pair zero)
open ColumnDescent (Bits bits part Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (extend newest termExt valueExt)
open ColumnDescent.Context.Tm (last)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- A pair-indexed table collecting all defined `Path.Reaches` values for roots
`part S j` with `j ∈ B`. -/
structure Many (R : Path.Rule M) (S B F G : Bits M) : Prop where
  live : Present F
  table : Present G
  read : ∀ l, F l → ∃ j i, l = pair j i ∧ B j ∧ Path.Reaches R (part S j) i (part G l)
  covers : ∀ {j i v}, B j → Path.Reaches R (part S j) i v →
    F (pair j i) ∧ part G (pair j i) = v

/-- Collect every defined value of a deterministic `Path.Rule` across all roots
in an internal set `B` selected from table `S`. -/
theorem collect_many {R : Path.Rule M} {X S B : Bits M} {d : Nat}
    (hm : Theory.Models M (BMSBounds.theory n)) (le : d+2 ≤ n)
    (r : Path.Level X d R) (det : Path.Deterministic R)
    (cx : Present X) (ps : Present S) (pb : Present B) :
    ∃ F G, Many R S B F G := by
  obtain ⟨C, ⟨z⟩, vx, vs, vb, _⟩ := room (zero M) (zero M) (zero M) cx ps pb pb
  let A (l : Num M) : Prop :=
    ∃ j i, l = pair j i ∧ B j ∧ ∃ v, Present v ∧ Path.Reaches R (part S j) i v
  have ar : Exist C.more (d+2) (fun v => A v.2) := by
    unfold A
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.both
    · apply Proj.ar; col_arith
    apply Proj.both
    · apply Proj.ar; exact vb.wk.wk.wk.atTm (last C.more).wk
    apply Proj.set
    exact Path.reachLevel hm r
      (valueExt vx.wk.wk.wk)
      ((valueExt vs.wk.wk.wk).part (termExt (last C.more).wk))
      (termExt (last C.more.more))
      (newest C.more.more.more)
  obtain ⟨F, hF⟩ := Proj.collect hm le ar z
  let K (l k : Num M) : Prop :=
    ∃ j i, l = pair j i ∧ B j ∧ ∃ v, Present v ∧ Path.Reaches R (part S j) i v ∧ v k
  have kr : Exist C.more.more.more (d+2) (fun v => K v.1.2 v.2) := by
    unfold K
    apply Proj.num hm
    apply Proj.num hm
    apply Proj.both
    · apply Proj.ar; col_arith
    apply Proj.both
    · apply Proj.ar; exact vb.wk.wk.wk.wk.wk.atTm (last C.more.more.more).wk
    apply Proj.set
    apply Proj.both
    · exact Path.reachLevel hm r
        (valueExt vx.wk.wk.wk.wk.wk)
        ((valueExt vs.wk.wk.wk.wk.wk).part (termExt (last C.more.more.more).wk))
        (termExt (last C.more.more.more.more))
        (newest C.more.more.more.more.more)
    · exact Proj.ar ((newest C.more.more.more.more.more).atTm
        (termExt (last C.more.more).wk.wk))
  obtain ⟨G, pG, hG⟩ := Proj.tab (C := C) hm z K kr le
  have hpart : ∀ {j i v}, B j → Path.Reaches R (part S j) i v →
      part G (pair j i) = v := by
    intro j i v bj rv
    funext k
    refine propext ((hG (pair j i) k).trans ⟨?_,
      fun hk => ⟨j, i, rfl, bj, v, rv.present hm, rv, hk⟩⟩)
    rintro ⟨j', i', eq, _, v', _, rv', hk'⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm eq
    exact (rv'.unique (R := R) hm det rv) ▸ hk'
  refine ⟨bits F, G, ⟨F, rfl⟩, pG, ?_, ?_⟩
  · intro l hl
    obtain ⟨j, i, rfl, bj, v, _, rv⟩ := (hF l).mp hl
    exact ⟨j, i, rfl, bj, (hpart bj rv).symm ▸ rv⟩
  · intro j i v bj rv
    exact ⟨(hF (pair j i)).mpr ⟨j, i, rfl, bj, v, rv.present hm, rv⟩, hpart bj rv⟩

end TR0.Higher
