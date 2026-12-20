import TR0.Higher.Band
import Ramified.Criterion

/-!
Simultaneous cover of `X`, an extra catalogue member `Z`, and an arbitrary
internal subfamily `part U i` (`i ∈ B`, without assuming `U ∈ K`) by a
`Band K X d f` family and an extending catalogue member `V ∈ K.dom` satisfying
`Saturates X H (owns V) f.domain` (without assuming `H ≤ n`).
-/

namespace TR0.Higher
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num zero)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns Present Context)
open ColumnDescent.Context (Ar Tm)
open ColumnDescent.Context.Tm (last)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {K : Catalogue M} {X : Bits M} {d H : Nat}

/-- Cover `X`, `Z`, and every `part U i` with `B i` by a single `Band K X d f`
and a catalogue member `V` owning `X` whose columns `H`-saturate `f.domain`.
Does not assume `U ∈ K` or `H ≤ n`. -/
theorem cover (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : K.Adequate X H) {Z B U : Bits M} (z : K.dom Z)
    (pb : Present B) (pu : Present U)
    (dom : ∀ i, B i → K.dom (part U i)) :
    ∃ (f : K.Family) (V : Bits M),
      Band K X d f ∧ f.domain X ∧ f.domain Z ∧
      (∀ i, B i → f.domain (part U i)) ∧
      K.dom V ∧ owns V X ∧ Saturates X H (owns V) f.domain := by
  have cx : Present X := lib.rich.real lib.rich.seed
  have cz : Present Z := lib.rich.real z
  obtain ⟨C, ⟨c⟩, vx, vz, vb, vu, _⟩ := room (zero M) (zero M) (zero M) cx cz pb pu
  let col (i : Num M) : Bits M := fun k => (B i ∧ part U i k) ∨ (¬B i ∧ X k)
  let P (i j : Num M) : Prop := mix (mix X Z) (col i) j
  have hP : C.more.more.more.Ar (fun v => P v.1.2 v.2) := by
    let D := C.more.more.more
    have ti : D.Tm (fun v => v.1.2) := (last C.more).wk
    have tj : D.Tm (fun v => v.2) := last C.more.more
    have wi : D.more.Tm (fun w => w.1.1.2) := ti.wk
    have wk : D.more.Tm (fun w => w.2) := last D
    have hbi : D.more.Ar (fun w => B w.1.1.2) := vb.wk.wk.wk.wk.atTm wi
    have hcol : D.V (fun v => col v.1.2) :=
      (hbi.and ((vu.wk.wk.wk.wk.part wi).atTm wk)).or
        (hbi.neg.and (vx.wk.wk.wk.wk.atTm wk))
    have hS : D.V (fun v => mix (mix X Z) (col v.1.2)) :=
      mixAr (mixAr vx.wk.wk.wk vz.wk.wk.wk) hcol
    exact hS.atTm tj
  obtain ⟨S, hS⟩ := Context.tab₂ (C := C) hm c P hP
  have hpart (i : Num M) : part (bits S) i = mix (mix X Z) (col i) :=
    funext fun j => propext (hS i j)
  have hcol_true {i : Num M} (hi : B i) : col i = part U i :=
    funext fun k => propext
      ⟨fun h => h.elim And.right (fun hn => (hn.1 hi).elim), fun h => .inl ⟨hi, h⟩⟩
  have hcol_false {i : Num M} (hi : ¬B i) : col i = X :=
    funext fun k => propext
      ⟨fun h => h.elim (fun hy => (hi hy.1).elim) And.right, fun h => .inr ⟨hi, h⟩⟩
  obtain ⟨T, hT⟩ := Context.line (C := C) hm c (fun _ => True)
    ((Ar.false C.more).neg.congr fun _ => ⟨fun _ => trivial, fun _ h => h⟩)
  have hdom : ∀ i, bits T i → K.dom (part (bits S) i) := by
    intro i _
    rw [hpart i]
    apply lib.rich.join (lib.rich.join lib.rich.seed z)
    by_cases hi : B i
    · exact hcol_true hi ▸ dom i hi
    · exact hcol_false hi ▸ lib.rich.seed
  obtain ⟨f, hf, hband⟩ := band hm le lib.readable lib.order lib.nested lib.rich
    ⟨S, rfl⟩ ⟨T, rfl⟩ hdom
  have proj {x : Bits M} (hx : f.domain x) (i : Num M) : f.domain (part x i) :=
    hband.sat.project hm lib.rich hx i
  have hS0 : f.domain (mix (mix X Z) (col (zero M))) :=
    hpart (zero M) ▸ hf (zero M) ((hT (zero M)).mpr trivial)
  have hXZ : f.domain (mix X Z) :=
    fst_mix hm (mix X Z) (col (zero M)) ▸ proj hS0 (number M 0)
  have fx : f.domain X :=
    fst_mix hm X Z ▸ proj hXZ (number M 0)
  have fz : f.domain Z :=
    snd_mix hm X Z ▸ proj hXZ (number M 1)
  have hU : ∀ i, B i → f.domain (part U i) := by
    intro i hi
    have hSi : f.domain (mix (mix X Z) (col i)) :=
      hpart i ▸ hf i ((hT i).mpr trivial)
    exact hcol_true hi ▸ snd_mix hm (mix X Z) (col i) ▸ proj hSi (number M 1)
  obtain ⟨V, hVdom, hVown, hVsat, _⟩ := lib.extension f fx
  exact ⟨f, V, hband, fx, fz, hU, hVdom, hVown, hVsat⟩

/-- Specializes `cover` to a single extra member `Z` using an empty selector
and `U := X`. -/
theorem single_cover (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : K.Adequate X H) {Z : Bits M} (z : K.dom Z) :
    ∃ (f : K.Family) (V : Bits M),
      Band K X d f ∧ f.domain X ∧ f.domain Z ∧
      K.dom V ∧ owns V X ∧ Saturates X H (owns V) f.domain := by
  have cx : Present X := lib.rich.real lib.rich.seed
  obtain ⟨C, ⟨c⟩, _⟩ := room (zero M) (zero M) (zero M) cx cx cx cx
  obtain ⟨E, hE⟩ := Context.line (C := C) hm c (fun _ => False) (Ar.false C.more)
  obtain ⟨f, V, hband, fx, fz, _, hVdom, hVown, hVsat⟩ :=
    cover hm le lib z ⟨E, rfl⟩ cx (fun i hi => ((hE i).mp hi).elim)
  exact ⟨f, V, hband, fx, fz, hVdom, hVown, hVsat⟩

end TR0.Higher
