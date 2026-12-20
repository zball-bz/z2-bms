import Ramified.Subdomain

/-! First catalogue names for elements of a readable ordered catalogue, and
tabled naming over an arbitrary subdomain of indices. -/

namespace TR0.Higher
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num zero)
open ColumnDescent (Bits bits part Present Context)
open ColumnDescent.Context (Ar Tm V)
open RelativeChains (graph extend newest termExt valueExt)
open ColumnDescent.Context.Tm (last)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- `s` is the earliest valid catalogue name with value `y`. -/
def FirstName (K : Catalogue M) (y s : Bits M) : Prop :=
  K.ok s ∧ K.val s = y ∧ ∀ i, K.earlier s i → K.prior s i ≠ y

/-- Every element in the domain of a readable ordered catalogue has a present
first name. -/
theorem firstName_exists (hm : Theory.Models M (BMSBounds.theory n))
    {K : Catalogue M} {X y : Bits M} (r : K.Readable X) (c : K.Ordered) (m : K.dom y) :
    ∃ s, Present s ∧ FirstName K y s := by
  have py : Present y := by
    obtain ⟨s₀, ps₀, _, rfl⟩ := m
    obtain ⟨D, ⟨d⟩, vs₀, _⟩ := room (zero M) (zero M) (zero M) ps₀ ps₀ ps₀ ps₀
    exact V.realize hm (r.value vs₀) d
  have int : K.Internal (fun z => z = y) := by
    intro s ps _
    obtain ⟨C, ⟨z⟩, vs, vy, _⟩ := room (zero M) (zero M) (zero M) ps py ps ps
    have ar : C.more.Ar (fun v => K.earlier s v.2 ∧ K.prior s v.2 = y) :=
      (r.before vs.wk (last C)).and ((r.project vs.wk (last C)).eq vy.wk)
    obtain ⟨T, hT⟩ := Context.line hm z (fun i => K.earlier s i ∧ K.prior s i = y) ar
    exact ⟨bits T, ⟨T, rfl⟩, fun i hi => (hT i).trans ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩⟩
  obtain ⟨s, ps, ok, eq, min⟩ := c.first int ⟨y, m, rfl⟩
  exact ⟨s, ps, ok, eq, min⟩

/-- Present first names for a given value are unique. -/
theorem firstName_unique {K : Catalogue M} (c : K.Ordered) {y s t : Bits M}
    (ps : Present s) (pt : Present t) (hs : FirstName K y s) (ht : FirstName K y t) :
    s = t :=
  c.unique (P := fun z => z = y) ⟨ps, hs.1, hs.2.1, hs.2.2⟩ ⟨pt, ht.1, ht.2.1, ht.2.2⟩

/-- `FirstName` is uniformly `Π₁` (i.e. `Univ C 1`) for readable `K`. -/
theorem firstName_univ (hm : Theory.Models M (BMSBounds.theory n))
    {C : Context M} {K : Catalogue M} {X : Bits M} {f s : C.D → Bits M}
    (r : K.Readable X) (cx : C.V (fun _ => X)) (vf : C.V f) (vs : C.V s) :
    Univ C 1 (fun z => FirstName K (f z) (s z)) := by
  unfold FirstName
  apply Proj.both (r.check cx vs)
  apply Proj.both (Proj.ar ((r.value vs).eq vf))
  apply Proj.all hm
  apply Proj.imp (Proj.ar (r.before vs.wk (last C)))
  exact Proj.ar (((r.project vs.wk (last C)).eq vf.wk).neg)

/-- Given a present table `U` whose parts over `B` lie in `K.dom`, there is a
present table `S` mapping each `i ∈ B` to the first catalogue name of `part U i`. -/
theorem named_roots (hm : Theory.Models M (BMSBounds.theory n)) (hn : 2 ≤ n)
    {K : Catalogue M} {X : Bits M} (cx : Present X) (r : K.Readable X) (o : K.Ordered)
    {U B : Bits M} (pu : Present U) (dom : ∀ i, B i → K.dom (part U i)) :
    ∃ S, Present S ∧ ∀ i, B i → FirstName K (part U i) (part S i) := by
  obtain ⟨C, ⟨z⟩, vx, vu, _⟩ := room (zero M) (zero M) (zero M) cx pu pu pu
  let P (i j : Num M) : Prop := ∃ s, Present s ∧ FirstName K (part U i) s ∧ s j
  have hP : Exist C.more.more.more 2 (fun v => P v.1.2 v.2) := by
    unfold P
    apply Proj.set
    have fn : Univ (extend C.more.more.more) 1
        (fun w => FirstName K (part U w.1.1.2) (bits w.2)) :=
      firstName_univ hm r (valueExt vx.wk.wk.wk)
        ((valueExt vu.wk.wk.wk).part (termExt (last C.more).wk))
        (newest C.more.more.more)
    exact Proj.both fn.turn (Proj.ar ((newest C.more.more.more).atTm (termExt (last C.more.more))))
  obtain ⟨S, pS, hS⟩ := Proj.tab (C := C) hm z P hP hn
  refine ⟨S, pS, fun i hi => ?_⟩
  obtain ⟨s, ps, hs⟩ := firstName_exists hm r o (dom i hi)
  have e : part S i = s := by
    funext j
    exact propext ((hS i j).trans
      ⟨fun ⟨s', ps', hs', hj⟩ => (firstName_unique o ps' ps hs' hs) ▸ hj,
       fun hj => ⟨s, ps, hs, hj⟩⟩)
  rw [e]
  exact hs

end TR0.Higher
