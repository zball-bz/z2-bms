import TR0.Higher.Band
import TR0.Higher.Rebuild

/-!
# Choice predicate and band transfer

Defines the catalogue readability condition `CanRead` (instantiated for normal
chart catalogues by `canRead_chart`) and the selection predicate `Chooses`,
shows that any `Rich` domain closed under a readable catalogue contains
`K.val s` and `K.prior s i` whenever it contains `s`, characterizes `Chooses`
over `K.dom` as `K.First (K.qualifies X d x y b)`, and proves that `Chooses`
transfers unchanged between any `Band` domain and `K.dom`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num zero)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits Present Matrix ArithmeticMatrix)
open BMSBounds.ColumnDescent.Context (V)
open BMSBounds.RelativeChains (Domain Program)
open BMSBounds.Ramified.Chart (names)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {K : Catalogue M} {X : Bits M} {d : Nat}

/-- A catalogue is readable by every `Rich X A` domain when every present valid
name whose `K.span` lies inside `A` already belongs to `A`. -/
def CanRead (K : Catalogue M) (X : Bits M) : Prop :=
  ∀ {A : Domain M}, Rich X A → ∀ {s}, Present s → K.ok s →
    (∀ v, K.span s v → A v) → A s

/-- Normal chart catalogues satisfy `CanRead`. -/
theorem canRead_chart {X : Bits M} {h : Nat} {p : Program}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (cx : Present X) (mp : Master X p) : CanRead (names X h p) X :=
  fun rich _ ps os sub => name_in_span hm hn cx mp rich ps os sub

/-- `s` is a valid name in `A` whose value satisfies `Task X (d + 2) A x y b`
and none of whose earlier catalogue entries does. -/
def Chooses (K : Catalogue M) (X : Bits M) (d : Nat) (A : Domain M)
    (x y : Bits M) (b : Num M) (s : Bits M) : Prop :=
  A s ∧ K.ok s ∧ Task X (d + 2) A x y b (K.val s) ∧
    ∀ i, K.earlier s i → ¬Task X (d + 2) A x y b (K.prior s i)

/-- Any `Rich X A` domain containing a name `s` in a readable catalogue `K`
also contains `K.val s`. -/
theorem val_in_rich (hm : Theory.Models M (BMSBounds.theory n))
    (r : K.Readable X) {A : Domain M} (rich : Rich X A)
    {s : Bits M} (hs : A s) : A (K.val s) := by
  have ps : Present s := rich.real hs
  obtain ⟨C, ⟨z⟩, vs, _⟩ := room (zero M) (zero M) (zero M) ps ps ps ps
  have pval : Present (K.val s) := V.realize hm (r.value vs) z
  let F : Matrix M := fun _ p v => v = K.val p
  have ar : ArithmeticMatrix X F := fun _ _ hp hv => hv.eq (r.value hp)
  obtain ⟨v, hv, rfl⟩ := rich.choose hs ar (zero M) ⟨K.val s, pval, rfl⟩
  exact hv

/-- Any `Rich X A` domain containing a name `s` in a readable catalogue `K`
also contains `K.prior s i` for every index `i`. -/
theorem prior_in_rich (hm : Theory.Models M (BMSBounds.theory n))
    (r : K.Readable X) {A : Domain M} (rich : Rich X A)
    {s : Bits M} (hs : A s) (i : Num M) : A (K.prior s i) := by
  have ps : Present s := rich.real hs
  obtain ⟨C, ⟨z⟩, vs, _, _, _, hi, _⟩ := room i i i ps ps ps ps
  have ppri : Present (K.prior s i) := V.realize hm (r.project vs hi) z
  let F : Matrix M := fun j p v => v = K.prior p j
  have ar : ArithmeticMatrix X F := fun _ hj hp hv => hv.eq (r.project hp hj)
  obtain ⟨v, hv, rfl⟩ := rich.choose hs ar i ⟨K.prior s i, ppri, rfl⟩
  exact hv

/-- Over `K.dom`, `Chooses` coincides with being the earliest qualifying name. -/
theorem chooses_iff_first (hm : Theory.Models M (BMSBounds.theory n))
    (_r : K.Readable X) (o : K.Ordered) (q : K.Nested) (c : Rich X K.dom)
    (cr : CanRead K X) {x y : Bits M} {b : Num M} {s : Bits M} :
    Chooses K X d K.dom x y b s ↔ K.First (K.qualifies X d x y b) s := by
  constructor
  · rintro ⟨ds, os, task, min⟩
    have ps : Present s := c.real ds
    have dval : K.dom (K.val s) := ⟨s, ps, os, rfl⟩
    refine ⟨ps, os, (Catalogue.qualifies_iff hm c dval).mpr task, fun i hi => ?_⟩
    have dpri : K.dom (K.prior s i) := o.prev ps os i hi
    exact mt (Catalogue.qualifies_iff hm c dpri).mp (min i hi)
  · rintro ⟨ps, os, qual, min⟩
    have ds : K.dom s := cr c ps os fun v ⟨i, hi⟩ => hi ▸ q.sub ps os i
    have dval : K.dom (K.val s) := ⟨s, ps, os, rfl⟩
    refine ⟨ds, os, (Catalogue.qualifies_iff hm c dval).mp qual, fun i hi => ?_⟩
    have dpri : K.dom (K.prior s i) := o.prev ps os i hi
    exact mt (Catalogue.qualifies_iff hm c dpri).mpr (min i hi)

/-- Over any `Band` domain containing `X`, `x`, and `y`, `Chooses` agrees with
`Chooses` over the full catalogue domain `K.dom`. -/
theorem Band.chooses_iff (hm : Theory.Models M (BMSBounds.theory n))
    (r : K.Readable X) (o : K.Ordered) (q : K.Nested) (c : Rich X K.dom)
    (cr : CanRead K X) {f : K.Family} (p : Band K X d f) (fx : f.domain X)
    {x y : Bits M} (hx : f.domain x) (hy : f.domain y) {b : Num M} {s : Bits M} :
    Chooses K X d f.domain x y b s ↔ Chooses K X d K.dom x y b s := by
  have richF : Rich X f.domain := p.sat.rich hm c fx
  constructor
  · rintro ⟨fs, os, task, min⟩
    have fval : f.domain (K.val s) := val_in_rich hm r richF fs
    refine ⟨p.sat.1 fs, os, (p.sat.task_iff hm fval x y b).mp task, fun i hi => ?_⟩
    have fpri : f.domain (K.prior s i) := prior_in_rich hm r richF fs i
    exact mt (p.sat.task_iff hm fpri x y b).mpr (min i hi)
  · intro hs
    have firstS : K.First (K.qualifies X d x y b) s :=
      (chooses_iff_first hm r o q c cr).mp hs
    obtain ⟨ds, os, task, min⟩ := hs
    have yes : ∃ w, K.dom w ∧ Task X (d + 2) K.dom x y b w :=
      ⟨K.val s, ⟨s, c.real ds, os, rfl⟩, task⟩
    obtain ⟨t, firstT, hspan⟩ := p.first x hx y hy b yes
    have eq : t = s := o.unique firstT firstS
    have fs : f.domain s := cr richF (c.real ds) os (eq ▸ hspan)
    have fval : f.domain (K.val s) := val_in_rich hm r richF fs
    refine ⟨fs, os, (p.sat.task_iff hm fval x y b).mpr task, fun i hi => ?_⟩
    have fpri : f.domain (K.prior s i) := prior_in_rich hm r richF fs i
    exact mt (p.sat.task_iff hm fpri x y b).mp (min i hi)

end TR0.Higher
