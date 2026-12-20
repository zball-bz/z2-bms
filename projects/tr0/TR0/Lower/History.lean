import TR0.Lower.AllTraces
import TR0.Lower.Access

/-!
# Rich predecessor slices and decoded history prefixes

Defines the predecessor slice `before D R i` and the `B`-indexed column prefix
`«prefix» B U`, and proves their closure inside any `Rich X A` domain together
with column projection `part_prefix`.

Main results:
- `before`, `«prefix»`: predecessor slice and `B`-masked column union.
- `rich_before`: any `Rich X A` domain contains `before D R i` for `D, R ∈ A`.
- `rich_prefix`: any `Rich X A` domain contains `«prefix» B U` whenever
  `P, B ∈ A`, every `j ∈ B` indexes a `Problem.Table` in `part P j`, and
  `part U j = recover (part P j)` on `B` (without requiring `Present U`).
- `part_prefix`: projecting `«prefix» B U` at any `j ∈ B` recovers `part U j`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part Present Context ArithmeticMatrix Matrix)
open BMSBounds.RelativeChains (graph graphAr Domain)
open BMSBounds.Ramified (Rich mix fst snd fst_mix snd_mix)
open BMSBounds.Ramified.First

variable {M : Structure.{0, 0, 0, 0} sig} {n : Nat}

/-- The subset of `D` strictly preceding `i` according to `graph R`. -/
def before (D R : Bits M) (i : Num M) : Bits M :=
  fun j => D j ∧ graph R j i

/-- The union of the columns `part U j` for indices `j` satisfying `B j`.
Named `«prefix»` because `prefix` is a reserved keyword in Lean 4. -/
def «prefix» (B U : Bits M) : Bits M :=
  fun z => ∃ j t, z = pair j t ∧ B j ∧ part U j t

/-- Any domain satisfying `Rich X A` contains the predecessor slice `before D R i`
for all `D, R ∈ A` and `i : Num M`. -/
theorem rich_before {X : Bits M} {A : Domain M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (r : Rich X A) {D R : Bits M} (d : A D) (e : A R) (i : Num M) :
    A (before D R i) := by
  let F : Matrix M := fun i p v => ∀ j, v j ↔ fst p j ∧ graph (snd p) j i
  have ar : ArithmeticMatrix X F := by
    intro C a p v _ _ ep ev
    unfold F fst snd
    repeat' with_reducible (first | apply graphAr | col_atom)
  have eqv : ∀ v, F i (mix D R) v ↔ ∀ j, v j ↔ before D R i j := fun v => by
    simp only [F, fst_mix hm, snd_mix hm, before]
  obtain ⟨D0, rfl⟩ := r.real d
  obtain ⟨R0, rfl⟩ := r.real e
  obtain ⟨C, ⟨x0⟩, hD, hR, hi, _, _, _⟩ := Context.parameters D0 R0 i i i i
  have hbef : C.V (fun _ j => before (bits D0) (bits R0) i j) := by
    change C.more.Ar (fun p => bits D0 p.2 ∧ graph (bits R0) p.2 i)
    repeat' with_reducible (first | apply graphAr | col_atom)
  obtain ⟨Q, hQ⟩ := hbef.realize hm x0
  have hfQ : F i (mix (bits D0) (bits R0)) (bits Q) :=
    (eqv (bits Q)).mpr fun j => Iff.of_eq (congrFun hQ j)
  obtain ⟨v, hv, hfv⟩ := r.choose (r.join d e) ar i ⟨bits Q, ⟨Q, rfl⟩, hfQ⟩
  exact (funext fun j => propext ((eqv v).mp hfv j) : v = before (bits D0) (bits R0) i) ▸ hv

/-- Any domain satisfying `Rich X A` contains `«prefix» B U` when `P, B ∈ A`,
every `j ∈ B` indexes a `Problem.Table` in `part P j`, and `part U j` agrees
with `recover (part P j)` on `B`. Does not require `Present U`. -/
theorem rich_prefix {X : Bits M} {A : Domain M}
    (hm : Theory.Models M (BMSBounds.theory n)) (hn : 1 ≤ n)
    (r : Rich X A) {P B U : Bits M} (hp : A P) (hb : A B)
    (tables : ∀ j, B j → ∃ L : Problem M, L.Table (part P j))
    (hu : ∀ j, B j → part U j = recover (part P j)) :
    A («prefix» B U) := by
  obtain ⟨W, hWA, hW⟩ := rich_traces hm hn r hp hb tables
  have pW : Present W := r.real hWA
  let out : Bits M := fun z => ∃ j t, z = pair j t ∧ B j ∧ output (part W j) t
  have hout : out = «prefix» B U := by
    funext z
    apply propext
    constructor
    · rintro ⟨j, t, rfl, hj, ht⟩
      refine ⟨j, t, rfl, hj, ?_⟩
      rw [hu j hj, ← output_eq_recover hm (pW.part hm j) (hW j hj)]
      exact ht
    · rintro ⟨j, t, rfl, hj, ht⟩
      refine ⟨j, t, rfl, hj, ?_⟩
      rw [output_eq_recover hm (pW.part hm j) (hW j hj), ← hu j hj]
      exact ht
  let F : Matrix M := fun _ p v =>
    ∀ z, v z ↔ ∃ j t, z = pair j t ∧ snd p j ∧ output (part (fst p) j) t
  have ar : ArithmeticMatrix X F := by
    intro C a p v _ _ ep ev
    unfold F fst snd
    repeat' with_reducible (first | apply output_ar | col_atom)
  have eqv : ∀ v, F (zero M) (mix W B) v ↔ ∀ z, v z ↔ out z := fun v => by
    simp only [F, fst_mix hm, snd_mix hm, out]
  obtain ⟨W0, rfl⟩ := pW
  obtain ⟨B0, rfl⟩ := r.real hb
  obtain ⟨C, ⟨x0⟩, hW0, hB0, _, _, _, _⟩ :=
    Context.parameters W0 B0 (zero M) (zero M) (zero M) (zero M)
  have houtV : C.V (fun _ z => out z) := by
    change C.more.Ar (fun p => ∃ j t, p.2 = pair j t ∧ bits B0 j ∧ output (part (bits W0) j) t)
    repeat' with_reducible (first | apply output_ar | col_atom)
  obtain ⟨Q, hQ⟩ := houtV.realize hm x0
  have hfQ : F (zero M) (mix (bits W0) (bits B0)) (bits Q) :=
    (eqv (bits Q)).mpr fun z => Iff.of_eq (congrFun hQ z)
  obtain ⟨v, hv, hfv⟩ := r.choose (r.join hWA hb) ar (zero M) ⟨bits Q, ⟨Q, rfl⟩, hfQ⟩
  exact hout ▸ (funext fun z => propext ((eqv v).mp hfv z) : v = out) ▸ hv

/-- Projecting `«prefix» B U` at any index `j` satisfying `B j` yields `part U j`. -/
theorem part_prefix (hm : Theory.Models M (BMSBounds.theory n))
    {B U : Bits M} {j : Num M} (h : B j) :
    part («prefix» B U) j = part U j := by
  funext t
  apply propext
  change (∃ j' t', pair j t = pair j' t' ∧ B j' ∧ part U j' t') ↔ part U j t
  constructor
  · rintro ⟨j', t', heq, _, ht⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq
    exact ht
  · intro ht
    exact ⟨j, t, rfl, h, ht⟩

end TR0.LowerBound
