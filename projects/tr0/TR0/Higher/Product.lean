import TR0.Higher.History

/-!
# Product domain and lexicographic block order

Defines the product domain `blocks D` of pairs `(i, m)` with `D i` and the
lexicographic order `blockOrder R` ordering `(i, m)` before `(j, l)` when
`graph R i j` or `i = j ∧ below m l`. Proves pair-membership characterizations,
uniform arithmeticity and presence, predecessor characterizations at block
starts and within a block, and reading predecessor slices across earlier blocks.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num pair zero below)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits part Present Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (graph graphAr)
open TR0.LowerBound (before «prefix» part_prefix)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- The product domain of coded pairs `(i, m)` with `i` in `D`. -/
def blocks (D : Bits M) : Bits M :=
  fun z => ∃ i m, z = pair i m ∧ D i

/-- The lexicographic product order on coded pairs induced by `graph R` and `below`. -/
def blockOrder (R : Bits M) : Bits M :=
  fun z => ∃ i m j l, z = pair (pair i m) (pair j l) ∧ (graph R i j ∨ (i = j ∧ below m l))

/-- Membership of a coded pair in `blocks D`. -/
theorem blocks_pair (hm : Theory.Models M (BMSBounds.theory n))
    {D : Bits M} {i m : Num M} :
    blocks D (pair i m) ↔ D i := by
  constructor
  · rintro ⟨i', m', heq, hi'⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq
    exact hi'
  · intro hi
    exact ⟨i, m, rfl, hi⟩

/-- Membership of a pair of coded pairs in `graph (blockOrder R)`. -/
theorem blockOrder_pair (hm : Theory.Models M (BMSBounds.theory n))
    {R : Bits M} {i m j l : Num M} :
    graph (blockOrder R) (pair i m) (pair j l) ↔ graph R i j ∨ (i = j ∧ below m l) := by
  constructor
  · rintro ⟨i', m', j', l', heq, h⟩
    obtain ⟨h1, h2⟩ := FragmentPairing.injective hm heq
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm h1
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm h2
    exact h
  · intro h
    exact ⟨i, m, j, l, rfl, h⟩

/-- `blocks` is uniformly arithmetic in a varying set parameter `D`. -/
theorem blocksV {C : Context M} {D : C.D → Bits M} (hD : C.V D) :
    C.V (fun p => blocks (D p)) := by
  unfold Context.V blocks
  repeat' with_reducible col_atom

/-- `blockOrder` is uniformly arithmetic in a varying set parameter `R`. -/
theorem blockOrderV {C : Context M} {R : C.D → Bits M} (hR : C.V R) :
    C.V (fun p => blockOrder (R p)) := by
  unfold Context.V blockOrder
  repeat' with_reducible (first | apply graphAr | col_atom)

/-- Comprehension gives presence of `blocks D` for present `D`. -/
theorem blocks_present (hm : Theory.Models M (BMSBounds.theory n))
    {D : Bits M} (pd : Present D) :
    Present (blocks D) := by
  obtain ⟨C, ⟨w⟩, vD, _⟩ := room (zero M) (zero M) (zero M) pd pd pd pd
  exact V.realize hm (blocksV vD) w

/-- Comprehension gives presence of `blockOrder R` for present `R`. -/
theorem blockOrder_present (hm : Theory.Models M (BMSBounds.theory n))
    {R : Bits M} (pr : Present R) :
    Present (blockOrder R) := by
  obtain ⟨C, ⟨w⟩, vR, _⟩ := room (zero M) (zero M) (zero M) pr pr pr pr
  exact V.realize hm (blockOrderV vR) w

/-- Predecessors of `(i, 0)` in `(blocks D, blockOrder R)` are precisely the
elements `(j, l)` with `j` preceding `i` in `(D, R)`. -/
theorem before_block_zero (hm : Theory.Models M (BMSBounds.theory n))
    {D R : Bits M} {i j l : Num M} :
    before (blocks D) (blockOrder R) (pair i (zero M)) (pair j l) ↔ before D R i j := by
  unfold before
  rw [blocks_pair hm, blockOrder_pair hm]
  constructor
  · rintro ⟨hj, hR | ⟨_, h0⟩⟩
    · exact ⟨hj, hR⟩
    · exact (FiniteLabels.below_zero hm l h0).elim
  · rintro ⟨hj, hR⟩
    exact ⟨hj, Or.inl hR⟩

/-- Within any block `i ∈ D`, `(i, k)` precedes `(i, l)` whenever `below k l`. -/
theorem before_block_same (hm : Theory.Models M (BMSBounds.theory n))
    {D R : Bits M} {i k l : Num M} (hi : D i) (hkl : below k l) :
    before (blocks D) (blockOrder R) (pair i l) (pair i k) := by
  unfold before
  rw [blocks_pair hm, blockOrder_pair hm]
  exact ⟨hi, Or.inr ⟨rfl, hkl⟩⟩

/-- Slicing `F` at `(i, 0)` along `(blocks D, blockOrder R)` preserves every
entry in any column `(j, l)` from a strictly earlier block `j`. -/
theorem block_slice_read (hm : Theory.Models M (BMSBounds.theory n))
    {D R F : Bits M} {i j l c : Num M} (hj : before D R i j) :
    slice (blocks D) (blockOrder R) F (pair i (zero M)) (pair (pair j l) c) ↔
      F (pair (pair j l) c) := by
  have hj' : before (blocks D) (blockOrder R) (pair i (zero M)) (pair j l) :=
    (before_block_zero hm).mpr hj
  exact Iff.of_eq (congrFun (part_prefix hm (U := F) hj') c)

end TR0.Higher
