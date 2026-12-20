import TR0.Lower.Sequence
import Ramified.Witnesses

/-!
# Complement, history access, and richness along the first-level sequence

Using `Rich.choose` and `Saturates.rich`, derives closure of any rich domain
under complements and previous-history column access, establishes richness of
every stage model in `exists_first_sequence_with_table`, and packages the
combined stagewise access theorem `first_access` for test parameter
`X : Real M` and independent constant parameter `P : Real M`.

Main results:
- `rich_compl`: any `Rich X A` domain is closed under pointwise complementation.
- `rich_history`: if `K` is the columnwise complement of `H`, `prev : Previous D R H i Y`,
  and `A (bits Y)`, then `A` contains a real `Q` whose column `j` agrees with
  `part (bits K) j` for every `R`-predecessor `j ∈ D` of `i`.
- `rich_of_stage`: derives `Rich X (owns U)` from `Present X`, `eligible X U`,
  and `Saturates X h (owns U) Present` via `Saturates.rich`.
- `first_access`: strengthens `exists_first_sequence_with_table` with stagewise
  `Rich`, ownership of `bits P`, an agenda lookup table witness for
  `agenda (bits X) (mix (bits P) (bits Y)) a`, and an owned history-complement
  set matching `part (bits K) j` on all predecessors `j` of `i`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real member column pair zero)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present Context ArithmeticMatrix Matrix)
open BMSBounds.RelativeChains (Domain Program eligible)
open BMSBounds.Ramified (Correct Saturates Rich mix present_rich)
open BMSBounds.Ramified.First (agenda)

variable {M : Structure.{0, 0, 0, 0} sig}

/-- Any domain satisfying `Rich X A` is closed under pointwise complementation. -/
theorem rich_compl {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M}
    (r : Rich X A) {p : Bits M} (hp : A p) :
    A (fun z => ¬p z) := by
  let F : Matrix M := fun _ q v => ∀ z, v z ↔ ¬q z
  have ar : ArithmeticMatrix X F := fun _ _ hq hv =>
    Context.Ar.all (hv.iff hq.neg)
  obtain ⟨R, rfl⟩ := r.real hp
  let z0 := zero M
  obtain ⟨C, ⟨x0⟩, hR, _, _, _, _, _⟩ := Context.parameters R R z0 z0 z0 z0
  have hneg : C.V (fun _ z => ¬bits R z) := Context.Ar.neg hR
  obtain ⟨Q, hQ⟩ := hneg.realize hm x0
  have hfQ : F z0 (bits R) (bits Q) := fun z => by
    rw [hQ]
  obtain ⟨v, hv, hfv⟩ := r.choose hp ar z0 ⟨bits Q, ⟨Q, rfl⟩, hfQ⟩
  exact (funext fun z => propext (hfv z) : v = fun z => ¬bits R z) ▸ hv

/-- Complementing an owned `Previous` history real `Y` inside a rich domain
yields an owned real `Q` whose `j`-th column matches the complement table `K`
for every `R`-predecessor `j ∈ D` of `i`. -/
theorem rich_history {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M}
    (r : Rich X A) {D R H K Y : Real M} {i : Num M}
    (hc : ∀ j bit, column K j bit ↔ ¬column H j bit)
    (prev : Previous D R H i Y) (hy : A (bits Y)) :
    ∃ Q : Bits M, A Q ∧ ∀ j, member j D → column R j i → part Q j = part (bits K) j := by
  refine ⟨fun z => ¬bits Y z, rich_compl hm r hy, fun j hj hR => ?_⟩
  funext bit
  apply propext
  change ¬member (pair j bit) Y ↔ column K j bit
  rw [prev (pair j bit), hc j bit]
  apply not_congr
  constructor
  · rintro ⟨j', t', _, _, heq, hH⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm heq
    exact hH
  · intro hH
    exact ⟨j, bit, hj, hR, rfl, hH⟩

/-- Every eligible, `Present`-saturated stage model over a `Present` oracle
owns a `Rich` domain. -/
theorem rich_of_stage {n : Nat} (hm : Theory.Models M (BMSBounds.theory n))
    {X U : Bits M} {h : Nat}
    (hx : Present X) (helig : eligible X U)
    (hsat : Saturates X h (owns U) Present) :
    Rich X (owns U) :=
  hsat.rich hm (present_rich hm hx) helig.2

/-- First-level uniform sequence access theorem strengthening
`exists_first_sequence_with_table` with stagewise `Rich`, ownership of
`bits P`, an agenda lookup table witness for
`agenda (bits X) (mix (bits P) (bits Y)) a`, and an owned real agreeing with
`part (bits K) j` on every `R`-predecessor `j ∈ D` of `i`. -/
theorem first_access {n : Nat}
    (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (D R X P : Real M) (hwo : InternalWO D R) :
    ∃ (a : Program) (K U : Real M),
      (∀ i, part (bits U) i = recover (part (bits K) i)) ∧
      ∀ i, member i D →
        Present (part (bits U) i) ∧
        eligible (bits X) (part (bits U) i) ∧
        Correct (bits X) 1 Present (part (bits U) i) ∧
        Saturates (bits X) 1 (owns (part (bits U) i)) Present ∧
        Rich (bits X) (owns (part (bits U) i)) ∧
        owns (part (bits U) i) (bits P) ∧
        (∃ Y : Real M, (agenda (bits X) (mix (bits P) (bits Y)) a).Table (part (bits K) i)) ∧
        (∃ Q : Bits M, owns (part (bits U) i) Q ∧
          ∀ j, member j D → column R j i → part Q j = part (bits K) j) := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  have hX : Present (bits X) := ⟨X, rfl⟩
  obtain ⟨a, H, K, U, _, _, hcomp, hU, hstage⟩ :=
    exists_first_sequence_with_table hm hn D R X P hwo
  refine ⟨a, K, U, hU, fun i hi => ?_⟩
  obtain ⟨hpr, helig, hcorr, hsat, hownP, htab, Y, hprev, howns⟩ := hstage i hi
  have hrich : Rich (bits X) (owns (part (bits U) i)) :=
    rich_of_stage hm' hX helig hsat
  obtain ⟨ht, _, _⟩ := htab Y hprev
  have hQ := rich_history hm' hrich hcomp hprev howns
  exact ⟨hpr, helig, hcorr, hsat, hrich, hownP, ⟨Y, ht⟩, hQ⟩

end TR0.LowerBound
