import TR0.Higher.Stage
import TR0.Higher.Recursion
import TR0.Higher.Bridge
import TR0.Lower.Endpoint

/-!
# Higher-level reflection chains and uniform tower supply

Assembles product-order jump recursion solutions (`block_solution`), decoded
stage models (`stage_data`), and decoded history closure
(`owns_decoded_history`) into coded reflection chains inside
`Captured X K d H` (`higher_chains`). Instantiating `library` at height
`d + 32` and applying `supply_of_chains` yields `higher_supplied (d + 2)`,
and combining with `TR0.LowerBound.first_supplied` yields `supplied (k + 1)`
for all `k`.
-/

set_option autoImplicit false

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair zero)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present)
open BMSBounds.Forest (Calls Ops System)
open BMSBounds.Ramified (Catalogue Rich Saturates mix present_rich)
open TR0.LowerBound (rich_before)

variable {M : Structure.{0,0,0,0} sig}

/-- Existence of coded reflection chains at height `d + 2` inside
`Captured X K d H` for any library of height `H ≥ d + 32`. -/
theorem higher_chains {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (TR0.theory (d + 2)))
    (lib : Library X K H) (high : d + 32 ≤ H) :
    Chains X (d + 2) (Captured X K d H) := by
  intro D R a hD hR ha wo
  have hm' : Theory.Models M (BMSBounds.theory (d + 2)) := TR0.models_ca hm
  have rC : Rich (bits X) (Captured X K d H) :=
    captured_rich hm' le_rfl lib (by omega)
  obtain ⟨F, pF, sol, cuts⟩ := block_solution hm lib high wo hD hR ha
  have pU : Present (decode F) := decode_present hm' pF
  have pp : K.dom (mix D (mix R a)) :=
    lib.ok.rich.join hD.1 (lib.ok.rich.join hR.1 ha.1)
  have rP : Rich (bits X) Present := present_rich hm' ⟨X, rfl⟩
  have hstage : ∀ i, D i →
      owns (stage F i) (bits X) ∧
      owns (stage F i) (mix D (mix R a)) ∧
      owns (stage F i) (slice (blocks D) (blockOrder R) F (pair i (zero M))) ∧
      Saturates (bits X) (d + 2) (owns (stage F i)) (Captured X K d H) :=
    fun i hi => stage_data hm' le_rfl lib high pp sol hi (cuts i hi)
  have hrich : ∀ i, D i → Rich (bits X) (owns (stage F i)) :=
    fun i hi => (hstage i hi).2.2.2.rich hm' rC (hstage i hi).1
  refine ⟨decode F, pU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    exact rP.project hm' pU i
  · intro i hi
    rw [part_decode hm']
    exact (hstage i hi).1
  · intro i hi
    rw [part_decode hm']
    exact (unpack_params hm' (hrich i hi) (hstage i hi).2.1).2.2
  · intro i hi
    rw [part_decode hm']
    obtain ⟨ownD, ownR, _⟩ := unpack_params hm' (hrich i hi) (hstage i hi).2.1
    exact rich_before hm' (hrich i hi) ownD ownR i
  · intro i hi
    rw [part_decode hm']
    obtain ⟨ownD, ownR, _⟩ := unpack_params hm' (hrich i hi) (hstage i hi).2.1
    exact owns_decoded_history hm' (hrich i hi) ownD ownR (hstage i hi).2.2.1
  · intro i hi
    rw [part_decode hm']
    exact (hstage i hi).2.2.2

/-- Uniform tower supply at every higher height `d + 2`. -/
theorem higher_supplied (d : Nat) : TR0.LowerBound.Supplied (d + 2) := by
  intro M hm X D t P hD ht tr E
  letI : Forest.Readable D := hD
  letI : TR0.Order.Readable t := ht
  have hm' : Theory.Models M (BMSBounds.theory (d + 2)) := TR0.models_ca hm
  obtain ⟨K, lib⟩ := library hm' (by omega) X (d + 32)
  have ra : Rich (bits X) (Captured X K d (d + 32)) :=
    captured_rich hm' le_rfl lib (by omega)
  exact ⟨Captured X K d (d + 32),
    supply_of_chains hm' X ra (higher_chains hm lib le_rfl) tr E⟩

/-- Uniform tower supply at every positive height `k + 1`. -/
theorem supplied (k : Nat) : TR0.LowerBound.Supplied (k + 1) := by
  cases k with
  | zero => exact TR0.LowerBound.first_supplied
  | succ d => exact higher_supplied d

end TR0.Higher
