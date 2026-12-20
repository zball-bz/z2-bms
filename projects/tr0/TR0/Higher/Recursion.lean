import TR0.Higher.Closure
import TR0.Higher.ProductOrder

/-!
# Captured jump recursion solutions

Combines transfinite jump recursion (`Jump.jump_solution`) with capture closure
of history slices (`Closure.slices_captured`) to obtain a present solution `F`
whose predecessor slices are all `Captured`, without assuming `F ∈ K.dom`
(`captured_solution`). Lifting along the lexicographic product order from
`ProductOrder` yields the corresponding block-indexed solution
(`block_solution`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits Present)
open BMSBounds.RelativeChains (graph)

variable {M : Structure.{0,0,0,0} sig}

/-- Over any model of `TR0.theory (d + 2)` with a library of height at least
`d + 32`, captured parameters `D, R, P` where `graph R` well-orders `D` admit a
present solution `F` to `Solves K (bits X) d D R P F` whose every predecessor
slice `slice D R F i` (`D i`) is `Captured`. Does not assume `K.dom F`. -/
theorem captured_solution {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (TR0.theory (d + 2)))
    (lib : Library X K H) (high : d + 32 ≤ H)
    {D R P : Bits M}
    (wo : TR0.Order.WO D (graph R))
    (hD : Captured X K d H D)
    (hR : Captured X K d H R)
    (hP : Captured X K d H P) :
    ∃ F : Bits M, Present F ∧ Solves K (bits X) d D R P F ∧
      ∀ i, D i → Captured X K d H (slice D R F i) := by
  have hm' : Theory.Models M (BMSBounds.theory (d + 2)) := TR0.models_ca hm
  obtain ⟨d₀, rfl⟩ := hD.real lib
  obtain ⟨r₀, rfl⟩ := hR.real lib
  obtain ⟨p₀, rfl⟩ := hP.real lib
  have iwo : TR0.InternalWO d₀ r₀ := by
    refine ⟨fun _ hi => wo.irr hi, fun _ _ _ hi hj hk => wo.trans hi hj hk, ?_, ?_⟩
    · intro i j hi hj
      rcases wo.cmp hi hj with hij | rfl | hji
      · exact .inr (.inl hij)
      · exact .inl rfl
      · exact .inr (.inr hji)
    · intro S ⟨x, hxS, hxD⟩
      obtain ⟨i, hiD, hiS, hmin⟩ := wo.least ⟨S, rfl⟩ ⟨x, hxD, hxS⟩
      exact ⟨i, hiS, hiD, fun j hjS hjD hji => hmin j hjD hji hjS⟩
  obtain ⟨F, sol⟩ := jump_solution hm X lib d₀ r₀ p₀ iwo
  have hsol : Solves K (bits X) d (bits d₀) (bits r₀) (bits p₀) (bits F) :=
    solves_of_solution sol
  have hp : Captured X K d H (mix (bits d₀) (mix (bits r₀) (bits p₀))) :=
    Captured.join hm' lib hD (Captured.join hm' lib hR hP)
  exact ⟨bits F, ⟨F, rfl⟩, hsol, slices_captured hm' le_rfl lib high wo ⟨F, rfl⟩ hp hsol⟩

/-- Product-order analogue of `captured_solution`: yields a present solution `F`
along `(blocks D, blockOrder R)` with parameter `mix D (mix R P)` whose every
slice at `pair i m` (`D i`) is `Captured`. Does not assume `K.dom F`. -/
theorem block_solution {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (TR0.theory (d + 2)))
    (lib : Library X K H) (high : d + 32 ≤ H)
    {D R P : Bits M}
    (wo : TR0.Order.WO D (graph R))
    (hD : Captured X K d H D)
    (hR : Captured X K d H R)
    (hP : Captured X K d H P) :
    ∃ F : Bits M, Present F ∧
      Solves K (bits X) d (blocks D) (blockOrder R) (mix D (mix R P)) F ∧
      ∀ i, D i → ∀ m, Captured X K d H (slice (blocks D) (blockOrder R) F (pair i m)) := by
  have hm' : Theory.Models M (BMSBounds.theory (d + 2)) := TR0.models_ca hm
  have hB : Captured X K d H (blocks D) := blocks_captured hm' lib hD
  have hBO : Captured X K d H (blockOrder R) := blockOrder_captured hm' lib hR
  have hDRP : Captured X K d H (mix D (mix R P)) :=
    Captured.join hm' lib hD (Captured.join hm' lib hR hP)
  have bwo : TR0.Order.WO (blocks D) (graph (blockOrder R)) :=
    block_wo hm' wo (hR.real lib)
  obtain ⟨F, pF, sol, hcap⟩ := captured_solution hm lib high bwo hB hBO hDRP
  exact ⟨F, pF, sol, fun i hi m => hcap (pair i m) ((blocks_pair hm').mpr hi)⟩

end TR0.Higher
