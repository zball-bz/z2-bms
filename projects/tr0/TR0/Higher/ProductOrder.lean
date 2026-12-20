import TR0.Higher.Product
import TR0.Higher.Saturation

/-!
# Well-ordering and capture of the lexicographic product order

Proves that `blockOrder R` well-orders `blocks D` whenever `graph R` well-orders
`D` with `Present R`, and that `blocks` and `blockOrder` preserve `Captured`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair zero below)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits Present Context)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains (graph)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {X : Real M} {K : Catalogue M} {d H : Nat}

/-- If `graph R` well-orders `D` and `R` is present, then `graph (blockOrder R)`
well-orders `blocks D`. -/
theorem block_wo (hm : Theory.Models M (BMSBounds.theory n))
    {D R : Bits M} (wo : TR0.Order.WO D (graph R)) (pr : Present R) :
    TR0.Order.WO (blocks D) (graph (blockOrder R)) := by
  have nwo := TR0.Order.natWO hm
  refine ⟨⟨?_, ?_, ?_⟩, blocks_present hm wo.dom,
    ⟨blockOrder R, blockOrder_present hm pr, fun _ _ => Iff.rfl⟩, ?_⟩
  · rintro z ⟨i, m, rfl, hi⟩ h
    rcases (blockOrder_pair hm).mp h with hR | ⟨_, hm'⟩
    · exact wo.irr hi hR
    · exact nwo.irr trivial hm'
  · rintro x y z ⟨i, m, rfl, hi⟩ ⟨j, l, rfl, hj⟩ ⟨k, q, rfl, hk⟩ hxy hyz
    rw [blockOrder_pair hm] at hxy hyz ⊢
    rcases hxy with hij | ⟨rfl, hml⟩
    · rcases hyz with hjk | ⟨rfl, _⟩
      · exact Or.inl (wo.trans hi hj hk hij hjk)
      · exact Or.inl hij
    · rcases hyz with hjk | ⟨rfl, hlq⟩
      · exact Or.inl hjk
      · exact Or.inr ⟨rfl, nwo.trans trivial trivial trivial hml hlq⟩
  · rintro x y ⟨i, m, rfl, hi⟩ ⟨j, l, rfl, hj⟩
    rcases wo.cmp hi hj with hij | rfl | hji
    · exact Or.inl ((blockOrder_pair hm).mpr (Or.inl hij))
    · rcases nwo.cmp (x := m) (y := l) trivial trivial with hml | rfl | hlm
      · exact Or.inl ((blockOrder_pair hm).mpr (Or.inr ⟨rfl, hml⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((blockOrder_pair hm).mpr (Or.inr ⟨rfl, hlm⟩)))
    · exact Or.inr (Or.inr ((blockOrder_pair hm).mpr (Or.inl hji)))
  · rintro S pS ⟨z, ⟨i₀, m₀, rfl, hi₀⟩, hzS⟩
    have pProj : Present (fun i => ∃ m, S (pair i m)) := by
      obtain ⟨C, ⟨w⟩, vS, _⟩ := room (zero M) (zero M) (zero M) pS pS pS pS
      have ar : C.more.Ar (fun p => ∃ m, S (pair p.2 m)) :=
        Ar.ex (vS.wk.wk.atTm ((Tm.last C).wk.pair (Tm.last C.more)))
      obtain ⟨Q, hQ⟩ := Context.line hm w (fun i => ∃ m, S (pair i m)) ar
      exact ⟨Q, funext fun i => propext (hQ i)⟩
    obtain ⟨i, hiD, ⟨m₁, him₁⟩, hminI⟩ := wo.least pProj ⟨i₀, hi₀, m₀, hzS⟩
    have pFib : Present (fun m => S (pair i m)) := by
      obtain ⟨C, ⟨w⟩, vS, _, _, _, vi, _⟩ := room i i i pS pS pS pS
      have ar : C.more.Ar (fun p => S (pair i p.2)) :=
        vS.wk.atTm (vi.wk.pair (Tm.last C))
      obtain ⟨Q, hQ⟩ := Context.line hm w (fun m => S (pair i m)) ar
      exact ⟨Q, funext fun m => propext (hQ m)⟩
    obtain ⟨m, _, himS, hminM⟩ := nwo.least pFib ⟨m₁, trivial, him₁⟩
    refine ⟨pair i m, (blocks_pair hm).mpr hiD, himS, ?_⟩
    rintro y ⟨j, l, rfl, hjD⟩ hlt hjlS
    rcases (blockOrder_pair hm).mp hlt with hji | ⟨rfl, hlm⟩
    · exact hminI j hjD hji ⟨l, hjlS⟩
    · exact hminM l trivial hlm hjlS

/-- `blocks` preserves `Captured`. -/
theorem blocks_captured (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) {D : Bits M} (hD : Captured X K d H D) :
    Captured X K d H (blocks D) :=
  AMap.captured hm lib (f := fun _ p => blocks p) (fun _ _ hp => blocksV hp) hD (zero M)

/-- `blockOrder` preserves `Captured`. -/
theorem blockOrder_captured (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) {R : Bits M} (hR : Captured X K d H R) :
    Captured X K d H (blockOrder R) :=
  AMap.captured hm lib (f := fun _ p => blockOrder p) (fun _ _ hp => blockOrderV hp) hR (zero M)

end TR0.Higher
