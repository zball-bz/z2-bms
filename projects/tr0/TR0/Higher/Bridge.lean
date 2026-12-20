import TR0.Higher.OrderCodes
import TR0.Lower.Supply

/-!
# Bridge from `Chains` to `TR0.LowerBound.Supply`

Packages the relative-chain existence hypothesis `Chains X h A` inside a
`Rich (bits X) A` domain over a model of `BMSBounds.theory h`, and builds
`TR0.LowerBound.Supply` by applying `Chains` to `natWO` (for `dummy`) and to
the Kleene-Brouwer history well-order over `TR0.LowerBound.jobs` (for `provide`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero succ below)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part Present)
open BMSBounds.Forest (Calls Ops System)
open BMSBounds.Ramified (Rich)
open BMSBounds.RelativeChains (Domain graph)

variable {M : Structure.{0,0,0,0} sig}

/-- Existence of coded reflection chains inside `A` along every internal
well-order `(D, graph R)` and parameter `a` belonging to `A`. -/
def Chains (X : Real M) (h : Nat) (A : RelativeChains.Domain M) : Prop :=
  ∀ D R a : Bits M, A D → A R → A a → TR0.Order.WO D (graph R) →
    ∃ U : Bits M, TR0.LowerBound.Chain (bits X) h A D R a U

/-- Any `Rich (bits X) A` domain satisfying `Chains X h A` in a model of
`BMSBounds.theory h` supplies world towers over `TR0.LowerBound.jobs`. -/
theorem supply_of_chains {h : Nat} (hm : Theory.Models M (BMSBounds.theory h))
    (X : Real M) {A : Domain M} (ra : Rich (bits X) A) (cs : Chains X h A)
    {D : Ops M} {P : Calls M} {t : TR0.Order.Tape M}
    [Forest.Readable D] [TR0.Order.Readable t]
    (tr : TR0.Order.Tree t)
    (E : System D (RelativeChains.language hm X h) P) :
    TR0.LowerBound.Supply D (RelativeChains.language hm X h) P t A := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hnat, R, aR, hR⟩ := nat_in hm ra
    have hReq : graph R = below := funext fun i => funext fun j => propext (hR i j)
    have hwo : TR0.Order.WO (fun _ : Num M => True) (graph R) :=
      hReq ▸ TR0.Order.natWO hm
    obtain ⟨U, c⟩ := cs (fun _ => True) R (bits X) hnat aR ra.seed hwo
    have h01 : graph R (zero M) (succ (zero M)) :=
      (hR (zero M) (succ (zero M))).mpr ((FiniteLabels.below_succ hm _ _).mpr (.inr rfl))
    exact ⟨part U (succ (zero M)), part U (zero M),
      TR0.LowerBound.world_of_saturates hm (c.stage (succ (zero M)) trivial) ra
        (c.seed (succ (zero M)) trivial) (c.sat (succ (zero M)) trivial),
      c.eligible hm ra trivial,
      c.owns_earlier hm ra trivial trivial h01⟩
  · intro a aa pa d p G sa _ abs
    let s := TR0.LowerBound.startAt t d p G
    have ce_route : CodeIn A (TR0.LowerBound.route D (RelativeChains.language hm X h) P a) :=
      route_in hm ra aa E.ar
    have ce_jobs : CodeIn A (TR0.LowerBound.jobs D (RelativeChains.language hm X h) P t a) :=
      cascade_in hm ra ce_route
    have aDom : A (TR0.Order.Run t (TR0.LowerBound.jobs D (RelativeChains.language hm X h) P t a) s) :=
      run_in hm ra t ce_jobs s
    obtain ⟨R, aR, hR⟩ := kb_in hm ra t
    obtain ⟨hc, hreach⟩ :=
      TR0.LowerBound.route_cascade hm E.ar pa tr E.laws.maps sa abs
    have hReq : graph R = TR0.Order.KB t :=
      funext fun i => funext fun j => propext (hR i j)
    have hwo : TR0.Order.WO
        (TR0.Order.Run t (TR0.LowerBound.jobs D (RelativeChains.language hm X h) P t a) s)
        (graph R) :=
      hReq ▸ TR0.Order.history_wo hm tr hc hreach
    obtain ⟨U, c⟩ := cs _ R a aDom aR aa hwo
    exact TR0.LowerBound.tower_of_chain hm ra tr _ R U rfl hR c

end TR0.Higher
