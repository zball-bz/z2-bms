import TR0.Higher.ChoiceIndex
import TR0.Higher.JumpRead

/-!
# Saturation of `Captured`

Proves that `Captured X K d H` is closed under arithmetic maps (`AMap.captured`)
and under catalogue choice (`captured_choice`) whenever `d + 13 ≤ H`, deduces
that `Captured X K d H` is `(d + 2)`-saturated inside `K.dom`
(`captured_saturates`) and hence `Rich (bits X)` (`captured_rich`), and records
saturation restriction (`saturates_restrict`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits Present)
open BMSBounds.RelativeChains (Domain)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {X : Real M} {K : Catalogue M} {d H : Nat}

/-- `Captured` is closed under any arithmetic map `AMap (bits X)`. -/
theorem AMap.captured (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) {f : Num M → Bits M → Bits M}
    (af : AMap (bits X) f) {p : Bits M} (hp : Captured X K d H p) (b : Num M) :
    Captured X K d H (f b p) :=
  hp.unique hm lib (af.present hm ⟨X, rfl⟩ (hp.real lib) b)
    (F := fun b' p' v => v = f b' p')
    (fun hX hb hp' hv => hv.eq (af hX hb hp')) rfl (fun _ _ h => h)

/-- If `x` and `y` are captured and `s` is chosen by `K` for `(x, y, b)` over
`K.dom`, then `s` is captured (provided `d + 13 ≤ H`). -/
theorem captured_choice (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) (high : d + 13 ≤ H)
    {x y s : Bits M} {b : Num M}
    (hx : Captured X K d H x) (hy : Captured X K d H y)
    (ch : Chooses K (bits X) d K.dom x y b s) :
    Captured X K d H s := by
  obtain ⟨_, z, hz, rxy⟩ := hx.join hm lib hy
  refine ⟨ch.1, z, hz, ?_⟩
  intro f pf fx fz B bx sat
  have fxy : f.domain (mix x y) := retains_here rxy pf fx fz
  have bxy : B (mix x y) := rxy f pf fx fz B bx sat
  have richF : Rich (bits X) f.domain := pf.rich hm lib fx
  have richB : Rich (bits X) B := sat.rich hm richF bx
  have fx' : f.domain x := fst_mix hm x y ▸ richF.project hm fxy (FormalEndpoint.number M 0)
  have fy' : f.domain y := snd_mix hm x y ▸ richF.project hm fxy (FormalEndpoint.number M 1)
  have chF : Chooses K (bits X) d f.domain x y b s :=
    (Band.chooses_iff hm lib.ok.readable lib.ok.order lib.ok.nested lib.ok.rich
      lib.can pf fx fx' fy').mpr ch
  have aFst : AMap (bits X) (fun _ p => Ramified.fst p) :=
    fun hX ht hp => AMap.identity.fst hX ht hp
  have aSnd : AMap (bits X) (fun _ p => Ramified.snd p) :=
    fun hX ht hp => AMap.identity.snd hX ht hp
  have nId : NMap (bits X) (fun t _ => t) :=
    fun hX ht hp hv => NMap.identity hX ht hp hv
  have hEx := (indexed_hasChoice hm lib d
    (x := fun _ p => Ramified.fst p) (y := fun _ p => Ramified.snd p) (b := fun t _ => t)
    aFst aSnd nId).agree hm (b := b) sat richF bx bxy (by omega)
  simp only [fst_mix hm, snd_mix hm] at hEx
  obtain ⟨s', chB⟩ := hEx.mpr ⟨s, chF⟩
  have bs' : B s' := chB.1
  have bxyS' : B (mix (mix x y) s') := richB.join bxy bs'
  have hCh := (indexed_chooses hm lib d
    (x := fun _ p => Ramified.fst (Ramified.fst p))
    (y := fun _ p => Ramified.snd (Ramified.fst p))
    (b := fun t _ => t) (s := fun _ p => Ramified.snd p)
    (fun hX ht hp => aFst.fst hX ht hp)
    (fun hX ht hp => aFst.snd hX ht hp)
    nId aSnd).agree hm (b := b) sat richF bx bxyS' (by omega)
  simp only [fst_mix hm, snd_mix hm] at hCh
  have chF' : Chooses K (bits X) d f.domain x y b s' := hCh.mp chB
  have ch' : Chooses K (bits X) d K.dom x y b s' :=
    (Band.chooses_iff hm lib.ok.readable lib.ok.order lib.ok.nested lib.ok.rich
      lib.can pf fx fx' fy').mp chF'
  have eq : s' = s :=
    lib.ok.order.unique
      ((chooses_iff_first hm lib.ok.readable lib.ok.order lib.ok.nested lib.ok.rich lib.can).mp ch')
      ((chooses_iff_first hm lib.ok.readable lib.ok.order lib.ok.nested lib.ok.rich lib.can).mp ch)
  exact eq ▸ bs'

/-- `Captured X K d H` is `(d + 2)`-saturated inside `K.dom` when `d + 13 ≤ H`. -/
theorem captured_saturates (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) (high : d + 13 ≤ H) :
    Saturates (bits X) (d + 2) (Captured X K d H) K.dom := by
  refine ⟨fun hw => hw.1, fun x hx y hy b yes => ?_⟩
  have wins : K.wins (bits X) (d + 1) x y b :=
    (Catalogue.wins_iff hm lib.ok.rich (d + 1) hx.1 hy.1 b).mpr yes
  obtain ⟨s, ps, sel⟩ :=
    (Catalogue.selection hm le lib.ok.readable lib.ok.order lib.ok.rich).exists_of hx.1 hy.1 wins
  have ch : Chooses K (bits X) d K.dom x y b s :=
    (select_iff_chooses hm le lib hx.1 hy.1).mp ⟨ps, sel⟩
  have hs : Captured X K d H s := captured_choice hm lib high hx hy ch
  have hval : Captured X K d H (K.val s) :=
    AMap.captured hm lib (f := fun _ p => K.val p) (AMap.identity.val lib.ok.readable) hs (zero M)
  exact ⟨K.val s, hval, ch.2.2.1⟩

/-- `Captured X K d H` is `Rich (bits X)` when `d + 13 ≤ H`. -/
theorem captured_rich (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) (high : d + 13 ≤ H) :
    Rich (bits X) (Captured X K d H) :=
  (captured_saturates hm le lib high).rich hm lib.ok.rich (captured_seed lib)

/-- If both `C` and `B` are `h`-saturated inside `A` and `C ⊆ B`, then `C` is
`h`-saturated inside `B` with no loss in height. -/
theorem saturates_restrict (hm : Theory.Models M (BMSBounds.theory n))
    {Y : Bits M} {h : Nat} {C B A : Domain M}
    (hCA : Saturates Y h C A) (hBA : Saturates Y h B A)
    (sub : ∀ x, C x → B x) :
    Saturates Y h C B := by
  refine ⟨fun cw => sub _ cw, fun x cx y cy b ⟨w, bw, tB⟩ => ?_⟩
  have tA : Task Y h A x y b w := (hBA.task_iff hm bw x y b).mp tB
  obtain ⟨v, cv, tA'⟩ := hCA.2 x cx y cy b ⟨w, hBA.1 bw, tA⟩
  exact ⟨v, cv, (hBA.task_iff hm (sub v cv) x y b).mpr tA'⟩

end TR0.Higher
