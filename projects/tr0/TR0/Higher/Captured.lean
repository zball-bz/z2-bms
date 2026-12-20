import TR0.Higher.Choice
import TR0.Higher.Validation

/-!
# Libraries and captured reals

Packages an adequate readable catalogue whose validity predicate is the
complement of an arithmetic bad-code relation (`Library`, constructed for normal
chart catalogues by `library`), and defines the reals `Captured` uniformly
across every `Band` domain and saturated subdomain inside it. Proves the
elementary closure properties of `Captured`: seed membership, presence, pairing,
projection, and closure under uniquely witnessed arithmetic definitions.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real zero)
open FormalEndpoint (number)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits part Present Matrix ArithmeticMatrix)
open BMSBounds.RelativeChains (Domain)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {X : Real M} {K : Catalogue M} {d H : Nat}

/-- An adequate, readable catalogue over `bits X` whose validity predicate is
presented as the complement of an arithmetic bad-code matrix. -/
structure Library (X : Real M) (K : Catalogue M) (H : Nat) : Prop where
  ok : K.Adequate (bits X) H
  can : CanRead K (bits X)
  bad : ∃ F : Matrix M, ArithmeticMatrix (bits X) F ∧
    ∀ s, K.ok s ↔ ¬∃ v, Present v ∧ F (zero M) s v

/-- Every model of `BMSBounds.theory n` (`2 ≤ n`) admits a `Library` over any
parameter `X` and saturation height `H`. -/
theorem library (hm : Theory.Models M (BMSBounds.theory n)) (hn : 2 ≤ n)
    (X : Real M) (H : Nat) : ∃ K, Library X K H := by
  have cx : Present (bits X) := ⟨X, rfl⟩
  obtain ⟨p, mp⟩ := master hm cx
  exact ⟨Chart.names (bits X) H p,
    Chart.adequate hm hn cx H mp,
    canRead_chart hm (by omega) cx mp,
    name_bad_code hm (bits X) H p⟩

/-- `y` is retained from support `z` when every `Band` containing `bits X` and
`z` forces every `H`-saturated subdomain containing `bits X` to contain `y`. -/
def Retains (X : Real M) (K : Catalogue M) (d H : Nat) (z y : Bits M) : Prop :=
  ∀ f : K.Family, Band K (bits X) d f → f.domain (bits X) → f.domain z →
    ∀ B : Domain M, B (bits X) → Saturates (bits X) H B f.domain → B y

/-- Reals in `K.dom` that are retained from some support in `K.dom`. -/
def Captured (X : Real M) (K : Catalogue M) (d H : Nat) : Domain M :=
  fun y => K.dom y ∧ ∃ z, K.dom z ∧ Retains X K d H z y

/-- Any `Band` domain containing `bits X` is `Rich (bits X)`. -/
theorem Band.rich (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) {f : K.Family} (pf : Band K (bits X) d f)
    (fx : f.domain (bits X)) : Rich (bits X) f.domain :=
  pf.sat.rich hm lib.ok.rich fx

/-- Taking `B = f.domain` via reflexive saturation yields `f.domain y`. -/
theorem retains_here {z y : Bits M} (h : Retains X K d H z y)
    {f : K.Family} (pf : Band K (bits X) d f)
    (fx : f.domain (bits X)) (fz : f.domain z) : f.domain y :=
  h f pf fx fz f.domain fx ⟨fun hw => hw, fun _ _ _ _ _ hw => hw⟩

/-- The seed `bits X` is captured. -/
theorem captured_seed (lib : Library X K H) : Captured X K d H (bits X) :=
  ⟨lib.ok.rich.seed, bits X, lib.ok.rich.seed, fun _ _ _ _ _ bx _ => bx⟩

/-- Every captured real is present in `M`. -/
theorem Captured.real (lib : Library X K H) {y : Bits M}
    (hy : Captured X K d H y) : Present y :=
  lib.ok.rich.real hy.1

/-- `Captured` is closed under `mix`. -/
theorem Captured.join (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) {u v : Bits M}
    (hu : Captured X K d H u) (hv : Captured X K d H v) :
    Captured X K d H (mix u v) := by
  obtain ⟨du, z1, dz1, r1⟩ := hu
  obtain ⟨dv, z2, dz2, r2⟩ := hv
  refine ⟨lib.ok.rich.join du dv, mix z1 z2, lib.ok.rich.join dz1 dz2, ?_⟩
  intro f pf fx fz B bx sat
  have richF := pf.rich hm lib fx
  have richB := sat.rich hm richF bx
  have fz1 : f.domain z1 := fst_mix hm z1 z2 ▸ richF.project hm fz (number M 0)
  have fz2 : f.domain z2 := snd_mix hm z1 z2 ▸ richF.project hm fz (number M 1)
  exact richB.join (r1 f pf fx fz1 B bx sat) (r2 f pf fx fz2 B bx sat)

/-- `Captured` is closed under column projection `part`. -/
theorem Captured.project (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) {u : Bits M}
    (hu : Captured X K d H u) (i : Num M) :
    Captured X K d H (part u i) := by
  obtain ⟨du, z, dz, r⟩ := hu
  refine ⟨lib.ok.rich.project hm du i, z, dz, ?_⟩
  intro f pf fx fz B bx sat
  have richB := sat.rich hm (pf.rich hm lib fx) bx
  exact richB.project hm (r f pf fx fz B bx sat) i

/-- `Captured` contains any present real uniquely determined from a captured
parameter by an arithmetic matrix. -/
theorem Captured.unique (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) {p y : Bits M}
    (hp : Captured X K d H p) (py : Present y)
    {F : Matrix M} (ar : ArithmeticMatrix (bits X) F) {b : Num M}
    (yes : F b p y) (unique : ∀ v, Present v → F b p v → v = y) :
    Captured X K d H y := by
  obtain ⟨dp, z, dz, r⟩ := hp
  refine ⟨?_, z, dz, ?_⟩
  · obtain ⟨v, dv, hv⟩ := lib.ok.rich.choose dp ar b ⟨y, py, yes⟩
    exact unique v (lib.ok.rich.real dv) hv ▸ dv
  · intro f pf fx fz B bx sat
    have richB := sat.rich hm (pf.rich hm lib fx) bx
    obtain ⟨v, bv, hv⟩ := richB.choose (r f pf fx fz B bx sat) ar b ⟨y, py, yes⟩
    exact unique v (richB.real bv) hv ▸ bv

end TR0.Higher
