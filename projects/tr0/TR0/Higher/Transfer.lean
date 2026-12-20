import TR0.Higher.Domain
import TR0.Higher.HistIndex

/-!
# Transfer and retention of valid jump recursion histories

Transfers `readJump`, `ValidHistory`, and existence of a valid history across
`H`-saturated subdomains (`readJump_agree`, `valid_agree`,
`valid_exists_agree`), and proves `retains_history`: if the recursion
parameters `mix D (mix R P)` are retained from `z`, then any valid `K.dom`-read
history `Y` up to `i` is retained from `mix z Y` without assuming `K.dom Y`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real)
open FormalEndpoint (number)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits)
open BMSBounds.RelativeChains (Domain graph)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Project `D`, `R`, and `P` out of `mix D (mix R P)` in any `Rich X A` domain. -/
theorem unpack_params (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M} (r : Rich X A) {D R P : Bits M}
    (h : A (mix D (mix R P))) :
    A D ∧ A R ∧ A P := by
  have hD : A D := fst_mix hm D (mix R P) ▸ r.project hm h (number M 0)
  have hRP : A (mix R P) := snd_mix hm D (mix R P) ▸ r.project hm h (number M 1)
  have hR : A R := fst_mix hm R P ▸ r.project hm hRP (number M 0)
  have hP : A P := snd_mix hm R P ▸ r.project hm hRP (number M 1)
  exact ⟨hD, hR, hP⟩

/-- `readJump` agrees across an `H`-saturated subdomain `B ⊆ A` when `d + 32 ≤ H`. -/
theorem readJump_agree {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) (high : d + 32 ≤ H)
    {A B : Domain M} {P Y : Bits M}
    (ra : Rich (bits X) A) (bx : B (bits X)) (sb : Saturates (bits X) H B A)
    (bP : B P) (bY : B Y) (t : Num M) :
    readJump K (bits X) d B P Y t ↔ readJump K (bits X) d A P Y t := by
  have rb : Rich (bits X) B := sb.rich hm ra bx
  have iq := indexed_readJump hm lib d
    (P := fun _ p => fst p) (V := fun _ p => snd p) (t := fun b _ => b)
    (fun hX hb hp => AMap.identity.fst hX hb hp)
    (fun hX hb hp => AMap.identity.snd hX hb hp)
    (fun hX hb hp hv => NMap.identity hX hb hp hv)
  have h := iq.agree hm sb ra bx (rb.join bP bY) (b := t) (by omega)
  simpa only [fst_mix hm, snd_mix hm] using h

/-- `ValidHistory` agrees across an `H`-saturated subdomain `B ⊆ A` when `d + 32 ≤ H`. -/
theorem valid_agree {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) (high : d + 32 ≤ H)
    {A B : Domain M} {D R P Y : Bits M}
    (ra : Rich (bits X) A) (bx : B (bits X)) (sb : Saturates (bits X) H B A)
    (bd : B D) (br : B R) (bp : B P) (by' : B Y) (i : Num M) :
    ValidHistory K (bits X) d B D R P Y i ↔
      ValidHistory K (bits X) d A D R P Y i := by
  have rb : Rich (bits X) B := sb.rich hm ra bx
  have aFst : AMap (bits X) (fun _ p => fst p) := fun hX hb hp => AMap.identity.fst hX hb hp
  have aSnd : AMap (bits X) (fun _ p => snd p) := fun hX hb hp => AMap.identity.snd hX hb hp
  have aDF : AMap (bits X) (fun _ p => fst (fst p)) := fun hX hb hp => aFst.fst hX hb hp
  have aSF : AMap (bits X) (fun _ p => snd (fst p)) := fun hX hb hp => aFst.snd hX hb hp
  have aRSF : AMap (bits X) (fun _ p => fst (snd (fst p))) := fun hX hb hp => aSF.fst hX hb hp
  have aPSF : AMap (bits X) (fun _ p => snd (snd (fst p))) := fun hX hb hp => aSF.snd hX hb hp
  have iq := indexed_valid hm lib d
    (D := fun _ p => fst (fst p))
    (R := fun _ p => fst (snd (fst p)))
    (P := fun _ p => snd (snd (fst p)))
    (Y := fun _ p => snd p)
    (i := fun b _ => b)
    aDF aRSF aPSF aSnd (fun hX hb hp hv => NMap.identity hX hb hp hv)
  have h := iq.agree hm sb ra bx (rb.join (rb.join bd (rb.join br bp)) by') (b := i) (by omega)
  simpa only [fst_mix hm, snd_mix hm] using h

/-- Existence of a valid history agrees across an `H`-saturated subdomain `B ⊆ A`
when `d + 32 ≤ H`. -/
theorem valid_exists_agree {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n))
    (lib : Library X K H) (high : d + 32 ≤ H)
    {A B : Domain M} {D R P : Bits M}
    (ra : Rich (bits X) A) (bx : B (bits X)) (sb : Saturates (bits X) H B A)
    (bd : B D) (br : B R) (bp : B P) (i : Num M) :
    (∃ Y, B Y ∧ ValidHistory K (bits X) d B D R P Y i) ↔
      (∃ Y, A Y ∧ ValidHistory K (bits X) d A D R P Y i) := by
  have rb : Rich (bits X) B := sb.rich hm ra bx
  have aFst : AMap (bits X) (fun _ p => fst p) := fun hX hb hp => AMap.identity.fst hX hb hp
  have aSnd : AMap (bits X) (fun _ p => snd p) := fun hX hb hp => AMap.identity.snd hX hb hp
  have aRS : AMap (bits X) (fun _ p => fst (snd p)) := fun hX hb hp => aSnd.fst hX hb hp
  have aPS : AMap (bits X) (fun _ p => snd (snd p)) := fun hX hb hp => aSnd.snd hX hb hp
  have iq := indexed_valid_exists hm lib d
    (D := fun _ p => fst p)
    (R := fun _ p => fst (snd p))
    (P := fun _ p => snd (snd p))
    (i := fun b _ => b)
    aFst aRS aPS (fun hX hb hp hv => NMap.identity hX hb hp hv)
  have h := iq.agree hm sb ra bx (rb.join bd (rb.join br bp)) (b := i) (by omega)
  simpa only [fst_mix hm, snd_mix hm] using h

/-- If `mix D (mix R P)` is retained from `z`, then any valid `K.dom`-read history
`Y` up to `i` is retained from `mix z Y` (without assuming `K.dom Y`). -/
theorem retains_history {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) (high : d + 32 ≤ H)
    {D R P Y z : Bits M} {i : Num M}
    (wo : TR0.Order.WO D (graph R)) (hi : D i)
    (rs : Retains X K d H z (mix D (mix R P)))
    (valid : ValidHistory K (bits X) d K.dom D R P Y i) :
    Retains X K d H (mix z Y) Y := by
  intro f pf fx fzY B bx sb
  have rf : Rich (bits X) f.domain := pf.rich hm lib fx
  have fz : f.domain z := fst_mix hm z Y ▸ rf.project hm fzY (number M 0)
  have fY : f.domain Y := snd_mix hm z Y ▸ rf.project hm fzY (number M 1)
  have rb : Rich (bits X) B := sb.rich hm rf bx
  have bDRP : B (mix D (mix R P)) := rs f pf fx fz B bx sb
  obtain ⟨bD, bR, bP⟩ := unpack_params hm rb bDRP
  have fD : f.domain D := sb.1 bD
  have fR : f.domain R := sb.1 bR
  have fP : f.domain P := sb.1 bP
  have vfY : ValidHistory K (bits X) d f.domain D R P Y i :=
    (Band.valid_iff hm le lib pf fx fD fR fP fY i).mpr valid
  obtain ⟨Y', bY', vbY'⟩ :=
    (valid_exists_agree hm lib high rf bx sb bD bR bP i).mpr ⟨Y, fY, vfY⟩
  have vfY' : ValidHistory K (bits X) d f.domain D R P Y' i :=
    (valid_agree hm lib high rf bx sb bD bR bP bY' i).mp vbY'
  have eq : Y' = Y :=
    valid_unique hm wo (rf.real fD) (rf.real fR) hi (rb.real bY') (rf.real fY) vfY' vfY
  exact eq ▸ bY'

end TR0.Higher
