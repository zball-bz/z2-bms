import TR0.Lower.Stem
import TR0.Lower.Permit

/-!
# Safety of stems for the lower-bound root forest

Defines `Safe` (every world and stack at depth `d + 1` permits `stem D J r d`)
and `Adds` (adding one boosted bud over a valid, absolute forest preserves
absoluteness under any fitting root header). Proves `safe_zero` directly from
`permit_of_fill` and `W.singleton`, and `safe_succ` from `Adds` via
`permit_of_moves`, `stem_move`, `kit.tip.one`, and internal number induction
(`Context.ind`) over `N.run`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below zero succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits owns Present Context Language)
open BMSBounds.Forest
  (Calls Ops Readable Stack Along System Fits Boundary Move W wAr
   ltLift ltNext)

variable {M : BMSBounds.Forest.Uniform.Model} {h : Nat}

/-- Every world and stack at depth `d + 1` grants permission for `stem D J r d`. -/
def Safe (D : Ops M) (J : Gear M) {X : Real M} (L : Language (bits X) h)
    (P : Calls M) (Ω : RelativeChains.Domain M) (r : Nat) : Prop :=
  ∀ (A : Bits M), World L Ω A → ∀ d p, Stack L A (succ d) p → P A d p (stem D J r d)

/-- Adding one boosted bud over a valid, absolute forest `G` preserves
absoluteness under any fitting root header `f`. -/
def Adds (D : Ops M) (J : Gear M) {X : Real M} (L : Language (bits X) h)
    (P : Calls M) (Ω : RelativeChains.Domain M) (r : Nat) : Prop :=
  ∀ (A y : Bits M) (d v f G : Num M),
    World L Ω A → owns A y → Stack L y d v → Fits D L y d v f A →
    D.valid d G → Absolute D L P y d v G →
    Absolute D L P y d v
      (D.node d f (D.join (stem D J r d) (bud D J d (J.boost d (succ (succ (succ d))) G))))

/-- Base case: the empty stem `stem D J 0 d` is always safe. -/
theorem safe_zero {D : Ops M} {J : Gear M} {X : Real M}
    {L : Language (bits X) h} {P : Calls M} {Ω : RelativeChains.Domain M}
    [Forest.Readable D] (E : System D L P) :
    Safe D J L P Ω 0 := by
  intro A wa d p s
  apply permit_of_fill E wa.present s (E.laws.hor.empty (succ d))
  intro m q e y v f c ext fit
  rw [E.laws.maps.nil ext.1]
  exact W.singleton E wa.present wa.good (c.inside E.model) fit

/-- Inductive step: if `Adds` holds at `r`, then `stem D J (r + 1) d` is safe. -/
theorem safe_succ {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {X : Real M} {L : Language (bits X) h} {P : Calls M} {Ω : RelativeChains.Domain M}
    {r : Nat} [Forest.Readable D] [Nest.Readable N]
    (E : System D L P) (kit : Kit D J N t h) (hadd : Adds D J L P Ω r) :
    Safe D J L P Ω (r + 1) := by
  intro A wa d p s
  apply permit_of_moves E wa.present s (stem_valid kit (r + 1))
  intro m q e y v f z c ext fit mv
  rw [stem_move E.model kit ext.1 (r + 1)] at mv
  let U : Num M := D.join (stem D J r m) (bud D J m D.nil)
  have bud_join (g : Num M) : D.join (bud D J m D.nil) g = bud D J m g := by
    simp only [bud, kit.recurs.node_join, kit.bat.unit]
  have hbody : D.join U (D.node (succ (succ (succ m))) (J.one m) D.nil) =
      stem D J (r + 1) m := by
    change D.join (D.join (stem D J r m) (bud D J m D.nil)) _ =
      D.join (stem D J r m) (bud D J m _)
    rw [kit.bat.assoc, bud_join]
  have hU : D.valid (succ m) U :=
    E.laws.hor.join (stem_valid kit r) (bud_valid kit (E.laws.hor.empty _))
  have hm3 : below m (succ (succ (succ m))) :=
    ltLift E.model (ltLift E.model (ltNext E.model m))
  have htip := kit.tip.one m f U (succ (succ (succ m))) hU hm3
  rw [← hbody] at mv
  have ⟨k, hz⟩ : ∃ k, z = D.node m f (N.run U m (succ (succ (succ m))) f k) := by
    rcases mv with st | ⟨i, w, e', b, hi, _, _, _, _, _, hole⟩
    · exact htip.1 z st
    · exact (htip.2 i e' b z hi hole).elim
  rw [hz]
  have hUne : U ≠ D.nil := kit.recurs.jne _ _ (kit.tip.ne _ _ _)
  have ay : owns A y := c.inside E.model
  have sy : Stack L y m v := c.small E.model
  have py : Present y := wa.present.project E.model ay
  obtain ⟨C, ⟨cc⟩, cx, cA, cy, _, cm, cv, cU⟩ :=
    BMSBounds.Ramified.room (X0 := bits X) (X1 := A) (X2 := y) (X3 := y)
      m v U ⟨X, rfl⟩ wa.present py py
  let B : Context M :=
    ⟨Unit, DiagramFormula.N :: C.B, C.F, fun _ =>
      (C.atEnv cc).pushBound (sort := DiagramFormula.N) f⟩
  have tmC {a : Num M} (ha : C.Tm (fun _ => a)) : B.Tm (fun _ => a) := by
    obtain ⟨u, hu⟩ := ha.wk
    exact ⟨u, fun _ => hu (cc, f)⟩
  have vC {R : Bits M} (hR : C.V (fun _ => R)) : B.V (fun _ => R) := by
    obtain ⟨u, har, hu⟩ := hR.wk
    exact ⟨u, har, fun b => hu ((cc, f), b.2)⟩
  have bx : B.V (fun _ => bits X) := vC cx
  have bA : B.V (fun _ => A) := vC cA
  have by' : B.V (fun _ => y) := vC cy
  have bm : B.Tm (fun _ => m) := tmC cm
  have bv : B.Tm (fun _ => v) := tmC cv
  have bU : B.Tm (fun _ => U) := tmC cU
  have bf : B.Tm (fun _ => f) := ⟨.bvar .here, fun _ => rfl⟩
  let Q : Num M → Prop := fun l =>
    ∀ g w, N.run U m (succ (succ (succ m))) f l = g → D.node m f g = w →
      W D L P A y m v w
  have hQar : B.more.Ar (fun x => Q x.2) := by
    dsimp only [Q]
    repeat' with_reducible (first
      | apply wAr (P := P) E.ar
      | apply Nest.Readable.run
      | apply Forest.Readable.node
      | frame_atom)
  have hQbase : Q (zero M) := by
    intro g w hg hw
    rw [kit.recurs.zero] at hg
    subst hg hw
    apply (absolute_iff E.model E.ar wa.rich ay).mp
    have hab0 : Absolute D L P y m v D.nil :=
      (absolute_iff E.model E.ar wa.rich ay).mpr (W.nil E sy)
    have hres := hadd A y m v f D.nil wa ay sy fit (E.laws.hor.empty m) hab0
    rwa [kit.rst.zero] at hres
  have hQstep : ∀ l, Q l → Q (succ l) := by
    intro l ih g w hg hw
    let G : Num M := D.node m f (N.run U m (succ (succ (succ m))) f l)
    have hAG : Absolute D L P y m v G :=
      (absolute_iff E.model E.ar wa.rich ay).mpr (ih _ _ rfl rfl)
    have hVG : D.valid m G :=
      E.laws.hor.node (kit.recurs.valid U m (succ (succ (succ m))) f l hU hm3 (Or.inl hUne))
    have hres : W D L P A y m v
        (D.node m f (D.join (stem D J r m) (bud D J m (J.boost m (succ (succ (succ m))) G)))) :=
      (absolute_iff E.model E.ar wa.rich ay).mp (hadd A y m v f G wa ay sy fit hVG hAG)
    have heq : D.join (stem D J r m) (bud D J m (J.boost m (succ (succ (succ m))) G)) =
        N.run U m (succ (succ (succ m))) f (succ l) := by
      rw [kit.recurs.unit U m f l hU fit.scoped, ← bud_join, ← kit.bat.assoc]
    rwa [heq, hg, hw] at hres
  exact Context.ind E.model (C := B) () Q hQar hQbase hQstep k _ _ rfl rfl

#print axioms safe_zero
#print axioms safe_succ

end TR0.LowerBound
