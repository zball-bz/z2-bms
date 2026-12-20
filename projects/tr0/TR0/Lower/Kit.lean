import TR0.Lower.Recurrence
import TR0.Lower.SharpOracle
import TR0.Lower.Batch
import TR0.Lower.Collar
import TR0.Lower.Restrict

/-!
# Bundled lower-bound kit and uniform arithmetic guards

Certifies `recurrenceGuard` for effective `(D, J, N)` families matching
`(sharpGround, gearNat h, nestNat h)`, packages all verified first-order
interfaces for `sharpOps` into `Kit`, proves `kitGuard` from the individual
uniform guards (including `TR0.Order.treeGuard`), and derives `kits`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below zero succ)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)

private theorem rec_jne_ar {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (_j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (_a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ f g, g ≠ (D M).nil → (D M).join f g ≠ (D M).nil) := by
  nest_numeric e _j _t _a

private theorem rec_node_join_ar {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (_j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (_a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ d u f g, (D M).join ((D M).node d u f) g = (D M).node d u ((D M).join f g)) := by
  nest_numeric e _j _t _a

private theorem rec_zero_ar {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (_e : Uniform.Effective D) (_j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ B d l u, (N M).run B d l u (zero M) = B) := by
  nest_numeric _e _j _t a

private theorem rec_valid_ar {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (_j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ B d l u m, (D M).valid (succ d) B → below d l → (B ≠ (D M).nil ∨ l = succ d) →
        (D M).valid (succ d) ((N M).run B d l u m)) := by
  nest_numeric e _j _t a

private theorem rec_x_ar {h : Nat} {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (_j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ B d f m, (D M).valid (succ d) B → Scoped (D M) h d f →
        (N M).run B d (succ d) ((N M).tall d f) (succ m) =
          (D M).join B (inner (D M) (N M) B d (succ d) f m)) := by
  dsimp only [inner, Scoped]
  nest_numeric e _j _t a

private theorem rec_z_ar {h : Nat} {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ B d f m, (D M).valid (succ d) B → Scoped (D M) h d f →
        (N M).run B d (succ (succ d)) ((N M).tall d f) (succ m) =
          (D M).join B ((J M).boost (succ d) (succ (succ d))
            (inner (D M) (N M) B d (succ (succ d)) f m))) := by
  dsimp only [inner, Scoped]
  nest_numeric e j _t a

private theorem rec_unit_ar {h : Nat} {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ B d f m, (D M).valid (succ d) B → Scoped (D M) h d f →
        (N M).run B d (succ (succ (succ d))) f (succ m) =
          (D M).join B ((J M).boost d (succ (succ (succ d)))
            ((D M).node d f ((N M).run B d (succ (succ (succ d))) f m)))) := by
  dsimp only [Scoped]
  nest_numeric e j _t a

/-- Uniform arithmetic guard certifying `Recurrence` for effective forest,
gear, and nested-branch families matching `sharpGround`, `gearNat h`, and
`nestNat h`. -/
theorem recurrenceGuard {h : Nat} {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    (e : Uniform.Effective D) (j : Gear.Effective J) (a : Nest.Effective N)
    (hD : D fullModel = sharpGround) (hJ : J fullModel = gearNat h)
    (hN : N fullModel = nestNat h) :
    Uniform.Guard (fun M => Recurrence (D M) (J M) (N M) h) := by
  obtain ⟨_, t, _⟩ := TR0.Order.tapes
  have r : Recurrence (D fullModel) (J fullModel) (N fullModel) h := by
    rw [hD, hJ, hN]
    exact recurrenceNat h
  have g0 := Guard.ofTrue (fun M => @Recurrence.mk M (D M) (J M) (N M) h)
  have g1 := g0.use (rec_jne_ar e j t a) r.jne
  have g2 := g1.use (rec_node_join_ar e j t a) r.node_join
  have g3 := g2.use (rec_zero_ar e j t a) r.zero
  have g4 := g3.use (rec_valid_ar e j t a) r.valid
  have g5 := g4.use (rec_x_ar e j t a) r.x
  have g6 := g5.use (rec_z_ar e j t a) r.z
  have g7 := g6.use (rec_unit_ar e j t a) r.unit
  exact g7

/-- Combined first-order lower-bound kit at header height `h`. -/
structure Kit {M : Uniform.Model} (D : Ops M) (J : Gear M) (N : Nest M)
    (t : TR0.Order.Tape M) (h : Nat) : Prop where
  laws : Rules D h
  tr : TR0.Order.Tree t
  vec : Vectors D J t
  rst : Restrict D J
  col : Collar D J h
  bat : Batch D J t
  tip : Tips D J N h
  recurs : Recurrence D J N h

/-- Uniform arithmetic guard certifying `Kit` for `sharpOps` and effective
gear, nested-branch, and tape families matching their standard realizations. -/
theorem kitGuard {h : Nat} {J : Gear.Family} {N : Nest.Family} {T : TR0.Order.Family}
    (j : Gear.Effective J) (a : Nest.Effective N) (t : TR0.Order.Effective T)
    (hJ : J fullModel = gearNat h) (hN : N fullModel = nestNat h)
    (hT : T fullModel = TR0.Order.tapeNat) :
    Uniform.Guard (fun M => Kit (sharpOps M) (J M) (N M) (T M) h) := by
  have k0 := Guard.ofTrue (fun M => @Kit.mk M (sharpOps M) (J M) (N M) (T M) h)
  have k1 := k0.apply (sharp_protect h)
  have k2 := k1.apply (TR0.Order.treeGuard t hT)
  have k3 := k2.apply (vectorsGuard sharp_effective j t sharp_standard hJ hT)
  have k4 := k3.apply (restrictGuard sharp_effective j sharp_standard hJ)
  have k5 := k4.apply (collarGuard sharp_effective j sharp_standard hJ)
  have k6 := k5.apply (batchGuard sharp_effective j t sharp_standard hJ hT)
  have k7 := k6.apply (tipsGuard sharp_effective j a sharp_standard hJ hN)
  have k8 := k7.apply (recurrenceGuard sharp_effective j a sharp_standard hJ hN)
  exact k8

/-- Existence of effective gear, nested-branch, and tape families matching
their standard realizations and satisfying `Kit` under a uniform arithmetic
guard for `sharpOps`. -/
theorem kits (h : Nat) :
    ∃ (J : Gear.Family) (N : Nest.Family) (T : TR0.Order.Family),
      Gear.Effective J ∧ Nest.Effective N ∧ TR0.Order.Effective T ∧
      J fullModel = gearNat h ∧ N fullModel = nestNat h ∧ T fullModel = TR0.Order.tapeNat ∧
      Uniform.Guard (fun M => Kit (sharpOps M) (J M) (N M) (T M) h) := by
  obtain ⟨J, j, hJ⟩ := gears h
  obtain ⟨N, a, hN⟩ := nests h
  obtain ⟨T, t, hT⟩ := TR0.Order.tapes
  exact ⟨J, N, T, j, a, t, hJ, hN, hT, kitGuard j a t hJ hN hT⟩

end TR0.LowerBound
