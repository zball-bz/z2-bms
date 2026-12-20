import TR0.Lower.CollarNat
import TR0.Lower.Vectors

/-!
# Collar interface and arithmetic guard

Defines the collar wrapper `wrap` and the first-order structure `Collar`
capturing step inversion (`step`), sub-collar skipping (`skip`), and external
hole lowering (`hole`) across raised finite words. Verifies `collarNat` in the
standard model from `collar_step`, `skip_step`, `lower_slot`, and
`Word.copy_steps`, and packages `collarGuard` as a `Uniform.Guard` for
effective forest and gear families matching `sharpGround` and `gearNat h`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below succ)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)
open StandardCertificateTrace (below_iff)
open Encodable (encode)

/-- Wraps a raised word `G` behind a depth-`m` collar `(m, e)` and a left
context `T` valid at depth `m + 1`. -/
def wrap {M : Uniform.Model} (D : Ops M) (J : Gear M) (i m e T G : Num M) : Num M :=
  D.node m e (D.join T (J.boost i (succ m) G))

/-- First-order axioms expressing step inversion, sub-collar skipping, and
external hole lowering through `J.boost`. -/
structure Collar {M : Uniform.Model} (D : Ops M) (J : Gear M) (h : Nat) : Prop where
  step : ∀ i m e T G z,
    below i (succ m) → D.valid (succ m) T → D.valid i G → G ≠ D.nil →
    D.step m (wrap D J i m e T G) z →
    ∃ Y, D.step i G Y ∧ (z = wrap D J i m e T Y ∨ Copies D (wrap D J i m e T Y) z)
  skip : ∀ i m e f T G z,
    below i (succ m) → D.valid (succ m) T → D.valid i G → G ≠ D.nil →
    D.step m (D.node m e (D.join T (D.node (succ m) f (J.boost i (succ (succ m)) G)))) z →
    ∃ Y, D.step (succ m) (D.node (succ m) f (J.boost i (succ (succ m)) G)) Y ∧
      z = D.node m e (D.join T Y)
  hole : ∀ i m k f b G z,
    below i m → D.valid i G → below k m → Scoped D h k f →
    D.hole (J.boost i m G) k f b z →
    below k i ∧ ∃ Y, D.hole G k f b Y ∧ z = J.boost i m Y

private theorem word_ne_nil {G : ℕ} (h : G ≠ sharpGround.nil) : Word.word G ≠ [] := by
  intro hw
  apply h
  calc
    G = encode (Word.word G) := (Word.code_word G).symm
    _ = encode ([] : Word.Text) := by rw [hw]

private theorem wrap_nat (h i m e T G : ℕ) :
    wrap sharpGround (gearNat h) i m e T G =
      encode ((m, e) :: (Word.word T ++ raiseText i (m + 1) (Word.word G))) := by
  change encode ((m, e) :: Word.word (encode (Word.word T ++
    Word.word (encode (raiseText i (m + 1) (Word.word G)))))) = _
  simp only [Word.word_code]

private theorem sub_nat (h i m f G : ℕ) :
    sharpGround.node (succ m) f ((gearNat h).boost i (succ (succ m)) G) =
      encode (((m + 1, f) : Word.Point) :: raiseText i (m + 2) (Word.word G)) := by
  change encode (((m + 1, f) : Word.Point) ::
    Word.word (encode (raiseText i (m + 2) (Word.word G)))) = _
  simp only [Word.word_code]

private theorem skip_nat (h i m e f T G : ℕ) :
    sharpGround.node m e (sharpGround.join T
      (sharpGround.node (succ m) f ((gearNat h).boost i (succ (succ m)) G))) =
      encode (((m, e) : Word.Point) :: (Word.word T ++
        ((m + 1, f) : Word.Point) :: raiseText i (m + 2) (Word.word G))) := by
  rw [sub_nat]
  change encode (((m, e) : Word.Point) :: Word.word (encode (Word.word T ++
    Word.word (encode (((m + 1, f) : Word.Point) :: raiseText i (m + 2) (Word.word G)))))) = _
  simp only [Word.word_code]

/-- Verification of `Collar` on the standard model for every height `h`. -/
theorem collarNat (h : Nat) : Collar sharpGround (gearNat h) h where
  step i m e T G z hi vT vG ng st := by
    have le : i ≤ m := Nat.lt_succ_iff.mp ((below_iff ..).mp hi)
    have st' : SharpStep m ((m, e) :: (Word.word T ++ raiseText i (m + 1) (Word.word G)))
        (Word.word z) := by
      rw [wrap_nat] at st
      simpa only [sharpGround, Word.ground, Word.word_code] using st
    obtain ⟨Y, sY, hcase⟩ := collar_step le vT vG (word_ne_nil ng) st'
    refine ⟨encode Y, ?_, ?_⟩
    · simpa only [sharpGround, Word.ground, Word.word_code] using sY
    · rcases hcase with hz | ⟨n, hz⟩
      · left
        calc
          z = encode (Word.word z) := (Word.code_word z).symm
          _ = encode ((m, e) :: (Word.word T ++ raiseText i (m + 1) Y)) := by rw [hz]
          _ = wrap sharpGround (gearNat h) i m e T (encode Y) := by
            simp only [wrap_nat, Word.word_code]
      · right
        have hz' : z = encode (Word.copies ((m, e) :: (Word.word T ++ raiseText i (m + 1) Y)) n) := by
          calc
            z = encode (Word.word z) := (Word.code_word z).symm
            _ = _ := by rw [hz]
        rw [hz', wrap_nat, Word.word_code]
        exact Word.copy_steps _ n
  skip i m e f T G z hi vT vG ng st := by
    have le : i ≤ m := Nat.lt_succ_iff.mp ((below_iff ..).mp hi)
    have st' : SharpStep m
        ((m, e) :: (Word.word T ++ (m + 1, f) :: raiseText i (m + 2) (Word.word G)))
        (Word.word z) := by
      rw [skip_nat] at st
      simpa only [sharpGround, Word.ground, Word.word_code] using st
    obtain ⟨Y, sY, hz⟩ := skip_step le vT vG (word_ne_nil ng) st'
    refine ⟨encode Y, ?_, ?_⟩
    · rw [sub_nat]
      change SharpStep (m + 1)
        (Word.word (encode (((m + 1, f) : Word.Point) :: raiseText i (m + 2) (Word.word G))))
        (Word.word (encode Y))
      simpa only [Word.word_code] using sY
    · calc
        z = encode (Word.word z) := (Word.code_word z).symm
        _ = encode ((m, e) :: (Word.word T ++ Y)) := by rw [hz]
        _ = sharpGround.node m e (sharpGround.join T (encode Y)) := by
          simp only [sharpGround, Word.ground, Word.word_code]
  hole i m k f b G z hi vG hk sc hh := by
    have le : i ≤ m := Nat.le_of_lt ((below_iff ..).mp hi)
    have lt : k < m := (below_iff ..).mp hk
    have hslot : Word.slot (raiseText i m (Word.word G)) k f (Word.word b) (Word.word z) := by
      simpa only [sharpGround, Word.ground, gearNat, Word.word_code] using hh
    obtain ⟨hki, Y, sY, hz⟩ := lower_slot le vG lt sc hslot
    refine ⟨(below_iff ..).mpr hki, encode Y, ?_, ?_⟩
    · simpa only [sharpGround, Word.ground, Word.word_code] using sY
    · calc
        z = encode (Word.word z) := (Word.code_word z).symm
        _ = encode (raiseText i m Y) := by rw [hz]
        _ = (gearNat h).boost i m (encode Y) := by
          simp only [gearNat, Word.word_code]

private theorem step_ar {D : Uniform.Algebra} {J : Gear.Family} {T : TR0.Order.Family}
    (e : Uniform.Effective D) (j : Gear.Effective J) (_t : TR0.Order.Effective T) :
    Uniform.closed.Ar (fun M _ =>
      ∀ i m a T0 G z,
        below i (succ m) → (D M).valid (succ m) T0 → (D M).valid i G → G ≠ (D M).nil →
        (D M).step m (wrap (D M) (J M) i m a T0 G) z →
        ∃ Y, (D M).step i G Y ∧
          (z = wrap (D M) (J M) i m a T0 Y ∨ Copies (D M) (wrap (D M) (J M) i m a T0 Y) z)) := by
  dsimp only [wrap, Copies]
  gear_numeric e j _t

private theorem skip_ar {D : Uniform.Algebra} {J : Gear.Family} {T : TR0.Order.Family}
    (e : Uniform.Effective D) (j : Gear.Effective J) (_t : TR0.Order.Effective T) :
    Uniform.closed.Ar (fun M _ =>
      ∀ i m a f T0 G z,
        below i (succ m) → (D M).valid (succ m) T0 → (D M).valid i G → G ≠ (D M).nil →
        (D M).step m
          ((D M).node m a ((D M).join T0 ((D M).node (succ m) f ((J M).boost i (succ (succ m)) G)))) z →
        ∃ Y, (D M).step (succ m) ((D M).node (succ m) f ((J M).boost i (succ (succ m)) G)) Y ∧
          z = (D M).node m a ((D M).join T0 Y)) := by
  gear_numeric e j _t

private theorem hole_ar {h : Nat} {D : Uniform.Algebra} {J : Gear.Family} {T : TR0.Order.Family}
    (e : Uniform.Effective D) (j : Gear.Effective J) (_t : TR0.Order.Effective T) :
    Uniform.closed.Ar (fun M _ =>
      ∀ i m k f b G z,
        below i m → (D M).valid i G → below k m → Scoped (D M) h k f →
        (D M).hole ((J M).boost i m G) k f b z →
        below k i ∧ ∃ Y, (D M).hole G k f b Y ∧ z = (J M).boost i m Y) := by
  dsimp only [Scoped]
  gear_numeric e j _t

/-- Uniform arithmetic guard certifying `Collar` for effective forest and
gear families matching `sharpGround` and `gearNat h`. -/
theorem collarGuard {h : Nat} {D : Uniform.Algebra} {J : Gear.Family}
    (e : Uniform.Effective D) (j : Gear.Effective J)
    (hD : D fullModel = sharpGround) (hJ : J fullModel = gearNat h) :
    Guard (fun M => Collar (D M) (J M) h) := by
  obtain ⟨_, t, _⟩ := TR0.Order.tapes
  have c : Collar (D fullModel) (J fullModel) h := by
    rw [hD, hJ]
    exact collarNat h
  have c0 := Guard.ofTrue (fun M => @Collar.mk M (D M) (J M) h)
  have c1 := c0.use (step_ar e j t) c.step
  have c2 := c1.use (skip_ar e j t) c.skip
  have c3 := c2.use (hole_ar e j t) c.hole
  exact c3

#print axioms collarNat
#print axioms collarGuard

end TR0.LowerBound
