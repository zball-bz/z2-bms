import TR0.Lower.Kit
import TR0.Lower.Front

/-!
# Buds, sprigs, and stems for the lower-bound root forest

Defines `bud`, `sprig`, and `stem` over a forest algebra `D` and gear `J`,
relates `bud` to `front` on a singleton tape (`front_single`), proves depth
validity (`bud_valid`, `sprig_valid`, `stem_valid`) and transport along
embeddings (`bud_move`, `sprig_move`, `stem_move`), and certifies uniform
arithmetic guards matching the encoded root of `lower_of_sharp` (`stem_guard`,
`stem_guard_sharp`) and scoping of the root header (`header_scoped_guard`).
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below zero succ)
open FormalEndpoint (number)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)

variable {M : Uniform.Model} {h : Nat}

/-- Double-barred node wrapping a body `g` at depth `d + 1`. -/
def bud (D : Ops M) (J : Gear M) (d g : Num M) : Num M :=
  D.node (succ d) (J.bar d) (D.node (succ (succ d)) (J.bar d) g)

/-- Single sprig unit: a bud over a unit-headed leaf at depth `d + 3`. -/
def sprig (D : Ops M) (J : Gear M) (d : Num M) : Num M :=
  bud D J d (D.node (succ (succ (succ d))) (J.one d) D.nil)

/-- Concatenation of `r` copies of `sprig D J d`. -/
def stem (D : Ops M) (J : Gear M) : Nat → Num M → Num M
  | 0, _ => D.nil
  | r + 1, d => D.join (stem D J r d) (sprig D J d)

/-- The front of a singleton tape reduces to `bud`. -/
theorem front_single {D : Ops M} {J : Gear M} {t : TR0.Order.Tape M}
    (vec : Vectors D J t) (bat : Batch D J t) (d g : Num M) :
    front D J d (t.push t.nil g) = bud D J d g := by
  simp only [front, bud, vec.strip_push, vec.strip_nil, bat.unit]

/-- A bud over a body valid at depth `d + 3` is valid at depth `d + 1`. -/
theorem bud_valid {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {d g : Num M} (kit : Kit D J N t h) (hg : D.valid (succ (succ (succ d))) g) :
    D.valid (succ d) (bud D J d g) :=
  kit.laws.hor.node (kit.laws.hor.node hg)

/-- A sprig is valid at depth `d + 1`. -/
theorem sprig_valid {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {d : Num M} (kit : Kit D J N t h) :
    D.valid (succ d) (sprig D J d) :=
  bud_valid kit (kit.laws.hor.node (kit.laws.hor.empty _))

/-- A stem of any length `r` is valid at depth `d + 1`. -/
theorem stem_valid {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {d : Num M} (kit : Kit D J N t h) : ∀ r : Nat, D.valid (succ d) (stem D J r d)
  | 0 => kit.laws.hor.empty (succ d)
  | r + 1 => kit.laws.hor.join (stem_valid kit r) (sprig_valid kit)

/-- Moving a bud along `D.emb (succ d) (succ m) e` commutes with `bud`. -/
theorem bud_move {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {d m e g : Num M} (hm : Theory.Models M (BMSBounds.theory h))
    (kit : Kit D J N t h) (he : D.emb (succ d) (succ m) e)
    (hg : D.valid (succ (succ (succ d))) g) :
    D.move e (bud D J d g) = bud D J m (D.move e g) := by
  have _ := hg
  have nz : ∀ a : Num M, succ a ≠ zero M := hm _ .nonzero
  have inj : ∀ a b : Num M, succ a = succ b → a = b := hm _ .injective
  have hu : len t (t.push t.nil g) = succ (zero M) := by
    rw [kit.vec.length, kit.vec.empty]
  obtain ⟨v, hlen, hat, hstrip⟩ := kit.vec.transport d m e (t.push t.nil g) he
  rw [hu] at hlen hat
  have hvne : v ≠ t.nil := by
    intro hnil
    rw [hnil, kit.vec.empty] at hlen
    exact nz (zero M) hlen.symm
  obtain ⟨p, a, rfl⟩ := kit.tr.pop v hvne
  rw [kit.vec.length] at hlen
  have hp0 : len t p = zero M := inj _ _ hlen
  have hp : p = t.nil := by
    by_contra hpne
    obtain ⟨q, b, rfl⟩ := kit.tr.pop p hpne
    rw [kit.vec.length] at hp0
    exact nz _ hp0
  subst hp
  have ha : a = D.move e g := by
    have h0 := hat (zero M) (ltNext hm (zero M))
    rw [← kit.vec.empty, kit.vec.last, kit.vec.last] at h0
    exact h0
  subst ha
  calc
    D.move e (bud D J d g)
        = D.move e (front D J d (t.push t.nil g)) := by
            rw [front_single kit.vec kit.bat]
    _ = front D J m (t.push t.nil (D.move e g)) :=
            front_move kit.rst he hstrip
    _ = bud D J m (D.move e g) :=
            front_single kit.vec kit.bat m (D.move e g)

/-- Moving a sprig along `D.emb (succ d) (succ m) e` shifts it to depth `m`. -/
theorem sprig_move {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {d m e : Num M} (hm : Theory.Models M (BMSBounds.theory h))
    (kit : Kit D J N t h) (he : D.emb (succ d) (succ m) e) :
    D.move e (sprig D J d) = sprig D J m := by
  have hg : D.valid (succ (succ (succ d))) (D.node (succ (succ (succ d))) (J.one d) D.nil) :=
    kit.laws.hor.node (kit.laws.hor.empty _)
  have he3 : D.emb (succ (succ (succ d))) (succ (succ (succ m))) e :=
    kit.laws.maps.extend (kit.laws.maps.extend he)
  rw [sprig, sprig, bud_move hm kit he hg, kit.rst.unit d m e he D.nil,
    kit.laws.maps.nil he3]

/-- Moving a stem along `D.emb (succ d) (succ m) e` shifts it to depth `m`. -/
theorem stem_move {D : Ops M} {J : Gear M} {N : Nest M} {t : TR0.Order.Tape M}
    {d m e : Num M} (hm : Theory.Models M (BMSBounds.theory h))
    (kit : Kit D J N t h) (he : D.emb (succ d) (succ m) e) :
    ∀ r : Nat, D.move e (stem D J r d) = stem D J r m
  | 0 => kit.laws.maps.nil he
  | r + 1 => by
    rw [stem, stem,
      kit.laws.maps.join he (stem_valid kit r) (sprig_valid kit),
      stem_move hm kit he r, sprig_move hm kit he]

private def sprigText (h : Nat) : Word.Text :=
  [(1, barCode h 0), (2, barCode h 0), (3, Encodable.encode (1 :: List.replicate h 0))]

private theorem word_sprig (h : Nat) :
    Word.word (sprig sharpGround (gearNat h) (zero fullModel)) = sprigText h := by
  change Word.word (Encodable.encode ((1, barCode h 0) :: Word.word (Encodable.encode
    ((2, barCode h 0) :: Word.word (Encodable.encode
      ((3, Encodable.encode (1 :: List.replicate h 0)) ::
        Word.word (Encodable.encode ([] : Word.Text)))))))) = _
  simp only [Word.word_code, sprigText]

private theorem word_stem (h r : Nat) :
    Word.word (stem sharpGround (gearNat h) r (zero fullModel)) =
      (List.replicate r (sprigText h)).flatten := by
  induction r with
  | zero =>
    change Word.word (Encodable.encode ([] : Word.Text)) = []
    exact Word.word_code []
  | succ r ih =>
    change Word.word (Encodable.encode
      (Word.word (stem sharpGround (gearNat h) r (zero fullModel)) ++
        Word.word (sprig sharpGround (gearNat h) (zero fullModel)))) = _
    rw [Word.word_code, ih, word_sprig, List.replicate_succ', List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem stem_val {J : Gear.Family} (j : Gear.Effective J)
    {C : Uniform.Scene} {d : C.Arguments} (hd : C.Val d) :
    ∀ r : Nat, C.Val (fun M s => stem (sharpOps M) (J M) r (d M s))
  | 0 => sharp_effective.nil
  | r + 1 =>
    sharp_effective.join (stem_val j hd r)
      (sharp_effective.node hd.succ (j.bar hd)
        (sharp_effective.node hd.succ.succ (j.bar hd)
          (sharp_effective.node hd.succ.succ.succ (j.one hd) sharp_effective.nil)))

/-- Uniform arithmetic guard identifying the rooted stem with the encoded
series word. -/
theorem stem_guard (h : Nat) {J : Gear.Family} (j : Gear.Effective J)
    (hJ : J fullModel = gearNat h) (r : Nat) :
    Uniform.Guard (fun M =>
      (sharpOps M).node (zero M)
        (FormalEndpoint.number M (Encodable.encode (List.replicate (h + 1) 0)))
        (stem (sharpOps M) (J M) r (zero M)) =
      FormalEndpoint.number M
        (Encodable.encode
          ([(0, Encodable.encode (List.replicate (h + 1) 0))] ++
            (List.replicate r
              [(1, barCode h 0),
               (2, barCode h 0),
               (3, Encodable.encode (1 :: List.replicate h 0))]).flatten))) := by
  apply Guard.ofAr
  · exact (sharp_effective.node (Uniform.origin _) (Uniform.numeral _ _)
      (stem_val j (Uniform.origin _) r)).eq (Uniform.numeral _ _)
  · rw [sharp_standard, hJ, Picture.number_std, Picture.number_std]
    change Encodable.encode
      ((0, Encodable.encode (List.replicate (h + 1) 0)) ::
        Word.word (stem sharpGround (gearNat h) r (zero fullModel))) = _
    rw [word_stem]
    simp only [List.singleton_append, sprigText]

/-- Specialization of `stem_guard` matching the root of `lower_of_sharp` at
`h = k + 1` and `r = m + 1`. -/
theorem stem_guard_sharp {k m : Nat} {J : Gear.Family}
    (j : Gear.Effective J) (hJ : J fullModel = gearNat (k + 1)) :
    Uniform.Guard (fun M =>
      (sharpOps M).node (zero M)
        (FormalEndpoint.number M (Encodable.encode (List.replicate (k + 2) 0)))
        (stem (sharpOps M) (J M) (m + 1) (zero M)) =
      FormalEndpoint.number M
        (Encodable.encode
          ([(0, Encodable.encode (List.replicate (k + 2) 0))] ++
            (List.replicate (m + 1)
              [(1, Encodable.encode (List.replicate (k + 2) 1)),
               (2, Encodable.encode (List.replicate (k + 2) 1)),
               (3, Encodable.encode (1 :: List.replicate (k + 1) 0))]).flatten))) :=
  stem_guard (k + 1) j hJ (m + 1)

/-- Uniform arithmetic guard proving the zero root header is `Scoped` at depth
`0` (it carries no edges in the standard model). -/
theorem header_scoped_guard (h : Nat) :
    Uniform.Guard (fun M =>
      Scoped (sharpOps M) h (zero M)
        (FormalEndpoint.number M (Encodable.encode (List.replicate (h + 1) 0)))) := by
  apply Guard.ofAr
  · dsimp only [Scoped]
    have e := sharp_effective
    numeric e
  · intro k i hedge
    exfalso
    rw [sharp_standard, Picture.number_std] at hedge
    have hget : Word.get (Encodable.encode (List.replicate (h + 1) 0)) k = 0 := by
      simp only [Word.get, Word.digits_code, List.getElem?_replicate]
      split <;> rfl
    simp [sharpGround, Word.ground, Word.mark, hget] at hedge

end TR0.LowerBound
