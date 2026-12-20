import TR0.Lower.Packet
import Forest.Plain

/-!
# Batch repetition interface, standard verification, and packet replication

Defines the first-order structure `Batch` packaging monoid laws for `D.join`
and tape-level batch repetition compatible with `J.strip` and `Copies`.
Verifies `batchNat` on the standard model, certifies `batchGuard` as a
`Uniform.Guard` via `gear_numeric`, and proves `Packet.replicate`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below zero succ)
open BMSBounds
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)
open StandardCertificateTrace (below_iff)
open Encodable (encode)

variable {M : Uniform.Model}

/-- Monoid laws for `D.join` together with repetition of a single `(x, g)`
entry along `TR0.Order.Times` matching `Copies` under `J.strip`. -/
structure Batch (D : Ops M) (J : Gear M) (t : TR0.Order.Tape M) : Prop where
  unit : ∀ g, D.join D.nil g = g
  assoc : ∀ f g z, D.join (D.join f g) z = D.join f (D.join g z)
  repeatZ : ∀ d w u x g z, len t w = len t u →
    Copies D (D.node (succ (succ d)) (J.bar d) g) z →
    ∃ w' u', TR0.Order.Times t w x w' ∧ len t w' = len t u' ∧
      (∀ i, below i (len t w') →
        ((below i (len t w) ∧ D.atTime w' i = D.atTime w i ∧ D.atTime u' i = D.atTime u i) ∨
         (D.atTime w' i = x ∧ D.atTime u' i = g))) ∧
      J.strip d u' = D.join (J.strip d u) z

private theorem len_tapeNat (u : ℕ) : len TR0.Order.tapeNat u = (Word.digits u).length := by
  change (Word.digits u).length - (Word.digits (encode ([] : List ℕ))).length =
    (Word.digits u).length
  rw [Word.digits_code]
  exact Nat.sub_zero _

private theorem stripText_replicate (h d g m : ℕ) :
    stripText h d (List.replicate m g) =
      Word.copies (((d + 2, barCode h d) : Word.Point) :: Word.word g) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stripText, List.replicate_succ, List.flatMap_cons, Word.copies,
      List.flatten_cons] at ih ⊢
    rw [ih]

private theorem copies_word_eq {a z : ℕ} (hcop : Copies sharpGround a z) :
    ∃ m : ℕ, Word.word z = Word.copies (Word.word a) m := by
  obtain ⟨t, m, hbase, hlast, hnext⟩ := hcop
  have hiter : ∀ k : ℕ, k ≤ m →
      Word.word (sharpGround.atTime t k) = Word.copies (Word.word a) k := by
    intro k hk
    induction k with
    | zero =>
      change Word.word (sharpGround.atTime t (zero fullModel)) = Word.copies (Word.word a) 0
      rw [hbase]
      change Word.word (encode ([] : Word.Text)) = []
      exact Word.word_code []
    | succ k ih =>
      have hkm : below k m := (below_iff ..).mpr (by omega)
      have hstep := hnext k hkm
      change Word.word (sharpGround.atTime t (succ k)) = _
      rw [hstep]
      change Word.word (encode (Word.word a ++ Word.word (sharpGround.atTime t k))) = _
      rw [Word.word_code, ih (by omega)]
      simp [Word.copies, List.replicate_succ]
  exact ⟨m, hlast ▸ hiter m le_rfl⟩

/-- Verification of `Batch` on the standard model for every height `h`. -/
theorem batchNat (h : Nat) : Batch sharpGround (gearNat h) TR0.Order.tapeNat where
  unit g := by
    change encode (Word.word (encode ([] : Word.Text)) ++ Word.word g) = g
    rw [Word.word_code, List.nil_append, Word.code_word]
  assoc f g z := by
    change encode (Word.word (encode (Word.word f ++ Word.word g)) ++ Word.word z) =
      encode (Word.word f ++ Word.word (encode (Word.word g ++ Word.word z)))
    simp only [Word.word_code, List.append_assoc]
  repeatZ d w u x g z hlen hcop := by
    obtain ⟨m, hm⟩ := copies_word_eq hcop
    let w' : ℕ := encode (Word.digits w ++ List.replicate m x)
    let u' : ℕ := encode (Word.digits u ++ List.replicate m g)
    have hwl : (Word.digits w).length = (Word.digits u).length := by
      simpa only [len_tapeNat] using hlen
    have hlen' : len TR0.Order.tapeNat w' = len TR0.Order.tapeNat u' := by
      simp [w', u', len_tapeNat, hwl]
    refine ⟨w', u', ?_, hlen', ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change List.IsPrefix (Word.digits w) (Word.digits w')
        simp only [w', Word.digits_code]
        exact ⟨List.replicate m x, rfl⟩
      · intro q b v hpw hpv hvw
        obtain ⟨r1, hr1⟩ := hpw
        obtain ⟨r2, hr2⟩ := hvw
        have hv : Word.digits v = Word.digits q ++ [b] := by
          rw [← hpv]
          exact Word.digits_code _
        have heq : Word.digits w ++ (r1 ++ b :: r2) =
            Word.digits w ++ List.replicate m x := by
          calc
            Word.digits w ++ (r1 ++ b :: r2)
              = (Word.digits w ++ r1) ++ [b] ++ r2 := by simp [List.append_assoc]
            _ = Word.digits q ++ [b] ++ r2 := by rw [hr1]
            _ = Word.digits v ++ r2 := by rw [hv]
            _ = Word.digits w' := hr2
            _ = Word.digits w ++ List.replicate m x := Word.digits_code _
        have hmem : b ∈ List.replicate m x := by
          rw [← List.append_cancel_left heq]
          exact List.mem_append_right r1 List.mem_cons_self
        exact List.eq_of_mem_replicate hmem
    · intro i hi
      have hlt' : i < (Word.digits w).length + m := by
        simpa [w', len_tapeNat] using (below_iff ..).mp hi
      by_cases hlt : i < (Word.digits w).length
      · left
        have hltu : i < (Word.digits u).length := hwl ▸ hlt
        refine ⟨(below_iff ..).mpr (by simpa [len_tapeNat] using hlt), ?_, ?_⟩
        · change Word.get w' i = Word.get w i
          simp only [w', Word.get, Word.digits_code, List.getElem?_append_left hlt]
        · change Word.get u' i = Word.get u i
          simp only [u', Word.get, Word.digits_code, List.getElem?_append_left hltu]
      · right
        have hge : (Word.digits w).length ≤ i := Nat.le_of_not_lt hlt
        have hgeu : (Word.digits u).length ≤ i := hwl ▸ hge
        have hjm : i - (Word.digits w).length < m := Nat.sub_lt_left_of_lt_add hge hlt'
        have hjmu : i - (Word.digits u).length < m := hwl ▸ hjm
        constructor
        · change Word.get w' i = x
          simp only [w', Word.get, Word.digits_code, List.getElem?_append_right hge,
            List.getElem?_replicate, if_pos hjm, Option.getD_some]
        · change Word.get u' i = g
          simp only [u', Word.get, Word.digits_code, List.getElem?_append_right hgeu,
            List.getElem?_replicate, if_pos hjmu, Option.getD_some]
    · have ha : Word.word (sharpGround.node (succ (succ d)) ((gearNat h).bar d) g) =
          (((d + 2, barCode h d) : Word.Point) :: Word.word g) := by
        change Word.word (encode ((((d : ℕ) + 2, barCode h d) : Word.Point) :: Word.word g)) = _
        exact Word.word_code _
      change encode (stripText h d (Word.digits u')) =
        encode (Word.word (encode (stripText h d (Word.digits u))) ++ Word.word z)
      rw [Word.word_code, hm, ha, ← stripText_replicate h d g m]
      simp only [u', stripText, Word.digits_code, List.flatMap_append]

/-- Uniform arithmetic guard certifying `Batch` for effective forest, gear,
and tape families matching `sharpGround`, `gearNat h`, and `TR0.Order.tapeNat`. -/
theorem batchGuard {h : Nat} {D : Uniform.Algebra} {J : Gear.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (j : Gear.Effective J)
    (t : TR0.Order.Effective T) (hD : D fullModel = sharpGround)
    (hJ : J fullModel = gearNat h) (hT : T fullModel = TR0.Order.tapeNat) :
    Guard (fun M => Batch (D M) (J M) (T M)) := by
  have b : Batch (D fullModel) (J fullModel) (T fullModel) := by
    rw [hD, hJ, hT]
    exact batchNat h
  have b0 := Guard.ofTrue (fun M => @Batch.mk M (D M) (J M) (T M))
  have b1 := b0.use (by gear_numeric e j t) b.unit
  have b2 := b1.use (by gear_numeric e j t) b.assoc
  have b3 := b2.use (by
    dsimp only [BMSBounds.Forest.Copies, TR0.Order.Times, len]
    gear_numeric e j t) b.repeatZ
  exact b3

/-- Replicates an `F`-related pair `(x, g)` across a `Copies` repetition of its
barred node, extending the packet along `TR0.Order.Times` and appending `z` to
its strip. -/
theorem Packet.replicate {D : Ops M} {J : Gear M} {t : TR0.Order.Tape M}
    {F : RelativeChains.Graph M} {d w u x g z : Num M}
    (bat : Batch D J t) (hw : Packet D t F w u) (hfg : F x g)
    (hz : Copies D (D.node (succ (succ d)) (J.bar d) g) z) :
    ∃ w' u', TR0.Order.Times t w x w' ∧ Packet D t F w' u' ∧
      J.strip d u' = D.join (J.strip d u) z := by
  obtain ⟨w', u', htimes, hlen, hat, hstrip⟩ := bat.repeatZ d w u x g z hw.1 hz
  refine ⟨w', u', htimes, ⟨hlen, fun i hi => ?_⟩, hstrip⟩
  rcases hat i hi with ⟨hiw, hw', hu'⟩ | ⟨hw', hu'⟩
  · rw [hw', hu']
    exact hw.2 i hiw
  · rw [hw', hu']
    exact hfg

end TR0.LowerBound
