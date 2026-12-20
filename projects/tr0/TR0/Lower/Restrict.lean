import TR0.Lower.Vectors
import TR0.Lower.Boost

/-!
# Restriction and naturality interface for gear boosts

Defines the first-order structure `Restrict D J` capturing projection,
naturality, zero preservation, validity, nonemptiness, and bar/unit header
transport for a forest algebra `D` and gear `J`, proves `restrictNat` on the
standard model `(sharpGround, gearNat h)`, and certifies `restrictGuard` as a
`Uniform.Guard` for effective families matching `(sharpGround, gearNat h)`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below succ)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)
open BMSBounds.Forest.Word
open StandardCertificateTrace (below_iff)
open Encodable (encode)

/-- First-order axioms relating forest operations `D` and gear boost/header
operations `J` on a model `M`. -/
structure Restrict {M : Uniform.Model} (D : Ops M) (J : Gear M) : Prop where
  project : ∀ d m e i, D.emb d m e → below i d →
    ∃ v, D.emb i (D.idx e i) v ∧
      (∀ l, below l i → D.idx v l = D.idx e l) ∧
      ∀ f, D.move e (J.boost i d f) = J.boost (D.idx e i) m (D.move v f)
  natural : ∀ d m e, D.emb d m e →
    ∀ f, D.move e (J.boost d (succ d) f) = J.boost m (succ m) (D.move e f)
  zero : ∀ i m, J.boost i m D.nil = D.nil
  valid : ∀ i m f, below i m → D.valid i f → D.valid m (J.boost i m f)
  nonempty : ∀ i m f, f ≠ D.nil → J.boost i m f ≠ D.nil
  bar : ∀ d m e, D.emb (succ d) (succ m) e →
    ∀ f, D.move e (D.node (succ d) (J.bar d) f) = D.node (succ m) (J.bar m) (D.move e f)
  unit : ∀ d m e, D.emb (succ d) (succ m) e →
    ∀ f, D.move e (D.node (succ (succ (succ d))) (J.one d) f) =
      D.node (succ (succ (succ m))) (J.one m) (D.move e f)

private theorem emb_table_idx {d m e i : ℕ} (he : emb d m e) :
    emb i (idx e i) (table i (idx e i) (idx e)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [at_table]
    split
    · exact he.1
    · rename_i h
      have hi : i = 0 := by omega
      subst hi
      simpa using he.1
  · intro a b hab
    rw [at_table, at_table]
    by_cases ha : a < i <;> by_cases hb : b < i
    · simp only [ha, hb, ↓reduceIte]
      exact he.2.1 hab
    · simp only [ha, hb, ↓reduceIte]
      have hlt : idx e a < idx e i := he.2.1 ha
      omega
    · omega
    · simp only [ha, hb, ↓reduceIte]
      omega
  · intro r
    rw [at_table, if_neg (by omega)]
    omega

private theorem idx_project_comm {d m e i : ℕ} (he : emb d m e) (j : ℕ) :
    idx e (idx (insert i d) j) =
      idx (insert (idx e i) m) (idx (table i (idx e i) (idx e)) j) := by
  by_cases hj : j < i + 1
  · rw [idx_insert, if_pos hj, at_table]
    by_cases hji : j < i
    · rw [if_pos hji, idx_insert, if_pos (Nat.lt_trans (he.2.1 hji) (Nat.lt_succ_self _))]
    · have hjeq : j = i := by omega
      subst hjeq
      rw [if_neg hji, Nat.sub_self, Nat.add_zero, idx_insert, if_pos (Nat.lt_succ_self _)]
  · rw [idx_insert, if_neg hj, at_table, if_neg (by omega), idx_insert, if_neg (by omega)]
    have h := he.2.2 (1 + (j - (i + 1)))
    rw [← Nat.add_assoc] at h
    rw [h]
    omega

private theorem idx_natural_comm {d m e : ℕ} (he : emb d m e) (j : ℕ) :
    idx e (idx (insert d (d + 1)) j) = idx (insert m (m + 1)) (idx e j) := by
  by_cases hj : j < d + 1
  · rw [idx_insert, if_pos hj, idx_insert]
    have hle : idx e j ≤ m := by
      rw [← emb.top he]
      exact he.2.1.monotone (by omega)
    rw [if_pos (by omega)]
  · rw [idx_insert, if_neg hj, idx_insert]
    have hej : idx e j = m + (j - d) := by
      simpa only [Nat.add_sub_of_le (show d ≤ j by omega)] using he.2.2 (j - d)
    rw [hej, if_neg (by omega)]
    have h := he.2.2 (2 + (j - (d + 1)))
    rw [show d + (2 + (j - (d + 1))) = d + 1 + 1 + (j - (d + 1)) by omega] at h
    rw [h]
    omega

private theorem shift_boost_project {d m e i : ℕ} (he : emb d m e) (w : Text) :
    shift e (raiseText i d w) =
      raiseText (idx e i) m (shift (table i (idx e i) (idx e)) w) := by
  have hc : idx e ∘ idx (insert i d) =
      idx (insert (idx e i) m) ∘ idx (table i (idx e i) (idx e)) := by
    funext j
    dsimp only [Function.comp_apply]
    exact idx_project_comm he j
  simp only [shift, raiseText, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  dsimp only [Function.comp_apply, act]
  refine Prod.ext ?_ ?_
  · rw [he.2.2 (x.1 - i), at_table]
    by_cases hx : x.1 < i
    · rw [if_pos hx]
      have hlt : idx e x.1 < idx e i := he.2.1 hx
      omega
    · rw [if_neg hx]
      omega
  · simp only [rename, digits_code, List.map_map, hc]

private theorem shift_boost_natural {d m e : ℕ} (he : emb d m e) (w : Text) :
    shift e (raiseText d (d + 1) w) = raiseText m (m + 1) (shift e w) := by
  have hc : idx e ∘ idx (insert d (d + 1)) = idx (insert m (m + 1)) ∘ idx e := by
    funext j
    dsimp only [Function.comp_apply]
    exact idx_natural_comm he j
  simp only [shift, raiseText, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  dsimp only [Function.comp_apply, act]
  refine Prod.ext ?_ ?_
  · have h := he.2.2 (1 + (x.1 - d))
    rw [show d + (1 + (x.1 - d)) = d + 1 + (x.1 - d) by omega] at h
    rw [h]
    by_cases hx : x.1 < d
    · have hlt : idx e x.1 < m := by
        rw [← emb.top he]
        exact he.2.1 hx
      omega
    · have hex : idx e x.1 = m + (x.1 - d) := by
        simpa only [Nat.add_sub_of_le (show d ≤ x.1 by omega)] using he.2.2 (x.1 - d)
      rw [hex]
      omega
  · simp only [rename, digits_code, List.map_map, hc]

private theorem shift_bar {h d m e : ℕ} (he : emb (d + 1) (m + 1) e) (f : ℕ) :
    encode (shift e ((d + 1, barCode h d) :: word f)) =
      encode ((m + 1, barCode h m) :: shift e (word f)) := by
  have hbar : rename e (barCode h d) = barCode h m := by
    simp only [rename, barCode, digits_code, List.map_replicate, emb.top he]
  simp only [shift, List.map_cons, act, emb.top he, hbar]

private theorem shift_unit {h d m e : ℕ} (he : emb (d + 1) (m + 1) e) (f : ℕ) :
    encode (shift e ((d + 3, encode ((d + 1) :: List.replicate h 0)) :: word f)) =
      encode ((m + 3, encode ((m + 1) :: List.replicate h 0)) :: shift e (word f)) := by
  have hone : rename e (encode ((d + 1) :: List.replicate h 0)) =
      encode ((m + 1) :: List.replicate h 0) := by
    simp only [rename, digits_code, List.map_cons, List.map_replicate, emb.top he, he.1]
  have htop3 : idx e (d + 3) = m + 3 := he.2.2 2
  simp only [shift, List.map_cons, act, htop3, hone]

private theorem project_nat {d m e i : ℕ} (he : emb d m e) :
    ∃ v, emb i (idx e i) v ∧
      (∀ l, l < i → idx v l = idx e l) ∧
      ∀ f, encode (shift e (word (encode (raiseText i d (word f))))) =
        encode (raiseText (idx e i) m (word (encode (shift v (word f))))) := by
  refine ⟨table i (idx e i) (idx e), emb_table_idx he, ?_, ?_⟩
  · intro l hl
    rw [at_table, if_pos hl]
  · intro f
    rw [word_code, word_code]
    exact congrArg encode (shift_boost_project he (word f))

/-- Verification of `Restrict` on the standard model for every height `h`. -/
theorem restrictNat (h : Nat) : Restrict sharpGround (gearNat h) where
  project d m e i he _ := by
    obtain ⟨v, hv, hidx, hmv⟩ := project_nat (i := i) he
    exact ⟨v, hv, fun l hl => hidx l ((below_iff ..).mp hl), hmv⟩
  natural d m e he f := by
    change encode (shift e (word (encode (raiseText d (d + 1) (word f))))) =
      encode (raiseText m (m + 1) (word (encode (shift e (word f)))))
    rw [word_code, word_code]
    exact congrArg encode (shift_boost_natural he (word f))
  zero i m := by
    change encode (raiseText i m (word (encode ([] : Text)))) = encode ([] : Text)
    rw [word_code]
    rfl
  valid i m f him hf := by
    change ok m (word (encode (raiseText i m (word f))))
    rw [word_code]
    exact raiseText_valid ((below_iff ..).mp him).le hf
  nonempty i m f hne heq := by
    apply hne
    have hmap := congrArg word heq
    change word (encode (raiseText i m (word f))) = word (encode ([] : Text)) at hmap
    rw [word_code, word_code] at hmap
    have hnil : word f = [] := by
      simpa only [raiseText, List.map_eq_nil_iff] using hmap
    exact (code_word f).symm.trans (congrArg encode hnil)
  bar d m e he f := by
    change encode (shift e (word (encode ((d + 1, barCode h d) :: word f)))) =
      encode ((m + 1, barCode h m) :: word (encode (shift e (word f))))
    rw [word_code, word_code]
    exact shift_bar he f
  unit d m e he f := by
    change encode (shift e (word (encode ((d + 3, encode ((d + 1) :: List.replicate h 0)) ::
        word f)))) =
      encode ((m + 3, encode ((m + 1) :: List.replicate h 0)) ::
        word (encode (shift e (word f))))
    rw [word_code, word_code]
    exact shift_unit he f

/-- Uniform arithmetic guard certifying `Restrict` for effective forest and
gear families matching `sharpGround` and `gearNat h`. -/
theorem restrictGuard {h : Nat} {D : Uniform.Algebra} {J : Gear.Family}
    (e : Uniform.Effective D) (j : Gear.Effective J)
    (hD : D fullModel = sharpGround) (hJ : J fullModel = gearNat h) :
    Guard (fun M => Restrict (D M) (J M)) := by
  obtain ⟨T, t, _⟩ := TR0.Order.tapes
  have r : Restrict (D fullModel) (J fullModel) := by
    rw [hD, hJ]
    exact restrictNat h
  have r0 := Guard.ofTrue (fun M => @Restrict.mk M (D M) (J M))
  have r1 := r0.use (by gear_numeric e j t) r.project
  have r2 := r1.use (by gear_numeric e j t) r.natural
  have r3 := r2.use (by gear_numeric e j t) r.zero
  have r4 := r3.use (by gear_numeric e j t) r.valid
  have r5 := r4.use (by gear_numeric e j t) r.nonempty
  have r6 := r5.use (by gear_numeric e j t) r.bar
  have r7 := r6.use (by gear_numeric e j t) r.unit
  exact r7

end TR0.LowerBound
