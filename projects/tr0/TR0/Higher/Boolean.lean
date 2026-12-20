import TR0.Higher.Index

/-!
Boolean closure operations on `Indexed` queries over `Rich (bits X) A` domains:
pointwise congruence, arithmetic matrix existential queries at level `0`,
negation (`neg`), joint denial (`nor`), and conjunction (`both`).
-/

namespace TR0.Higher
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num Real pair zero below)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part Matrix FilterTest ArithmeticMatrix ArithmeticFilter)
open ColumnDescent.Context (Tm Ar)
open RelativeChains (Domain)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

private theorem below_number_of_lt (hm : Theory.Models M (BMSBounds.theory n))
    {a b : Nat} (lt : a < b) : below (number M a) (number M b) :=
  (FiniteLabels.below_number hm (number M a) b).mpr ⟨⟨a, lt⟩, rfl⟩

private def dupOk : Matrix M := fun _ p v => v = mix (mix p p) p

private theorem dupOkAr {X : Bits M} : ArithmeticMatrix X dupOk := by
  intro _ _ _ _ _ _ hp hv
  exact hv.eq (mixAr (mixAr hp hp) hp)

private theorem dup_part (hm : Theory.Models M (BMSBounds.theory n)) (p : Bits M) :
    part (part (mix (mix p p) p) (zero M)) (zero M) = p := by
  change fst (fst (mix (mix p p) p)) = p
  rw [fst_mix hm, fst_mix hm]

private theorem dup_iff {A : Domain M} {b : Num M} {p : Bits M} {P : Bits M → Prop}
    (hv : A (mix (mix p p) p)) :
    (∃ v, A v ∧ dupOk b p v ∧ P v) ↔ P (mix (mix p p) p) :=
  ⟨fun ⟨_, _, eq, h⟩ => eq ▸ h, fun h => ⟨_, hv, rfl, h⟩⟩

private def banAt (k : Nat) (d : Num M) : FilterTest M :=
  fun b _ _ lvl j i e => lvl = number M k ∧ j = zero M ∧ i = zero M ∧ e = pair d b

private theorem banAtAr {X : Bits M} (k : Nat) {d : Num M} (hd : Denoted d) :
    ArithmeticFilter X (banAt k d) := by
  intro C _ _ _ _ _ _ _ _ hb _ _ hl hj hi he
  exact (Ar.eq hl (Tm.number C k)).and
    ((Ar.eq hj (Tm.zero C)).and ((Ar.eq hi (Tm.zero C)).and (Ar.eq he (Tm.pair (hd C) hb))))

private theorem forall_banAt_iff (hm : Theory.Models M (BMSBounds.theory n))
    {X : Real M} {k m : Nat} {Q : Query M} {d : Num M}
    (spec : ∀ A, Rich (bits X) A → ∀ b p, A p →
      (probe (bits X) A (k + 1) (number M k) (pair d b) p ↔ Q A b p))
    (le : k ≤ m) {A : Domain M} (r : Rich (bits X) A) {b : Num M} {p : Bits M} (ap : A p) :
    (∀ lvl, below lvl (number M (m + 1)) → ∀ j i e,
      banAt k d b p (mix (mix p p) p) lvl j i e →
        ¬ probe (bits X) A (m + 2) lvl e (part (part (mix (mix p p) p) j) i)) ↔
      ¬ Q A b p := by
  have hpart := dup_part hm p
  have hk : below (number M k) (number M (k + 1)) := below_number_of_lt hm (Nat.lt_succ_self k)
  have hprobe : probe (bits X) A (m + 2) (number M k) (pair d b) p ↔ Q A b p :=
    (restrict hm (by omega) hk).trans (spec A r b p ap)
  constructor
  · intro h
    have h' := h (number M k) (below_number_of_lt hm (Nat.lt_succ_of_le le))
      (zero M) (zero M) (pair d b) ⟨rfl, rfl, rfl, rfl⟩
    rw [hpart, hprobe] at h'
    exact h'
  · rintro hq lvl _ j i e ⟨rfl, rfl, rfl, rfl⟩
    rw [hpart, hprobe]
    exact hq

theorem Indexed.congr {X : Real M} {k : Nat} {Q R : Query M}
    (u : Indexed X k Q)
    (h : ∀ A, Rich (bits X) A → ∀ b p, A p → (Q A b p ↔ R A b p)) :
    Indexed X k R := by
  obtain ⟨d, hd, hu⟩ := u
  exact ⟨d, hd, fun A r b p ap => (hu A r b p ap).trans (h A r b p ap)⟩

theorem Indexed.matrix (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {F : Matrix M} (ar : ArithmeticMatrix (bits X) F) :
    Indexed X 0 (fun A b p => ∃ v, A v ∧ F b p v) := by
  obtain ⟨d, hd, spec⟩ := probe_universal hm (X := X) 0 F (fun _ _ _ _ _ _ _ => False)
    ar (fun _ _ _ _ _ _ _ _ => Ar.false _)
  refine ⟨d, hd, fun A r b p ap => (spec A r b p ap).trans ?_⟩
  exact exists_congr fun _ => and_congr_right fun _ =>
    and_iff_left fun _ _ _ _ _ h => h.elim

theorem Indexed.neg (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k : Nat} {Q : Query M} (u : Indexed X k Q) :
    Indexed X (k + 1) (fun A b p => ¬ Q A b p) := by
  obtain ⟨d, hd, hu⟩ := u
  obtain ⟨d', hd', spec⟩ := probe_universal hm (X := X) (k + 1) dupOk (banAt k d)
    dupOkAr (banAtAr k hd)
  refine ⟨d', hd', fun A r b p ap => ?_⟩
  exact (spec A r b p ap).trans <|
    (dup_iff (r.join (r.join ap ap) ap)).trans <|
    forall_banAt_iff hm hu (Nat.le_refl k) r ap

theorem Indexed.nor (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k l : Nat} {Q R : Query M} (u : Indexed X k Q) (v : Indexed X l R) :
    Indexed X (max k l + 1) (fun A b p => ¬ Q A b p ∧ ¬ R A b p) := by
  obtain ⟨d₁, hd₁, hu⟩ := u
  obtain ⟨d₂, hd₂, hv⟩ := v
  let m := max k l
  let ban : FilterTest M := fun b p w lvl j i e =>
    banAt k d₁ b p w lvl j i e ∨ banAt l d₂ b p w lvl j i e
  have hban : ArithmeticFilter (bits X) ban :=
    fun hX hb hp hw hl hj hi he =>
      (banAtAr k hd₁ hX hb hp hw hl hj hi he).or (banAtAr l hd₂ hX hb hp hw hl hj hi he)
  obtain ⟨d', hd', spec⟩ := probe_universal hm (X := X) (m + 1) dupOk ban dupOkAr hban
  refine ⟨d', hd', fun A r b p ap => ?_⟩
  refine (spec A r b p ap).trans <| (dup_iff (r.join (r.join ap ap) ap)).trans ?_
  have split :
      (∀ lvl, below lvl (number M (m + 1)) → ∀ j i e,
        ban b p (mix (mix p p) p) lvl j i e →
          ¬ probe (bits X) A (m + 2) lvl e (part (part (mix (mix p p) p) j) i)) ↔
      (∀ lvl, below lvl (number M (m + 1)) → ∀ j i e,
        banAt k d₁ b p (mix (mix p p) p) lvl j i e →
          ¬ probe (bits X) A (m + 2) lvl e (part (part (mix (mix p p) p) j) i)) ∧
      (∀ lvl, below lvl (number M (m + 1)) → ∀ j i e,
        banAt l d₂ b p (mix (mix p p) p) lvl j i e →
          ¬ probe (bits X) A (m + 2) lvl e (part (part (mix (mix p p) p) j) i)) :=
    ⟨fun h => ⟨fun lvl hl j i e hb => h lvl hl j i e (.inl hb),
               fun lvl hl j i e hb => h lvl hl j i e (.inr hb)⟩,
     fun ⟨h₁, h₂⟩ lvl hl j i e hb =>
       hb.elim (h₁ lvl hl j i e) (h₂ lvl hl j i e)⟩
  exact split.trans (and_congr
    (forall_banAt_iff hm hu (Nat.le_max_left k l) r ap)
    (forall_banAt_iff hm hv (Nat.le_max_right k l) r ap))

theorem Indexed.both (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k l : Nat} {Q R : Query M} (u : Indexed X k Q) (v : Indexed X l R) :
    Indexed X (max k l + 2) (fun A b p => Q A b p ∧ R A b p) := by
  have h := ((u.neg hm).nor hm (v.neg hm)).congr fun _ _ _ _ _ => and_congr not_not not_not
  have eq : max (k + 1) (l + 1) + 1 = max k l + 2 := by omega
  exact eq ▸ h

end TR0.Higher
