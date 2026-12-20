import TR0.Higher.Boolean

/-!
Set and number quantifier closure on `Indexed` queries over `Rich (bits X) A`
domains: negated existential set/number quantifiers at depth `k + 1`
(`noSet`, `noNum`), and positive existential/universal set/number quantifiers
at depth `k + 2` (`exSet`, `allSet`, `exNum`, `allNum`).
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

private theorem fst_fst_part (hm : Theory.Models M (BMSBounds.theory n))
    (x y z : Bits M) :
    part (part (mix (mix x y) z) (zero M)) (zero M) = x := by
  change fst (fst (mix (mix x y) z)) = x
  rw [fst_mix hm, fst_mix hm]

private def setOk : Matrix M :=
  fun _ p v => v = mix (mix (mix p (snd v)) p) (snd v)

private theorem setOkAr {X : Bits M} : ArithmeticMatrix X setOk := by
  intro C _ _ _ _ _ hp hv
  have hs := hv.part (Tm.number C 1)
  exact hv.eq (mixAr (mixAr (mixAr hp hs) hp) hs)

private def setBan (k : Nat) (d : Num M) : FilterTest M :=
  fun b _ _ lvl j i e => lvl = number M k ∧ j = zero M ∧ i = zero M ∧ e = pair d b

private theorem setBanAr {X : Bits M} (k : Nat) {d : Num M} (hd : Denoted d) :
    ArithmeticFilter X (setBan k d) := by
  intro C _ _ _ _ _ _ _ _ hb _ _ hl hj hi he
  exact (Ar.eq hl (Tm.number C k)).and
    ((Ar.eq hj (Tm.zero C)).and ((Ar.eq hi (Tm.zero C)).and (Ar.eq he (Tm.pair (hd C) hb))))

private def point (i : Num M) : Bits M := fun j => j = i

private def numOk : Matrix M :=
  fun _ p v => ∃ i, v = mix (mix p p) (point i)

private theorem numOkAr {X : Bits M} : ArithmeticMatrix X numOk := by
  intro C _ _ _ _ _ hp hv
  exact Ar.ex (hv.wk.eq (mixAr (mixAr hp.wk hp.wk) (Ar.eq (Tm.last C.more) (Tm.last C).wk)))

private def numBan (k : Nat) (d : Num M) : FilterTest M :=
  fun b _ v lvl j i e =>
    lvl = number M k ∧ j = zero M ∧ i = zero M ∧ ∃ t, snd v t ∧ e = pair d (pair b t)

private theorem numBanAr {X : Bits M} (k : Nat) {d : Num M} (hd : Denoted d) :
    ArithmeticFilter X (numBan k d) := by
  intro C _ _ _ _ _ _ _ _ hb _ hv hl hj hi he
  refine (Ar.eq hl (Tm.number C k)).and <|
    (Ar.eq hj (Tm.zero C)).and <|
      (Ar.eq hi (Tm.zero C)).and <|
        Ar.ex ?_
  exact ((hv.wk.part (Tm.number C.more 1)).atTm (Tm.last C)).and
    (Ar.eq he.wk (Tm.pair (hd C.more) (Tm.pair hb.wk (Tm.last C))))

theorem Indexed.noSet (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k : Nat} {Q : Query M} (u : Indexed X k Q) :
    Indexed X (k + 1) (fun A b p => ∃ Y, A Y ∧ ¬ Q A b (mix p Y)) := by
  obtain ⟨d, hd, hu⟩ := u
  obtain ⟨d', hd', spec⟩ := probe_universal hm (X := X) (k + 1) setOk (setBan k d)
    setOkAr (setBanAr k hd)
  refine ⟨d', hd', fun A r b p ap => (spec A r b p ap).trans ?_⟩
  have hk : below (number M k) (number M (k + 1)) := below_number_of_lt hm (Nat.lt_succ_self k)
  constructor
  · rintro ⟨v, av, hok, hban⟩
    let Y := snd v
    have aY : A Y := r.project hm av (number M 1)
    have hprobe := hban (number M k) hk (zero M) (zero M) (pair d b) ⟨rfl, rfl, rfl, rfl⟩
    have hv : v = mix (mix (mix p Y) p) Y := hok
    rw [hv, fst_fst_part hm] at hprobe
    rw [restrict hm (by omega) hk, hu A r b (mix p Y) (r.join ap aY)] at hprobe
    exact ⟨Y, aY, hprobe⟩
  · rintro ⟨Y, aY, hnq⟩
    let v := mix (mix (mix p Y) p) Y
    have av : A v := r.join (r.join (r.join ap aY) ap) aY
    have hok : setOk b p v := by
      show v = mix (mix (mix p (snd v)) p) (snd v)
      rw [snd_mix hm]
    refine ⟨v, av, hok, ?_⟩
    rintro lvl _ j i e ⟨rfl, rfl, rfl, rfl⟩
    rw [fst_fst_part hm, restrict hm (by omega) hk, hu A r b (mix p Y) (r.join ap aY)]
    exact hnq

theorem Indexed.exSet (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k : Nat} {Q : Query M} (u : Indexed X k Q) :
    Indexed X (k + 2) (fun A b p => ∃ Y, A Y ∧ Q A b (mix p Y)) :=
  ((u.neg hm).noSet hm).congr fun _ _ _ _ _ =>
    exists_congr fun _ => and_congr_right fun _ => not_not

theorem Indexed.allSet (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k : Nat} {Q : Query M} (u : Indexed X k Q) :
    Indexed X (k + 2) (fun A b p => ∀ Y, A Y → Q A b (mix p Y)) :=
  ((u.noSet hm).neg hm).congr fun _ _ _ _ _ =>
    ⟨fun h Y aY => Classical.not_not.mp fun nq => h ⟨Y, aY, nq⟩,
     fun h ⟨Y, aY, nq⟩ => nq (h Y aY)⟩

theorem Indexed.noNum (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k : Nat} {Q : Query M} (u : Indexed X k Q) :
    Indexed X (k + 1) (fun A b p => ∃ i, ¬ Q A (pair b i) p) := by
  obtain ⟨d, hd, hu⟩ := u
  obtain ⟨d', hd', spec⟩ := probe_universal hm (X := X) (k + 1) numOk (numBan k d)
    numOkAr (numBanAr k hd)
  refine ⟨d', hd', fun A r b p ap => (spec A r b p ap).trans ?_⟩
  have hk : below (number M k) (number M (k + 1)) := below_number_of_lt hm (Nat.lt_succ_self k)
  constructor
  · rintro ⟨v, _, ⟨i, rfl⟩, hban⟩
    have hmem : snd (mix (mix p p) (point i)) i := by
      rw [snd_mix hm]
      rfl
    have hprobe := hban (number M k) hk (zero M) (zero M) (pair d (pair b i))
      ⟨rfl, rfl, rfl, i, hmem, rfl⟩
    rw [fst_fst_part hm, restrict hm (by omega) hk, hu A r (pair b i) p ap] at hprobe
    exact ⟨i, hprobe⟩
  · rintro ⟨i, hnq⟩
    obtain ⟨z, az, hz⟩ := r.single hm i
    have zEq : z = point i := funext fun j => propext (hz j)
    have aPt : A (point i) := zEq ▸ az
    let v := mix (mix p p) (point i)
    have av : A v := r.join (r.join ap ap) aPt
    refine ⟨v, av, ⟨i, rfl⟩, ?_⟩
    rintro lvl _ j i' e ⟨rfl, rfl, rfl, t, hvt, rfl⟩
    have hti : t = i := by
      rw [snd_mix hm] at hvt
      exact hvt
    subst hti
    rw [fst_fst_part hm, restrict hm (by omega) hk, hu A r (pair b t) p ap]
    exact hnq

theorem Indexed.exNum (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k : Nat} {Q : Query M} (u : Indexed X k Q) :
    Indexed X (k + 2) (fun A b p => ∃ i, Q A (pair b i) p) :=
  ((u.neg hm).noNum hm).congr fun _ _ _ _ _ =>
    exists_congr fun _ => not_not

theorem Indexed.allNum (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M}
    {k : Nat} {Q : Query M} (u : Indexed X k Q) :
    Indexed X (k + 2) (fun A b p => ∀ i, Q A (pair b i) p) :=
  ((u.noNum hm).neg hm).congr fun _ _ _ _ _ =>
    ⟨fun h i => Classical.not_not.mp fun nq => h ⟨i, nq⟩,
     fun h ⟨i, nq⟩ => nq (h i)⟩

end TR0.Higher
