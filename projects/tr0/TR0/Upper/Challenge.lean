import TR0.Upper.Pool

/-!
# Challenge-set genericity and numeric register closure for TR₀ upper bounds

- `InChallenge r i p`: register `i` encodes an ordinal via `r` at or above `rank p.F.s.A`.
- `challenge_generic`: for any surjection `r : Nat → Ordinal.{0}` covering all ordinals
  below `rank (TR0.Five.cut k)`, generically there is a `.seed` register, some register in
  the challenge, and every register in the challenge has a register encoding a strictly
  smaller ordinal still in the challenge.
- `challenge_generic_wellOrder`: specialization to `Ordinal.typein R` for any well-order
  `R` on `Nat` with `rank (TR0.Five.cut k) ≤ Ordinal.type R`.
- `num_function`: for any fixed arity `m`, function `v : (Fin m → Nat) → Nat`, and input
  addresses `ix : Fin m → Nat`, generically some register stores `v` applied to the
  numeric slots at `ix`.
- `num_family`: countable simultaneous version of `num_function` via `Generic.forall'`.
-/

set_option autoImplicit false

open Z2BMS.Matrix

namespace TR0.Upper.Pool

/-- Membership of register `i`'s numeric code under `r` in the challenge at `p`. -/
def InChallenge {Tag : Type} {k : Nat} (r : Nat → Ordinal.{0}) (i : Nat) (p : Pool Tag k) :
    Prop :=
  rank p.F.s.A ≤ r (p.reg i).num

/-- If `r : Nat → Ordinal.{0}` covers every ordinal strictly below `rank (TR0.Five.cut k)`,
then generically there is a `.seed` register, a register in `InChallenge r`, and every
register in `InChallenge r` admits another register in `InChallenge r` with a strictly
smaller `r`-value. -/
theorem challenge_generic {Tag : Type} {k : Nat} (r : Nat → Ordinal.{0})
    (hsurj : ∀ α : Ordinal.{0}, α < rank (TR0.Five.cut k) → ∃ y : Nat, r y = α) :
    (basis Tag k).Generic (fun L =>
      (∃ a, L (fun p => (p.reg a).name = .seed)) ∧
      (∃ i, L (InChallenge r i)) ∧
      ∀ i, L (InChallenge r i) →
        ∃ j, L (InChallenge r j) ∧ L (fun p => r (p.reg j).num < r (p.reg i).num)) := by
  have hinit :
      (basis Tag k).Generic (fun L =>
        L (fun _ => True) →
          ∃ a, 0 ≤ a ∧ L (fun p => (p.reg a).name = .seed ∧ InChallenge r a p)) := by
    refine demand_one (fun _ => True)
      (fun a p => (p.reg a).name = .seed ∧ InChallenge r a p) 0 0 ?_
    intro p a _ _ _
    obtain ⟨y, hy⟩ := hsurj (rank p.F.s.A) p.below
    have ha : 0 < p.F.s.a := lt_of_le_of_lt (Nat.zero_le p.F.w) p.F.hi.lt
    refine ⟨p.F, id, ⟨y, 0, .seed⟩, Move.id p.F, by omega,
      ⟨ha, Z2BMS.Model.Name.before_seed p.F.s.a⟩, ?_⟩
    intro q g hmove _ hreg
    refine ⟨by simp [hreg], ?_⟩
    show rank q.F.s.A ≤ r (q.reg a).num
    rw [hreg, Z2BMS.Model.Cell.rename_num, hy]
    exact hmove.file.le
  have hstep :
      (basis Tag k).Generic (fun L =>
        ∀ i : Nat, L (InChallenge r i) →
          ∃ j, i + 1 ≤ j ∧
            L (fun p => InChallenge r j p ∧ r (p.reg j).num < r (p.reg i).num)) := by
    refine SSO.Forcing.Generic.forall' fun i => ?_
    refine demand_one (InChallenge r i)
      (fun j p => InChallenge r j p ∧ r (p.reg j).num < r (p.reg i).num) (i + 1) 1 ?_
    intro p j hcost hpre hbound
    obtain ⟨G, _, _, hmove, hGsz, hGrank, _, _, _, _, _, _, _⟩ :=
      high_refresh p.F (by omega) 0
    have hGbelow : rank G.s.A < rank (TR0.Five.cut k) := lt_trans hGrank p.below
    obtain ⟨y, hy⟩ := hsurj (rank G.s.A) hGbelow
    have ha : 0 < G.s.a := lt_of_le_of_lt (Nat.zero_le G.w) G.hi.lt
    refine ⟨G, id, ⟨y, 0, .seed⟩, hmove, by omega,
      ⟨ha, Z2BMS.Model.Name.before_seed G.s.a⟩, ?_⟩
    intro q g hGq hagree hreg
    have hi_num : (q.reg i).num = (p.reg i).num := by
      rw [hagree i (by omega), Z2BMS.Model.Cell.rename_num]
    have hj_num : (q.reg j).num = y := by
      rw [hreg, Z2BMS.Model.Cell.rename_num]
    refine ⟨?_, ?_⟩
    · show rank q.F.s.A ≤ r (q.reg j).num
      rw [hj_num, hy]
      exact hGq.file.le
    · rw [hj_num, hy, hi_num]
      exact lt_of_lt_of_le hGrank hpre
  exact (SSO.Forcing.Generic.both hinit hstep).imp fun L ⟨h1, h2⟩ => by
    obtain ⟨a, _, ha⟩ := h1 L.full
    have ⟨hseed, hmem⟩ := (SSO.Limit.and).mp ha
    refine ⟨⟨a, hseed⟩, ⟨a, hmem⟩, fun i hi => ?_⟩
    obtain ⟨j, _, hj⟩ := h2 i hi
    exact ⟨j, (SSO.Limit.and).mp hj⟩

/-- Specialization of `challenge_generic` to `Ordinal.typein R` for any well-order `R`
on `Nat` whose order type is at least `rank (TR0.Five.cut k)`. -/
theorem challenge_generic_wellOrder {Tag : Type} {k : Nat}
    (R : Nat → Nat → Prop) [IsWellOrder Nat R]
    (hR : rank (TR0.Five.cut k) ≤ Ordinal.type R) :
    (basis Tag k).Generic (fun L =>
      (∃ a, L (fun p => (p.reg a).name = .seed)) ∧
      (∃ i, L (InChallenge (Ordinal.typein R) i)) ∧
      ∀ i, L (InChallenge (Ordinal.typein R) i) →
        ∃ j, L (InChallenge (Ordinal.typein R) j) ∧
          L (fun p => R (p.reg j).num (p.reg i).num)) := by
  have hsurj : ∀ α : Ordinal.{0}, α < rank (TR0.Five.cut k) →
      ∃ y : Nat, Ordinal.typein R y = α := by
    intro α hα
    exact Ordinal.typein_surj R (lt_of_lt_of_le hα hR)
  exact (challenge_generic (Ordinal.typein R) hsurj).imp fun L ⟨hseed, hmem, hdec⟩ =>
    ⟨hseed, hmem, fun i hi => by
      obtain ⟨j, hj, hlt⟩ := hdec i hi
      exact ⟨j, hj, L.imp hlt fun p hp => (Ordinal.typein_lt_typein R).mp hp⟩⟩

/-- For any fixed arity `m`, function `v : (Fin m → Nat) → Nat`, and input register
addresses `ix : Fin m → Nat`, generically some register stores `v` applied to the
numeric slots at `ix`. -/
theorem num_function {Tag : Type} {k m : Nat}
    (v : (Fin m → Nat) → Nat) (ix : Fin m → Nat) :
    (basis Tag k).Generic (fun L =>
      ∃ j, L (fun p => (p.reg j).num = v (fun i => (p.reg (ix i)).num))) := by
  let bound : Nat := Finset.univ.sup ix + 1
  have hix : ∀ i : Fin m, ix i < bound := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := ix) (Finset.mem_univ i))
  have hgen :
      (basis Tag k).Generic (fun L =>
        L (fun _ => True) →
          ∃ j, bound ≤ j ∧
            L (fun p => (p.reg j).num = v (fun i => (p.reg (ix i)).num))) := by
    refine demand_one (fun _ => True)
      (fun j p => (p.reg j).num = v (fun i => (p.reg (ix i)).num)) bound 0 ?_
    intro p j _ _ hbound
    have ha : 0 < p.F.s.a := lt_of_le_of_lt (Nat.zero_le p.F.w) p.F.hi.lt
    let val : Nat := v (fun i => (p.reg (ix i)).num)
    refine ⟨p.F, id, ⟨val, 0, .seed⟩, Move.id p.F, by omega,
      ⟨ha, Z2BMS.Model.Name.before_seed p.F.s.a⟩, ?_⟩
    intro q g _ hagree hreg
    rw [hreg, Z2BMS.Model.Cell.rename_num]
    refine congrArg v (funext fun i => ?_)
    rw [hagree (ix i) (lt_of_lt_of_le (hix i) hbound), Z2BMS.Model.Cell.rename_num]
  exact hgen.imp fun L h => by
    obtain ⟨j, _, hj⟩ := h L.full
    exact ⟨j, hj⟩

/-- Countable simultaneous version of `num_function`: for any countably indexed family
of arities, functions, and input register addresses, generically each member is
separately realized by some register. -/
theorem num_family {Tag : Type} {k : Nat} {I : Type} [Countable I]
    (m : I → Nat) (v : ∀ idx : I, (Fin (m idx) → Nat) → Nat)
    (ix : ∀ idx : I, Fin (m idx) → Nat) :
    (basis Tag k).Generic (fun L =>
      ∀ idx, ∃ j, L (fun p => (p.reg j).num = v idx (fun i => (p.reg (ix idx i)).num))) :=
  SSO.Forcing.Generic.forall' fun idx => num_function (v idx) (ix idx)

end TR0.Upper.Pool
