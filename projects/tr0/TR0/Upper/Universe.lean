import TR0.Upper.Challenge
import TR0.Upper.Interpret
import Z2BM4.Converse.DiagramColumns

/-!
# Two-sorted limit structure for TR₀ upper bounds

Constructs an actual two-sorted `Item1SchemaChallenge.sig`-structure from a valuation
`E : Eval Tag` and an ultrafilter `L : SSO.Limit (Pool Tag k)` satisfying numeric
register closure `Closed L`.

- `val p i`: numeric slot `(p.reg i).num` at register address `i`.
- `Num L`, `num L i`: quotient of `Nat` addresses by `L`-equality of `val`, with
  `num_eq` and `num_surjective`.
- `read E L x`, `Real E L`, `real E L x`: predicates on `Num L` realized by registers,
  with `read_num`, `real_surjective`, and `real_eq`.
- `Closed L`, `closed_generic`: closure of register values under `0`, `succ`, `+`, `*`,
  shown generic over `Pool.basis Tag k` via `Pool.num_function` and `Generic.forall'`.
- `model E L cl`: `Structure.{0,0,0,0} Item1SchemaChallenge.sig` on `Num L` and `Real E L`,
  using least realized representatives lifted to the quotient, with exact membership and
  operation characterization lemmas and `model_extensionality`.
-/

set_option autoImplicit false

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns

namespace TR0.Upper.Universe

/-- Numeric value stored in register `i` of pool state `p`. -/
def val {Tag : Type} {k : Nat} (p : Pool Tag k) (i : Nat) : Nat :=
  (p.reg i).num

/-- Equivalence relation on register addresses induced by `L`-equality of `val`. -/
def numSetoid {Tag : Type} {k : Nat} (L : SSO.Limit (Pool Tag k)) : Setoid Nat where
  r i j := L (fun p => val p i = val p j)
  iseqv :=
    { refl := fun _ => SSO.Limit.all fun _ => rfl
      symm := fun h => L.imp h fun _ hp => hp.symm
      trans := fun h1 h2 => SSO.Limit.elim h1 h2 fun _ hp1 hp2 => hp1.trans hp2 }

/-- Number sort of the limit structure: quotient of register addresses by `numSetoid L`. -/
def Num {Tag : Type} {k : Nat} (L : SSO.Limit (Pool Tag k)) : Type :=
  Quotient (numSetoid L)

/-- Quotient map sending a register address to its element of `Num L`. -/
def num {Tag : Type} {k : Nat} (L : SSO.Limit (Pool Tag k)) (i : Nat) : Num L :=
  Quotient.mk (numSetoid L) i

/-- Equality in `Num L` is `L`-equality of the stored numeric values. -/
@[simp] theorem num_eq {Tag : Type} {k : Nat} (L : SSO.Limit (Pool Tag k)) (i j : Nat) :
    num L i = num L j ↔ L (fun p => val p i = val p j) :=
  Quotient.eq (r := numSetoid L)

/-- Every element of `Num L` is represented by some register address. -/
theorem num_surjective {Tag : Type} {k : Nat} (L : SSO.Limit (Pool Tag k)) :
    Function.Surjective (num L) :=
  Quotient.exists_rep

/-- Predicate on `Num L` read off register `x` via `E` and `L`. -/
def read {Tag : Type} {k : Nat} (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (x : Nat) :
    Num L → Prop :=
  Quotient.lift
    (fun i => L (fun p => E p.F.s (p.reg x).name (val p i)))
    (fun _ _ hij => propext <| SSO.Limit.congr <|
      L.imp hij fun _ hp => by rw [hp])

/-- Unfolding `read` on a quotient representative `num L i`. -/
@[simp] theorem read_num {Tag : Type} {k : Nat} (E : Eval Tag) (L : SSO.Limit (Pool Tag k))
    (x i : Nat) :
    read E L x (num L i) ↔ L (fun p => E p.F.s (p.reg x).name (val p i)) :=
  Iff.rfl

/-- Set sort of the limit structure: predicates on `Num L` in the range of `read E L`. -/
def Real {Tag : Type} {k : Nat} (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) : Type :=
  { P : Num L → Prop // P ∈ Set.range (read E L) }

/-- Map sending a register address to its realized set in `Real E L`. -/
def real {Tag : Type} {k : Nat} (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (x : Nat) :
    Real E L :=
  ⟨read E L x, x, rfl⟩

/-- Every element of `Real E L` is represented by some register address. -/
theorem real_surjective {Tag : Type} {k : Nat} (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) :
    Function.Surjective (real E L) := by
  rintro ⟨P, x, rfl⟩
  exact ⟨x, rfl⟩

/-- Extensional equality characterization for `real E L x` and `real E L y`. -/
theorem real_eq {Tag : Type} {k : Nat} (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (x y : Nat) :
    real E L x = real E L y ↔
      ∀ i : Nat,
        L (fun p => E p.F.s (p.reg x).name (val p i)) ↔
        L (fun p => E p.F.s (p.reg y).name (val p i)) := by
  constructor
  · intro h i
    exact Iff.of_eq (congrArg (fun X : Real E L => X.1 (num L i)) h)
  · intro h
    apply Subtype.ext
    funext a
    obtain ⟨i, rfl⟩ := num_surjective L a
    exact propext (h i)

/-- Closure of register values under `0`, successor, addition, and multiplication in `L`. -/
structure Closed {Tag : Type} {k : Nat} (L : SSO.Limit (Pool Tag k)) : Prop where
  zero : ∃ j : Nat, L (fun p => val p j = 0)
  succ : ∀ i : Nat, ∃ j : Nat, L (fun p => val p j = val p i + 1)
  add : ∀ i j : Nat, ∃ r : Nat, L (fun p => val p r = val p i + val p j)
  mul : ∀ i j : Nat, ∃ r : Nat, L (fun p => val p r = val p i * val p j)

/-- Numeric register closure holds generically over `Pool.basis Tag k`. -/
theorem closed_generic {Tag : Type} {k : Nat} :
    (Pool.basis Tag k).Generic (fun L => Closed L) := by
  have hz : (Pool.basis Tag k).Generic (fun L => ∃ j : Nat, L (fun p => val p j = 0)) :=
    Pool.num_function (m := 0) (fun _ => 0) Fin.elim0
  have hs : (Pool.basis Tag k).Generic
      (fun L => ∀ i : Nat, ∃ j : Nat, L (fun p => val p j = val p i + 1)) :=
    SSO.Forcing.Generic.forall' fun i =>
      Pool.num_function (m := 1) (fun v => v ⟨0, Nat.zero_lt_one⟩ + 1) (fun _ => i)
  have ha : (Pool.basis Tag k).Generic
      (fun L => ∀ i : Nat, ∀ j : Nat,
        ∃ r : Nat, L (fun p => val p r = val p i + val p j)) :=
    SSO.Forcing.Generic.forall' fun i =>
      SSO.Forcing.Generic.forall' fun j =>
        Pool.num_function (m := 2)
          (fun v => v ⟨0, by omega⟩ + v ⟨1, by omega⟩)
          (fun | ⟨0, _⟩ => i | ⟨1, _⟩ => j)
  have hm : (Pool.basis Tag k).Generic
      (fun L => ∀ i : Nat, ∀ j : Nat,
        ∃ r : Nat, L (fun p => val p r = val p i * val p j)) :=
    SSO.Forcing.Generic.forall' fun i =>
      SSO.Forcing.Generic.forall' fun j =>
        Pool.num_function (m := 2)
          (fun v => v ⟨0, by omega⟩ * v ⟨1, by omega⟩)
          (fun | ⟨0, _⟩ => i | ⟨1, _⟩ => j)
  exact (hz.both (hs.both (ha.both hm))).imp fun _ ⟨h0, h1, h2, h3⟩ =>
    ⟨h0, h1, h2, h3⟩

section Model

open scoped Classical

private noncomputable def zeroRep {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) : Nat :=
  Nat.find cl.zero

private theorem zeroRep_spec {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) :
    L (fun p => val p (zeroRep L cl) = 0) :=
  Nat.find_spec cl.zero

private noncomputable def succRep {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i : Nat) : Nat :=
  Nat.find (cl.succ i)

private theorem succRep_spec {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i : Nat) :
    L (fun p => val p (succRep L cl i) = val p i + 1) :=
  Nat.find_spec (cl.succ i)

private noncomputable def addRep {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j : Nat) : Nat :=
  Nat.find (cl.add i j)

private theorem addRep_spec {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j : Nat) :
    L (fun p => val p (addRep L cl i j) = val p i + val p j) :=
  Nat.find_spec (cl.add i j)

private noncomputable def mulRep {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j : Nat) : Nat :=
  Nat.find (cl.mul i j)

private theorem mulRep_spec {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j : Nat) :
    L (fun p => val p (mulRep L cl i j) = val p i * val p j) :=
  Nat.find_spec (cl.mul i j)

private noncomputable def zeroOp {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) : Num L :=
  num L (zeroRep L cl)

private noncomputable def succOp {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) : Num L → Num L :=
  Quotient.lift (fun i => num L (succRep L cl i)) fun i j hij => by
    rw [num_eq]
    refine SSO.Limit.elim (succRep_spec L cl i) (L.both hij (succRep_spec L cl j)) ?_
    intro _ hs1 ⟨heq, hs2⟩
    rw [hs1, heq, ← hs2]

private noncomputable def addOp {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) : Num L → Num L → Num L :=
  Quotient.lift₂ (fun i j => num L (addRep L cl i j)) fun i1 j1 i2 j2 hi hj => by
    rw [num_eq]
    refine SSO.Limit.elim (addRep_spec L cl i1 j1)
      (L.both (L.both hi hj) (addRep_spec L cl i2 j2)) ?_
    intro _ ha1 ⟨⟨heqi, heqj⟩, ha2⟩
    rw [ha1, heqi, heqj, ← ha2]

private noncomputable def mulOp {Tag : Type} {k : Nat}
    (L : SSO.Limit (Pool Tag k)) (cl : Closed L) : Num L → Num L → Num L :=
  Quotient.lift₂ (fun i j => num L (mulRep L cl i j)) fun i1 j1 i2 j2 hi hj => by
    rw [num_eq]
    refine SSO.Limit.elim (mulRep_spec L cl i1 j1)
      (L.both (L.both hi hj) (mulRep_spec L cl i2 j2)) ?_
    intro _ hm1 ⟨⟨heqi, heqj⟩, hm2⟩
    rw [hm1, heqi, heqj, ← hm2]

/-- The two-sorted limit structure on `Num L` and `Real E L`. -/
noncomputable def model {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) :
    Structure.{0, 0, 0, 0} Item1SchemaChallenge.sig where
  Carrier
    | .num => Num L
    | .set => Real E L
  nonempty
    | .num => ⟨num L 0⟩
    | .set => ⟨real E L 0⟩
  funcInterp
    | .zero, .nil => zeroOp L cl
    | .succ, .cons x .nil => succOp L cl x
    | .add, .cons x (.cons y .nil) => addOp L cl x y
    | .mul, .cons x (.cons y .nil) => mulOp L cl x y
  relInterp
    | (), .cons x (.cons X .nil) => X.1 x

end Model

/-- Membership of an arbitrary number element in a realized set equals `read`. -/
@[simp] theorem member_real {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L)
    (a : Num L) (x : Nat) :
    Z2BM4.DiagramColumns.member (M := model E L cl) a (real E L x) ↔ read E L x a :=
  Iff.rfl

/-- Membership of `num L i` in `real E L x` is determined by `L` and `E`. -/
@[simp] theorem member_num_real {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L)
    (i x : Nat) :
    Z2BM4.DiagramColumns.member (M := model E L cl) (num L i) (real E L x) ↔
      L (fun p => E p.F.s (p.reg x).name (val p i)) :=
  Iff.rfl

/-- Zero in `model E L cl` equals `num L j` iff `L` equates `val · j` with `0`. -/
@[simp] theorem zero_eq_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (j : Nat) :
    Z2BM4.DiagramColumns.zero (model E L cl) = num L j ↔ L (fun p => val p j = 0) := by
  change zeroOp L cl = num L j ↔ L (fun p => val p j = 0)
  rw [zeroOp, num_eq]
  refine ⟨fun h => SSO.Limit.elim (zeroRep_spec L cl) h fun _ hz heq => heq.symm.trans hz,
    fun h => SSO.Limit.elim (zeroRep_spec L cl) h fun _ hz hj => hz.trans hj.symm⟩

/-- `funcInterp .zero` form of `zero_eq_num`. -/
@[simp] theorem funcInterp_zero_eq_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (j : Nat) :
    @Eq ((model E L cl).Carrier .num)
      ((model E L cl).funcInterp .zero
        (@Values.nil Item1StructuralExample.SortName (model E L cl).Carrier))
      (num L j) ↔ L (fun p => val p j = 0) :=
  zero_eq_num E L cl j

/-- Successor on `num L i` equals `num L j` iff `L` equates `val · j` with `val · i + 1`. -/
@[simp] theorem succ_num_eq_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j : Nat) :
    Z2BM4.DiagramColumns.succ (M := model E L cl) (num L i) = num L j ↔
      L (fun p => val p j = val p i + 1) := by
  change succOp L cl (num L i) = num L j ↔ L (fun p => val p j = val p i + 1)
  change num L (succRep L cl i) = num L j ↔ L (fun p => val p j = val p i + 1)
  rw [num_eq]
  refine ⟨fun h => SSO.Limit.elim (succRep_spec L cl i) h fun _ hs heq => heq.symm.trans hs,
    fun h => SSO.Limit.elim (succRep_spec L cl i) h fun _ hs hj => hs.trans hj.symm⟩

/-- `funcInterp .succ` form of `succ_num_eq_num`. -/
@[simp] theorem funcInterp_succ_eq_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j : Nat) :
    @Eq ((model E L cl).Carrier .num)
      ((model E L cl).funcInterp .succ
        (@Values.cons Item1StructuralExample.SortName (model E L cl).Carrier _ _ (num L i)
          (@Values.nil Item1StructuralExample.SortName (model E L cl).Carrier)))
      (num L j) ↔ L (fun p => val p j = val p i + 1) :=
  succ_num_eq_num E L cl i j

/-- Addition on `num L i`, `num L j` equals `num L r` iff `L` equates `val · r` with `val · i + val · j`. -/
@[simp] theorem add_num_eq_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j r : Nat) :
    @Eq ((model E L cl).Carrier .num)
      ((model E L cl).funcInterp .add
        (@Values.cons Item1StructuralExample.SortName (model E L cl).Carrier _ _ (num L i)
          (@Values.cons Item1StructuralExample.SortName (model E L cl).Carrier _ _ (num L j)
            (@Values.nil Item1StructuralExample.SortName (model E L cl).Carrier))))
      (num L r) ↔ L (fun p => val p r = val p i + val p j) := by
  change num L (addRep L cl i j) = num L r ↔ L (fun p => val p r = val p i + val p j)
  rw [num_eq]
  refine ⟨fun h => SSO.Limit.elim (addRep_spec L cl i j) h fun _ ha heq => heq.symm.trans ha,
    fun h => SSO.Limit.elim (addRep_spec L cl i j) h fun _ ha hr => ha.trans hr.symm⟩

/-- Multiplication on `num L i`, `num L j` equals `num L r` iff `L` equates `val · r` with `val · i * val · j`. -/
@[simp] theorem mul_num_eq_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j r : Nat) :
    @Eq ((model E L cl).Carrier .num)
      ((model E L cl).funcInterp .mul
        (@Values.cons Item1StructuralExample.SortName (model E L cl).Carrier _ _ (num L i)
          (@Values.cons Item1StructuralExample.SortName (model E L cl).Carrier _ _ (num L j)
            (@Values.nil Item1StructuralExample.SortName (model E L cl).Carrier))))
      (num L r) ↔ L (fun p => val p r = val p i * val p j) := by
  change num L (mulRep L cl i j) = num L r ↔ L (fun p => val p r = val p i * val p j)
  rw [num_eq]
  refine ⟨fun h => SSO.Limit.elim (mulRep_spec L cl i j) h fun _ hm heq => heq.symm.trans hm,
    fun h => SSO.Limit.elim (mulRep_spec L cl i j) h fun _ hm hr => hm.trans hr.symm⟩

/-- Existential realization lemma for zero in `model E L cl`. -/
theorem exists_zero_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) :
    ∃ j : Nat, Z2BM4.DiagramColumns.zero (model E L cl) = num L j ∧
      L (fun p => val p j = 0) :=
  let ⟨j, hj⟩ := cl.zero
  ⟨j, (zero_eq_num E L cl j).mpr hj, hj⟩

/-- Existential realization lemma for successor in `model E L cl`. -/
theorem exists_succ_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i : Nat) :
    ∃ j : Nat, Z2BM4.DiagramColumns.succ (M := model E L cl) (num L i) = num L j ∧
      L (fun p => val p j = val p i + 1) :=
  let ⟨j, hj⟩ := cl.succ i
  ⟨j, (succ_num_eq_num E L cl i j).mpr hj, hj⟩

/-- Existential realization lemma for addition in `model E L cl`. -/
theorem exists_add_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j : Nat) :
    ∃ r : Nat,
      (model E L cl).funcInterp .add (.cons (num L i) (.cons (num L j) .nil)) = num L r ∧
      L (fun p => val p r = val p i + val p j) :=
  let ⟨r, hr⟩ := cl.add i j
  ⟨r, (add_num_eq_num E L cl i j r).mpr hr, hr⟩

/-- Existential realization lemma for multiplication in `model E L cl`. -/
theorem exists_mul_num {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) (i j : Nat) :
    ∃ r : Nat,
      (model E L cl).funcInterp .mul (.cons (num L i) (.cons (num L j) .nil)) = num L r ∧
      L (fun p => val p r = val p i * val p j) :=
  let ⟨r, hr⟩ := cl.mul i j
  ⟨r, (mul_num_eq_num E L cl i j r).mpr hr, hr⟩

/-- `model E L cl` satisfies the literal `Z2.extensionality` axiom. -/
theorem model_extensionality {Tag : Type} {k : Nat}
    (E : Eval Tag) (L : SSO.Limit (Pool Tag k)) (cl : Closed L) :
    (Item1Extensionality.extensionality (F := []) Item1SchemaChallenge.language).TrueIn
      (model E L cl) := by
  intro X Y h
  exact Subtype.ext (funext fun a => propext (h a))

end TR0.Upper.Universe
