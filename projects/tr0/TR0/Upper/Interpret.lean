import TR0.Upper.Seal
import Z2BMS.Model.Names

/-!
# Rank-recursive rule semantics for TR₀ upper bounds

- `Eval Tag`: valuation assigning a unary `Nat` predicate to each site and name.
- `Persistent`: preservation of an `Eval` under full `Carry` and `Name.rename`.
- `Rules Tag`: monotone, rank-local rule specification for `.seed` and `.app` names.
- `Rules.eval`: unique valuation defined by well-founded recursion on `Z2BMS.Matrix.rank`
  (supplying `False` outside strictly smaller sites during each step).
- `Rules.eval_seed`, `Rules.eval_app`: clean simp unfolding equations with full `R.eval`.
- `Rules.persistent`, `Rules.eval_unique`: persistence under `Carry` and uniqueness.
- `Seal.congr_below`: locality of `Seal` under pointwise equivalence below `rank s.A`.
- `challenge`, `challenge_mono`: rank-threshold challenge predicate and monotonicity.
-/

set_option autoImplicit false

open Z2BMS.Matrix

namespace TR0.Upper

/-- A site-indexed interpretation of finite-support names as `Nat` predicates. -/
abbrev Eval (Tag : Type) := Site → Z2BMS.Model.Name Tag → Nat → Prop

/-- Persistence of a valuation under full prefix `Carry` transports. -/
def Persistent {Tag : Type} (E : Eval Tag) : Prop :=
  ∀ {s t : Site} {f : Nat → Nat}, Carry s t s.a f →
    ∀ X i, E s X i → E t (X.rename f) i

/-- Monotone, rank-local rule specification for evaluating `.seed` and `.app` names. -/
structure Rules (Tag : Type) where
  seed : Site → Nat → Prop
  seed_mono : ∀ {s t : Site} {f : Nat → Nat}, Carry s t s.a f →
    ∀ i, seed s i → seed t i
  clause : Eval Tag → Site → Tag → List Nat → List Nat →
    List (Z2BMS.Model.Name Tag) → Nat → Prop
  clause_local : ∀ {E E' : Eval Tag} {s : Site} {tag : Tag} {nums keys : List Nat}
    {args : List (Z2BMS.Model.Name Tag)} {i : Nat},
    (∀ u : Site, rank u.A < rank s.A → ∀ X j, E u X j ↔ E' u X j) →
    (clause E s tag nums keys args i ↔ clause E' s tag nums keys args i)
  clause_mono : ∀ {E : Eval Tag} {s t : Site} {f : Nat → Nat}, Carry s t s.a f →
    ∀ tag nums keys args i,
      clause E s tag nums keys args i →
      clause E t tag nums (keys.map f) (args.map (Z2BMS.Model.Name.rename f)) i

private def SiteRankLt (u s : Site) : Prop :=
  rank u.A < rank s.A

private theorem siteRankLt_wf : WellFounded SiteRankLt :=
  InvImage.wf (fun s : Site => rank s.A) wellFounded_lt

open scoped Classical in
/-- Evaluate a rule system by well-founded recursion on BM4 site rank, supplying
`False` at sites not strictly below the current site rank. -/
noncomputable def Rules.eval {Tag : Type} (R : Rules Tag) : Eval Tag :=
  siteRankLt_wf.fix fun s rec X i =>
    let E : Eval Tag := fun u Y j =>
      if h : SiteRankLt u s then rec u h Y j else False
    match X with
    | .seed => R.seed s i
    | .app tag nums keys args => R.clause E s tag nums keys args i

/-- Unfolding equation for `Rules.eval` on `.seed`. -/
@[simp] theorem Rules.eval_seed {Tag : Type} (R : Rules Tag) (s : Site) (i : Nat) :
    R.eval s .seed i ↔ R.seed s i := by
  conv_lhs => rw [Rules.eval, WellFounded.fix_eq]

/-- Unfolding equation for `Rules.eval` on `.app`, stated with the full valuation `R.eval`. -/
@[simp] theorem Rules.eval_app {Tag : Type} (R : Rules Tag) (s : Site)
    (tag : Tag) (nums keys : List Nat) (args : List (Z2BMS.Model.Name Tag)) (i : Nat) :
    R.eval s (.app tag nums keys args) i ↔ R.clause R.eval s tag nums keys args i := by
  conv_lhs => rw [Rules.eval, WellFounded.fix_eq]
  exact R.clause_local fun u hu Y j => by
    have hlt : SiteRankLt u s := hu
    simp only [hlt, dite_true]
    rfl

/-- `Rules.eval` is persistent under full prefix `Carry` transports. -/
theorem Rules.persistent {Tag : Type} (R : Rules Tag) : Persistent R.eval := by
  intro s t f hc X i hX
  cases X with
  | seed =>
    rw [R.eval_seed] at hX
    rw [Z2BMS.Model.Name.rename_seed, R.eval_seed]
    exact R.seed_mono hc i hX
  | app tag nums keys args =>
    rw [R.eval_app] at hX
    rw [Z2BMS.Model.Name.rename_app, R.eval_app]
    exact R.clause_mono hc tag nums keys args i hX

/-- Uniqueness of the fixed point satisfying the `.seed` and `.app` equations of `R`. -/
theorem Rules.eval_unique {Tag : Type} (R : Rules Tag) {E : Eval Tag}
    (hseed : ∀ s i, E s .seed i ↔ R.seed s i)
    (happ : ∀ s tag nums keys args i,
      E s (.app tag nums keys args) i ↔ R.clause E s tag nums keys args i) :
    ∀ s X i, E s X i ↔ R.eval s X i := by
  intro s
  refine siteRankLt_wf.induction (C := fun s => ∀ X i, E s X i ↔ R.eval s X i) s ?_
  intro s ih X i
  cases X with
  | seed => rw [hseed, R.eval_seed]
  | app tag nums keys args =>
    rw [happ, R.eval_app]
    exact R.clause_local fun u hu Y j => ih u hu Y j

/-- Pointwise equivalence of `bad` and `bad'` at all sites strictly below `rank s.A`
preserves `Seal s r q`. -/
theorem Seal.congr_below {s : Site} {r q : Nat} {bad bad' : Test}
    (h : ∀ t f, rank t.A < rank s.A → (bad t f ↔ bad' t f)) :
    Seal s r q bad ↔ Seal s r q bad' :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun t => forall_congr' fun f => imp_congr_right fun hvis =>
      not_congr (h t f hvis.down)

/-- Rank-threshold challenge predicate. -/
def challenge (r : Nat → Ordinal.{0}) (s : Site) (i : Nat) : Prop :=
  rank s.A ≤ r i

/-- `challenge r` is preserved under any full prefix `Carry` transport. -/
theorem challenge_mono {r : Nat → Ordinal.{0}} {s t : Site} {f : Nat → Nat}
    (hc : Carry s t s.a f) (i : Nat) :
    challenge r s i → challenge r t i :=
  fun h => hc.le.trans h

end TR0.Upper
