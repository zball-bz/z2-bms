import Init

/-!
# Finite-support name syntax

Original generic finite-support names and cells parameterized by a `Tag : Type`.
Tags are intended to stay free of address semantics in downstream layers, `nums`
are unrenamed numeric parameters, and `keys` are address parameters.
No validity or visibility invariants are imposed here beyond the `Before` bound.
-/

set_option autoImplicit false

namespace Z2BMS.Model

/-- Generic finite-support name syntax.
- `seed` names the challenge set.
- `app tag nums keys args` applies `tag` (which must not carry address semantics
  in downstream layers) to unrenamed numeric parameters `nums`, address `keys`,
  and recursive subnames `args`. -/
inductive Name (Tag : Type) where
  | seed
  | app (tag : Tag) (nums keys : List Nat) (args : List (Name Tag))

namespace Name

mutual
  /-- Recursively rename every address key occurring in a finite name.
  Leaves `tag` and `nums` unchanged. -/
  def rename {Tag : Type} (f : Nat → Nat) : Name Tag → Name Tag
    | .seed => .seed
    | .app tag nums keys args => .app tag nums (keys.map f) (renameList f args)

  private def renameList {Tag : Type} (f : Nat → Nat) : List (Name Tag) → List (Name Tag)
    | [] => []
    | x :: xs => rename f x :: renameList f xs
end

private theorem renameList_eq_map {Tag : Type} (f : Nat → Nat) (args : List (Name Tag)) :
    renameList f args = args.map (rename f) := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp [renameList, ih]

@[simp] theorem rename_seed {Tag : Type} (f : Nat → Nat) :
    rename f (.seed : Name Tag) = .seed := rfl

@[simp] theorem rename_app {Tag : Type} (f : Nat → Nat) (tag : Tag)
    (nums keys : List Nat) (args : List (Name Tag)) :
    rename f (.app tag nums keys args) = .app tag nums (keys.map f) (args.map (rename f)) := by
  simp [rename, renameList_eq_map]

mutual
  /-- Flatten all address keys occurring in a finite name, including subnames. -/
  def support {Tag : Type} : Name Tag → List Nat
    | .seed => []
    | .app _tag _nums keys args => keys ++ supportList args

  private def supportList {Tag : Type} : List (Name Tag) → List Nat
    | [] => []
    | x :: xs => support x ++ supportList xs
end

private theorem supportList_eq_flatMap {Tag : Type} (args : List (Name Tag)) :
    supportList args = args.flatMap support := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp [supportList, ih]

@[simp] theorem support_seed {Tag : Type} :
    support (.seed : Name Tag) = [] := rfl

@[simp] theorem support_app {Tag : Type} (tag : Tag)
    (nums keys : List Nat) (args : List (Name Tag)) :
    support (.app tag nums keys args) = keys ++ args.flatMap support := by
  simp [support, supportList_eq_flatMap]

/-- Every address key in `x.support` is strictly below `a`. -/
def Before {Tag : Type} (x : Name Tag) (a : Nat) : Prop :=
  ∀ q ∈ x.support, q < a

@[simp] theorem before_seed {Tag : Type} (a : Nat) :
    Before (.seed : Name Tag) a := by
  simp [Before]

@[simp] theorem before_app {Tag : Type} (tag : Tag)
    (nums keys : List Nat) (args : List (Name Tag)) (a : Nat) :
    Before (.app tag nums keys args) a ↔
      (∀ q ∈ keys, q < a) ∧ ∀ y ∈ args, Before y a := by
  simp only [Before, support_app, List.mem_append, List.mem_flatMap, or_imp, forall_and]
  exact and_congr_right fun _ =>
    ⟨fun h y hy q hq => h q ⟨y, hy, hq⟩, fun h q ⟨y, hy, hq⟩ => h y hy q hq⟩

@[simp] theorem rename_id {Tag : Type} (x : Name Tag) :
    x.rename id = x := by
  exact Name.rec
    (motive_1 := fun y => y.rename id = y)
    (motive_2 := fun ys => ys.map (rename id) = ys)
    (by simp)
    (fun tag nums keys args ih => by simp [ih])
    (by simp)
    (fun y ys ihy ihys => by simp [ihy, ihys])
    x

@[simp] theorem rename_comp {Tag : Type} (g f : Nat → Nat) (x : Name Tag) :
    (x.rename f).rename g = x.rename (g ∘ f) := by
  exact Name.rec
    (motive_1 := fun y => (y.rename f).rename g = y.rename (g ∘ f))
    (motive_2 := fun ys => (ys.map (rename f)).map (rename g) = ys.map (rename (g ∘ f)))
    (by simp)
    (fun tag nums keys args ih => by simp [List.map_map, ih])
    (by simp)
    (fun y ys ihy ihys => by simp [ihy, ihys])
    x

@[simp] theorem support_rename {Tag : Type} (f : Nat → Nat) (x : Name Tag) :
    (x.rename f).support = x.support.map f := by
  exact Name.rec
    (motive_1 := fun y => (y.rename f).support = y.support.map f)
    (motive_2 := fun ys =>
      (ys.map (rename f)).flatMap support = (ys.flatMap support).map f)
    (by simp)
    (fun tag nums keys args ih => by simp [List.map_append, ih])
    (by simp)
    (fun y ys ihy ihys => by simp [List.map_append, ihy, ihys])
    x

theorem before_rename {Tag : Type} {f : Nat → Nat} {x : Name Tag} {a b : Nat}
    (hf : ∀ q, q < a → f q < b) (hx : x.Before a) :
    (x.rename f).Before b := by
  intro q hq
  rw [support_rename, List.mem_map] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  exact hf r (hx r hr)

theorem rename_congr_of_before {Tag : Type} {f g : Nat → Nat} {x : Name Tag} {a : Nat}
    (hfg : ∀ q, q < a → f q = g q) (hx : x.Before a) :
    x.rename f = x.rename g := by
  exact Name.rec
    (motive_1 := fun y => y.Before a → y.rename f = y.rename g)
    (motive_2 := fun ys => (∀ y ∈ ys, y.Before a) → ys.map (rename f) = ys.map (rename g))
    (fun _ => by simp)
    (fun tag nums keys args ih h => by
      rw [before_app] at h
      simp only [rename_app]
      congr 1
      · exact List.map_congr_left (fun q hq => hfg q (h.1 q hq))
      · exact ih h.2)
    (fun _ => by simp)
    (fun y ys ihy ihys h => by
      simp only [List.map_cons]
      congr 1
      · exact ihy (h y (by simp))
      · exact ihys (fun z hz => h z (by simp [hz])))
    x hx

end Name

/-- A cell pairing a numeric parameter and address key with a finite-support name. -/
structure Cell (Tag : Type) where
  num : Nat
  key : Nat
  name : Name Tag

namespace Cell

/-- Rename the address key and name of a cell while leaving `num` unchanged. -/
def rename {Tag : Type} (f : Nat → Nat) (c : Cell Tag) : Cell Tag :=
  { num := c.num, key := f c.key, name := c.name.rename f }

@[simp] theorem rename_num {Tag : Type} (f : Nat → Nat) (c : Cell Tag) :
    (c.rename f).num = c.num := rfl

@[simp] theorem rename_key {Tag : Type} (f : Nat → Nat) (c : Cell Tag) :
    (c.rename f).key = f c.key := rfl

@[simp] theorem rename_name {Tag : Type} (f : Nat → Nat) (c : Cell Tag) :
    (c.rename f).name = c.name.rename f := rfl

@[simp] theorem rename_mk {Tag : Type} (f : Nat → Nat) (num key : Nat) (name : Name Tag) :
    rename f ⟨num, key, name⟩ = ⟨num, f key, name.rename f⟩ := rfl

/-- Both the cell key and every address key in its name lie strictly below `a`. -/
def Before {Tag : Type} (c : Cell Tag) (a : Nat) : Prop :=
  c.key < a ∧ c.name.Before a

@[simp] theorem before_mk {Tag : Type} (num key : Nat) (name : Name Tag) (a : Nat) :
    Before ⟨num, key, name⟩ a ↔ key < a ∧ name.Before a := Iff.rfl

@[simp] theorem rename_id {Tag : Type} (c : Cell Tag) :
    c.rename id = c := by
  cases c
  simp

@[simp] theorem rename_comp {Tag : Type} (g f : Nat → Nat) (c : Cell Tag) :
    (c.rename f).rename g = c.rename (g ∘ f) := by
  cases c
  simp

theorem before_rename {Tag : Type} {f : Nat → Nat} {c : Cell Tag} {a b : Nat}
    (hf : ∀ q, q < a → f q < b) (hc : c.Before a) :
    (c.rename f).Before b :=
  ⟨hf c.key hc.1, Name.before_rename hf hc.2⟩

theorem rename_congr_of_before {Tag : Type} {f g : Nat → Nat} {c : Cell Tag} {a : Nat}
    (hfg : ∀ q, q < a → f q = g q) (hc : c.Before a) :
    c.rename f = c.rename g := by
  cases c with
  | mk num key name =>
    simp only [rename_mk]
    congr 1
    · exact hfg key hc.1
    · exact Name.rename_congr_of_before hfg hc.2

end Cell

end Z2BMS.Model
