import TR0.Theory.Tests
import TR0.Upper.Base

/-!
# Locality, uniqueness, exclusion, and normalization for inlined solutions

For an arbitrary `sig`-structure `M` satisfying `GateCA M n` (only depth-`0`
gates are invoked) and an internal strict well-order `InternalWO D R`:

- `exists_previous`: every `H, j` has a previous-history set `V` satisfying
  `Previous D R H j V`;
- `exists_colDiff`: any two sets `H, K` have a column-disagreement set
  `{j | ∃ t, ¬ (column H j t ↔ column K j t)}`;
- `exists_normalized`: any `H` has a normalized copy `J` containing exactly the
  coded pairs `(j, t)` from `H` with `j ∈ D` (and agreeing with `H` on all
  `D`-columns assuming pairing injectivity);
- `bit_congr`: `Bit` depends only on `D`-columns strictly below `j` in `R`;
- `sol_mono` and `sol_unique`: partial solutions restrict downward and agree on
  all `D`-columns strictly below `i`;
- `exclusion_sol`: for any predicate `A : Real M → Prop`, if every `j ∈ D`
  strictly below `i` admits a witness `H` with `A H ∧ Sol ... H (some j)`, then
  any `J` excluding negative bits of such witnesses solves `g` up to `i`;
- `solution_of_full`: from pairing injectivity and `Sol ... H none`, the
  normalized history `J` satisfies `TR0.Solution`.

No `Z₂`, extensionality, external well-foundedness, impredicative comprehension,
or choice of a sequence of histories is used.
-/

set_option autoImplicit false

namespace TR0.Inline

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real member pair column)
open Z2BMS.Logic
open TR0.Upper (GateCA)

private def colDiffGate : Gate :=
  .exNum <|
    .neg (.iff (.mem (pairExpr (.var 1) (.var 0)) 0)
               (.mem (pairExpr (.var 1) (.var 0)) 1))

private def normGate : Gate :=
  .exNum <| .exNum <|
    .conj (.mem (.var 1) 1) <|
    .conj (.eq (.var 2) (pairExpr (.var 1) (.var 0)))
          (.mem (pairExpr (.var 1) (.var 0)) 0)

private theorem read_pairExpr {M : Structure.{0, 0, 0, 0} sig}
    (ns : List (Num M)) (x y : Expr) :
    (pairExpr x y).read (algebra M) ns =
      pair (x.read (algebra M) ns) (y.read (algebra M) ns) :=
  rfl

private theorem getElem?_append_at {α : Type} (ys zs : List α) (k : Nat) :
    (ys ++ zs)[ys.length + k]? = zs[k]? := by
  rw [List.getElem?_append_right (Nat.le_add_right ys.length k)]
  simp

private theorem read_congr_mem {M : Structure.{0, 0, 0, 0} sig}
    {V₁ V₂ : Real M} (hV : ∀ c, member c V₁ ↔ member c V₂)
    (g : Gate) (ns : List (Num M)) (ys xs : List (Real M)) :
    g.read (algebra M) ns (ys ++ V₁ :: xs) ↔
      g.read (algebra M) ns (ys ++ V₂ :: xs) := by
  induction g generalizing ns ys with
  | eq _ _ => rfl
  | mem x i =>
    rcases Nat.lt_trichotomy i ys.length with hlt | heq | hgt
    · simp only [Gate.read]
      rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · subst heq
      simpa [Gate.read, algebra] using hV (x.read (algebra M) ns)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
      subst hk
      have h1 : (ys ++ V₁ :: xs)[ys.length + k + 1]? = xs[k]? := by
        simpa [Nat.add_assoc] using getElem?_append_at ys (V₁ :: xs) (k + 1)
      have h2 : (ys ++ V₂ :: xs)[ys.length + k + 1]? = xs[k]? := by
        simpa [Nat.add_assoc] using getElem?_append_at ys (V₂ :: xs) (k + 1)
      simp only [Gate.read, h1, h2]
  | nand p q ihp ihq =>
    simp only [Gate.read, ihp ns ys, ihq ns ys]
  | negNum p ih =>
    simp only [Gate.read]
    apply not_congr
    apply exists_congr
    intro a
    exact ih (a :: ns) ys
  | negBlock m p ih =>
    simp only [Gate.read]
    apply not_congr
    apply exists_congr
    intro zs
    apply and_congr_right
    intro _
    simpa [List.append_assoc] using ih ns (zs ++ ys)

/-- From `GateCA M n`, every `H` and stage `j` admit a previous-history set `V`
satisfying `Previous D R H j V` (via a depth-`0` gate). -/
theorem exists_previous {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) (D R H : Real M) (j : Num M) :
    ∃ V : Real M, Previous D R H j V := by
  have hd : (memPrev 1 0 (.var 0)).depth ≤ n := by
    simp [memPrev, Gate.depth]
  obtain ⟨V, hV⟩ := hgate (memPrev 1 0 (.var 0)) hd [j] [H, D, R]
  refine ⟨V, fun c => (hV c).trans ?_⟩
  simp only [memPrev, Gate.read_exNum, Gate.read_conj, Gate.read, reindexExpr, read_pairExpr,
    Expr.read, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Option.some.injEq, exists_eq_left', column]
  simp only [algebra]

/-- From `GateCA M n`, any two sets `H, K` admit a column-difference set
containing exactly those `j` where some bit differs (via a depth-`0` gate). -/
theorem exists_colDiff {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) (H K : Real M) :
    ∃ X : Real M, ∀ j, member j X ↔ ∃ t, ¬ (column H j t ↔ column K j t) := by
  have hd : colDiffGate.depth ≤ n := by
    simp [colDiffGate, Gate.depth]
  obtain ⟨X, hX⟩ := hgate colDiffGate hd [] [H, K]
  refine ⟨X, fun j => (hX j).trans ?_⟩
  simp only [colDiffGate, Gate.read_exNum, Gate.read_neg, Gate.read_iff, Gate.read,
    read_pairExpr, Expr.read, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.some.injEq, exists_eq_left', column]
  simp only [algebra]

/-- From `GateCA M n`, any `H` admits a normalized set `J` containing exactly
the coded pairs `(j, t)` from `H` with `j ∈ D` (via a depth-`0` gate). -/
theorem exists_normalized {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) (D H : Real M) :
    ∃ J : Real M, ∀ c, member c J ↔
      ∃ j t, member j D ∧ c = pair j t ∧ column H j t := by
  have hd : normGate.depth ≤ n := by
    simp [normGate, Gate.depth]
  obtain ⟨J, hJ⟩ := hgate normGate hd [] [H, D]
  refine ⟨J, fun c => (hJ c).trans ?_⟩
  simp only [normGate, Gate.read_exNum, Gate.read_conj, Gate.read, read_pairExpr,
    Expr.read, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Option.some.injEq, exists_eq_left', column]
  simp only [algebra]

/-- Under pairing injectivity, a normalized copy `J` of `H` over `D` is
supported on pairs over `D` and agrees with `H` on every `D`-column. -/
theorem exists_normalized_cols {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) (D H : Real M)
    (hpair : ∀ a b c d : Num M, pair a b = pair c d → a = c ∧ b = d) :
    ∃ J : Real M,
      (∀ c, member c J → ∃ j t, member j D ∧ c = pair j t) ∧
      (∀ j t, member j D → (column J j t ↔ column H j t)) := by
  obtain ⟨J, hJ⟩ := exists_normalized hgate D H
  refine ⟨J, ?_, ?_⟩
  · intro c hc
    obtain ⟨j, t, hjD, heq, _⟩ := (hJ c).mp hc
    exact ⟨j, t, hjD, heq⟩
  · intro j t hjD
    constructor
    · intro hJt
      obtain ⟨j', t', _, heq, hH'⟩ := (hJ (pair j t)).mp hJt
      obtain ⟨rfl, rfl⟩ := hpair j t j' t' heq
      exact hH'
    · intro hHt
      exact (hJ (pair j t)).mpr ⟨j, t, hjD, rfl, hHt⟩

/-- Locality of `Bit`: if `H` and `K` agree on all `D`-columns strictly before
`j` in `R`, then `Bit` agrees at `(j, t)`. -/
theorem bit_congr {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) {D R H K : Real M}
    (g : Gate) {ns : List (Num M)} {xs : List (Real M)} {j t : Num M}
    (hagree : ∀ a, member a D → column R a j → ∀ s, column H a s ↔ column K a s) :
    Bit M g D R ns xs H j t ↔ Bit M g D R ns xs K j t := by
  obtain ⟨VH, hVH⟩ := exists_previous hgate D R H j
  obtain ⟨VK, hVK⟩ := exists_previous hgate D R K j
  have hV : ∀ c, member c VH ↔ member c VK := fun c =>
    (hVH c).trans <|
      (exists_congr fun a => exists_congr fun s =>
        and_congr_right fun haD =>
          and_congr_right fun haj =>
            and_congr_right fun _ => hagree a haD haj s).trans
      (hVK c).symm
  unfold Bit
  rw [read_step hVH g, read_step hVK g]
  exact read_congr_mem hV g (j :: t :: ns) [] xs

/-- Downward restriction of a solution along an internal strict well-order. -/
theorem sol_mono {M : Structure.{0, 0, 0, 0} sig} {D R H : Real M}
    (hwo : InternalWO D R) {g : Gate} {ns : List (Num M)} {xs : List (Real M)}
    {i : Option (Num M)} {a : Num M}
    (hiD : ∀ b, i = some b → member b D)
    (haD : member a D)
    (hai : ∀ b, i = some b → column R a b)
    (hH : Sol M g D R ns xs H i) :
    Sol M g D R ns xs H (some a) := by
  intro x hxD hxa
  apply hH x hxD
  intro b hb
  exact hwo.2.1 x a b hxD haD (hiD b hb) (hxa a rfl) (hai b hb)

/-- Uniqueness of solutions on earlier `D`-columns from `exists_colDiff`,
least disagreement in `InternalWO D R`, and `bit_congr`. -/
theorem sol_unique {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) {D R H K : Real M} (hwo : InternalWO D R)
    (g : Gate) {ns : List (Num M)} {xs : List (Real M)} {i : Option (Num M)}
    (hiD : ∀ b, i = some b → member b D)
    (hH : Sol M g D R ns xs H i) (hK : Sol M g D R ns xs K i) :
    ∀ a, member a D → (∀ b, i = some b → column R a b) →
      ∀ t, column H a t ↔ column K a t := by
  intro a haD hai t
  by_contra hne
  obtain ⟨X, hX⟩ := exists_colDiff hgate H K
  have haX : member a X := (hX a).mpr ⟨t, hne⟩
  obtain ⟨m, hmX, hmD, hmmin⟩ := hwo.2.2.2 X ⟨a, haX, haD⟩
  have hmi : ∀ b, i = some b → column R m b := by
    intro b hb
    rcases hwo.2.2.1 m a hmD haD with rfl | hma | ham
    · exact hai b hb
    · exact hwo.2.1 m a b hmD haD (hiD b hb) hma (hai b hb)
    · exact (hmmin a haX haD ham).elim
  have hagree : ∀ x, member x D → column R x m → ∀ s, column H x s ↔ column K x s := by
    intro x hxD hxm s
    by_contra hxs
    exact hmmin x ((hX x).mpr ⟨s, hxs⟩) hxD hxm
  obtain ⟨s, hsne⟩ := (hX m).mp hmX
  have hbit := bit_congr hgate g (ns := ns) (xs := xs) (t := s) hagree
  exact hsne ((hH m hmD hmi s).trans (hbit.trans (hK m hmD hmi s).symm))

private theorem exclusion_bit_iff {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) {D R J H₀ : Real M} (hwo : InternalWO D R)
    (g : Gate) {ns : List (Num M)} {xs : List (Real M)}
    (A : Real M → Prop)
    (hJ : ∀ j t, column J j t ↔
      ¬ ∃ H, A H ∧ Sol M g D R ns xs H (some j) ∧ ¬ Bit M g D R ns xs H j t)
    {j : Num M} (hjD : member j D)
    (hAH₀ : A H₀) (hSolH₀ : Sol M g D R ns xs H₀ (some j)) (t : Num M) :
    column J j t ↔ Bit M g D R ns xs H₀ j t := by
  rw [hJ j t]
  constructor
  · intro hno
    by_contra hnot
    exact hno ⟨H₀, hAH₀, hSolH₀, hnot⟩
  · intro hbit ⟨H, _, hSolH, hnot⟩
    have hagree := sol_unique hgate hwo g (i := some j)
      (fun _ hb => by cases hb; exact hjD) hSolH hSolH₀
    have heq := bit_congr hgate g (ns := ns) (xs := xs) (t := t)
      (fun x hxD hxj => hagree x hxD (fun _ hb => by cases hb; exact hxj))
    exact hnot (heq.mpr hbit)

/-- Main exclusion theorem: if every `j ∈ D` strictly below `i` admits some
witness `H` with `A H ∧ Sol M g D R ns xs H (some j)`, then any `J` excluding
all negative bits of such witnesses solves `g` on all `j ∈ D` strictly below
`i`. Uses only a single witness at each `j`, with no choice of a sequence of
histories. -/
theorem exclusion_sol {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) {D R J : Real M} (hwo : InternalWO D R)
    (g : Gate) {ns : List (Num M)} {xs : List (Real M)}
    (A : Real M → Prop) (i : Option (Num M))
    (hwit : ∀ j, member j D → (∀ b, i = some b → column R j b) →
      ∃ H, A H ∧ Sol M g D R ns xs H (some j))
    (hJ : ∀ j t, column J j t ↔
      ¬ ∃ H, A H ∧ Sol M g D R ns xs H (some j) ∧ ¬ Bit M g D R ns xs H j t) :
    Sol M g D R ns xs J i := by
  intro j hjD hji t
  obtain ⟨H₀, hAH₀, hSolH₀⟩ := hwit j hjD hji
  have hagree : ∀ a, member a D → column R a j → ∀ s, column J a s ↔ column H₀ a s := by
    intro a haD haj s
    have hSolH₀a : Sol M g D R ns xs H₀ (some a) :=
      sol_mono hwo (i := some j) (fun _ hb => by cases hb; exact hjD) haD
        (fun _ hb => by cases hb; exact haj) hSolH₀
    have h1 := exclusion_bit_iff hgate hwo g A hJ haD hAH₀ hSolH₀a s
    have h2 := (hSolH₀ a haD (fun _ hb => by cases hb; exact haj) s).symm
    exact h1.trans h2
  have hlocal := bit_congr hgate g (ns := ns) (xs := xs) (t := t) hagree
  have hJt := exclusion_bit_iff hgate hwo g A hJ hjD hAH₀ hSolH₀ t
  exact hJt.trans hlocal.symm

/-- Given pairing injectivity and a full inlined solution `Sol ... H none`,
the normalized history `J` satisfies the literal `TR0.Solution` predicate. -/
theorem solution_of_full {M : Structure.{0, 0, 0, 0} sig} {n : Nat}
    (hgate : GateCA M n) {D R H : Real M}
    (hpair : ∀ a b c d : Num M, pair a b = pair c d → a = c ∧ b = d)
    (g : Gate) {ns : List (Num M)} {xs : List (Real M)}
    (hH : Sol M g D R ns xs H none) :
    ∃ J : Real M,
      Solution D R (fun j t V => g.read (algebra M) (j :: t :: ns) (V :: xs)) J := by
  obtain ⟨J, hJ⟩ := exists_normalized hgate D H
  have hcol : ∀ j, member j D → ∀ t, column J j t ↔ column H j t := by
    intro j hjD t
    constructor
    · intro hJt
      obtain ⟨j', t', _, heq, hH'⟩ := (hJ (pair j t)).mp hJt
      obtain ⟨rfl, rfl⟩ := hpair j t j' t' heq
      exact hH'
    · intro hHt
      exact (hJ (pair j t)).mpr ⟨j, t, hjD, rfl, hHt⟩
  refine ⟨J, ?_, ?_⟩
  · intro c hc
    obtain ⟨j, t, hjD, heq, _⟩ := (hJ c).mp hc
    exact ⟨j, t, hjD, heq⟩
  · intro j hjD
    obtain ⟨V, hVJ⟩ := exists_previous hgate D R J j
    have hVH : Previous D R H j V := fun c =>
      (hVJ c).trans <|
        exists_congr fun a => exists_congr fun s =>
          and_congr_right fun haD =>
            and_congr_right fun _ =>
              and_congr_right fun _ => hcol a haD s
    refine ⟨V, hVJ, fun t => ?_⟩
    exact (hcol j hjD t).trans <|
      (hH j hjD (by simp) t).trans (read_step hVH g)

end TR0.Inline
