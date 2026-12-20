import TR0.Theory.Scheme

/-!
# Transfinite recursion gluing from five comprehension instances

Constructs a solution to the literal transfinite recursion scheme along an
arbitrary internal strict well-order `(D, R)` in any `sig`-structure `M`,
using only `InternalWO D R`, pairing injectivity, set extensionality, and the
five set-existence hypotheses packaged in `TR0.Glue.Closure`.

No external well-foundedness assumption on the internal order is used.
-/

namespace TR0.Glue

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real member pair column)

variable {M : Structure.{0, 0, 0, 0} sig}

/-- Stage `i` of the recursion for `op` along `(D, R)` holds in `H`. -/
def Stage (D R : Real M) (op : Num M → Num M → Real M → Prop)
    (H : Real M) (i : Num M) : Prop :=
  ∃ V : Real M, Previous D R H i V ∧ ∀ t : Num M, column H i t ↔ op i t V

/-- `H` satisfies every stage of the recursion along `(D, R)` on `D` up to and
including `i`. -/
def Through (D R : Real M) (op : Num M → Num M → Real M → Prop)
    (H : Real M) (i : Num M) : Prop :=
  ∀ j : Num M, member j D → (column R j i ∨ j = i) → Stage D R op H j

/-- The five set-existence hypotheses used to glue local partial solutions
into a global solution along `(D, R)`. -/
structure Closure (D R : Real M) (op : Num M → Num M → Real M → Prop) : Prop where
  /-- Column-difference set between any two sets `H` and `K`. -/
  diff : ∀ H K : Real M,
    ∃ Z : Real M, ∀ i : Num M,
      member i Z ↔ ∃ t : Num M, ¬ (column H i t ↔ column K i t)
  /-- Strict-predecessor history set for any `H` and stage `i`. -/
  previous : ∀ (H : Real M) (i : Num M), ∃ V : Real M, Previous D R H i V
  /-- Set of indices having no partial solution through them. -/
  unsolved :
    ∃ Z : Real M, ∀ i : Num M,
      member i Z ↔ ¬ ∃ H : Real M, Through D R op H i
  /-- Global union of all pairs `(j, t)` occurring in some solution through `j ∈ D`. -/
  union :
    ∃ U : Real M, ∀ c : Num M,
      member c U ↔
        ∃ j t : Num M, member j D ∧ c = pair j t ∧
          ∃ H : Real M, Through D R op H j ∧ column H j t
  /-- Extension of a previous-history set `V` by stage `i` computed from `op`. -/
  extend : ∀ (i : Num M) (V : Real M),
    ∃ Q : Real M, ∀ c : Num M,
      member c Q ↔ member c V ∨ ∃ t : Num M, c = pair i t ∧ op i t V

private theorem le_trans {D R : Real M} (hwo : InternalWO D R)
    {k j i : Num M} (hkD : member k D) (hjD : member j D) (hiD : member i D)
    (hkj : column R k j ∨ k = j) (hji : column R j i ∨ j = i) :
    column R k i ∨ k = i := by
  rcases hkj with hkj | rfl
  · rcases hji with hji | rfl
    · exact Or.inl (hwo.2.1 k j i hkD hjD hiD hkj hji)
    · exact Or.inl hkj
  · exact hji

private theorem previous_congr {D R H₁ H₂ : Real M} {i : Num M} {V : Real M}
    (hagree : ∀ j : Num M, member j D → column R j i →
      ∀ t : Num M, column H₁ j t ↔ column H₂ j t)
    (hV : Previous D R H₁ i V) : Previous D R H₂ i V := by
  intro c
  rw [hV c]
  constructor
  · rintro ⟨j, t, hjD, hRji, hc, hH⟩
    exact ⟨j, t, hjD, hRji, hc, (hagree j hjD hRji t).mp hH⟩
  · rintro ⟨j, t, hjD, hRji, hc, hH⟩
    exact ⟨j, t, hjD, hRji, hc, (hagree j hjD hRji t).mpr hH⟩

/-- Restricting a partial solution through `i` to any earlier `j ∈ D` yields
a partial solution through `j`. -/
theorem through_mono {D R : Real M} {op : Num M → Num M → Real M → Prop}
    (hwo : InternalWO D R) {H : Real M} {i j : Num M}
    (hH : Through D R op H i)
    (hiD : member i D) (hjD : member j D) (hji : column R j i ∨ j = i) :
    Through D R op H j :=
  fun k hkD hkj => hH k hkD (le_trans hwo hkD hjD hiD hkj hji)

/-- Any two partial solutions through `i ∈ D` agree on all columns `j ∈ D`
with `j ≤ i`. -/
theorem agree_of_through {D R : Real M} {op : Num M → Num M → Real M → Prop}
    (hwo : InternalWO D R)
    (hext : ∀ X Y : Real M, (∀ c, member c X ↔ member c Y) → X = Y)
    (hdiff : ∀ H K : Real M,
      ∃ Z : Real M, ∀ i : Num M,
        member i Z ↔ ∃ t : Num M, ¬ (column H i t ↔ column K i t))
    {H K : Real M} {i : Num M}
    (hiD : member i D) (hH : Through D R op H i) (hK : Through D R op K i) :
    ∀ j : Num M, member j D → (column R j i ∨ j = i) →
      ∀ t : Num M, column H j t ↔ column K j t := by
  intro j₀ hj₀D hj₀le t₀
  by_contra hneq
  obtain ⟨Z, hZ⟩ := hdiff H K
  have hj₀Z : member j₀ Z := (hZ j₀).mpr ⟨t₀, hneq⟩
  obtain ⟨m, hmZ, hmD, hmin⟩ := hwo.2.2.2 Z ⟨j₀, hj₀Z, hj₀D⟩
  have hmle : column R m i ∨ m = i := by
    rcases hwo.2.2.1 m j₀ hmD hj₀D with rfl | hmj₀ | hj₀m
    · exact hj₀le
    · exact le_trans hwo hmD hj₀D hiD (Or.inl hmj₀) hj₀le
    · exact (hmin j₀ hj₀Z hj₀D hj₀m).elim
  obtain ⟨V₁, hV₁, hcol₁⟩ := hH m hmD hmle
  obtain ⟨V₂, hV₂, hcol₂⟩ := hK m hmD hmle
  have hagree_lt : ∀ j : Num M, member j D → column R j m →
      ∀ t : Num M, column H j t ↔ column K j t := by
    intro j hjD hRjm t
    by_contra hne
    exact hmin j ((hZ j).mpr ⟨t, hne⟩) hjD hRjm
  have hV₂' : Previous D R H m V₂ :=
    previous_congr (fun j hjD hRjm t => (hagree_lt j hjD hRjm t).symm) hV₂
  have hVeq : V₁ = V₂ := hext V₁ V₂ fun c => (hV₁ c).trans (hV₂' c).symm
  obtain ⟨t, ht⟩ := (hZ m).mp hmZ
  exact ht ((hcol₁ t).trans ((Iff.of_eq (congrArg (op m t) hVeq)).trans (hcol₂ t).symm))

private theorem union_range {D R : Real M} {op : Num M → Num M → Real M → Prop}
    {U : Real M}
    (hU : ∀ c : Num M, member c U ↔
      ∃ j t : Num M, member j D ∧ c = pair j t ∧
        ∃ H : Real M, Through D R op H j ∧ column H j t) :
    ∀ c : Num M, member c U → ∃ i t : Num M, member i D ∧ c = pair i t := by
  intro c hc
  obtain ⟨j, t, hjD, heq, _⟩ := (hU c).mp hc
  exact ⟨j, t, hjD, heq⟩

private theorem union_column_iff {D R : Real M} {op : Num M → Num M → Real M → Prop}
    (hpair : ∀ a b c d : Num M, pair a b = pair c d → a = c ∧ b = d)
    {U : Real M}
    (hU : ∀ c : Num M, member c U ↔
      ∃ j t : Num M, member j D ∧ c = pair j t ∧
        ∃ H : Real M, Through D R op H j ∧ column H j t)
    {j : Num M} (hjD : member j D) (t : Num M) :
    column U j t ↔ ∃ H : Real M, Through D R op H j ∧ column H j t := by
  constructor
  · intro hc
    obtain ⟨j', t', _, heq, hW⟩ := (hU (pair j t)).mp hc
    obtain ⟨rfl, rfl⟩ := hpair j t j' t' heq
    exact hW
  · intro hW
    exact (hU (pair j t)).mpr ⟨j, t, hjD, rfl, hW⟩

private theorem union_agree_of_through {D R : Real M} {op : Num M → Num M → Real M → Prop}
    (hwo : InternalWO D R)
    (hpair : ∀ a b c d : Num M, pair a b = pair c d → a = c ∧ b = d)
    (hext : ∀ X Y : Real M, (∀ c, member c X ↔ member c Y) → X = Y)
    (hcl : Closure D R op)
    {U : Real M}
    (hU : ∀ c : Num M, member c U ↔
      ∃ j t : Num M, member j D ∧ c = pair j t ∧
        ∃ H : Real M, Through D R op H j ∧ column H j t)
    {i j : Num M} {H : Real M}
    (hiD : member i D) (hH : Through D R op H i)
    (hjD : member j D) (hji : column R j i ∨ j = i) (t : Num M) :
    column U j t ↔ column H j t := by
  rw [union_column_iff hpair hU hjD t]
  have hHj : Through D R op H j := through_mono hwo hH hiD hjD hji
  constructor
  · rintro ⟨K, hK, hKt⟩
    exact (agree_of_through hwo hext hcl.diff hjD hK hHj j hjD (Or.inr rfl) t).mp hKt
  · intro hHt
    exact ⟨H, hHj, hHt⟩

private theorem union_stage_of_exists_through {D R : Real M}
    {op : Num M → Num M → Real M → Prop}
    (hwo : InternalWO D R)
    (hpair : ∀ a b c d : Num M, pair a b = pair c d → a = c ∧ b = d)
    (hext : ∀ X Y : Real M, (∀ c, member c X ↔ member c Y) → X = Y)
    (hcl : Closure D R op)
    {U : Real M}
    (hU : ∀ c : Num M, member c U ↔
      ∃ j t : Num M, member j D ∧ c = pair j t ∧
        ∃ H : Real M, Through D R op H j ∧ column H j t)
    {j : Num M} (hjD : member j D) (hex : ∃ H : Real M, Through D R op H j) :
    Stage D R op U j := by
  obtain ⟨H, hH⟩ := hex
  obtain ⟨V, hV, hcol⟩ := hH j hjD (Or.inr rfl)
  refine ⟨V, ?_, fun t => ?_⟩
  · exact previous_congr
      (fun k hkD hRkj t =>
        (union_agree_of_through hwo hpair hext hcl hU hjD hH hkD (Or.inl hRkj) t).symm)
      hV
  · exact (union_agree_of_through hwo hpair hext hcl hU hjD hH hjD (Or.inr rfl) t).trans
      (hcol t)

/-- Existence of a global solution to the transfinite recursion scheme along
an internal strict well-order `(D, R)` from `InternalWO`, pairing injectivity,
set extensionality, and the five comprehension hypotheses in `Closure`. -/
theorem solve (D R : Real M) (op : Num M → Num M → Real M → Prop)
    (hwo : InternalWO D R)
    (hpair : ∀ a b c d : Num M, pair a b = pair c d → a = c ∧ b = d)
    (hext : ∀ X Y : Real M, (∀ c, member c X ↔ member c Y) → X = Y)
    (hcl : Closure D R op) :
    ∃ H : Real M, Solution D R op H := by
  obtain ⟨U, hU⟩ := hcl.union
  have all_solved : ∀ i : Num M, member i D → ∃ H : Real M, Through D R op H i := by
    intro i₀ hi₀D
    by_contra hno
    obtain ⟨Z, hZ⟩ := hcl.unsolved
    have hi₀Z : member i₀ Z := (hZ i₀).mpr hno
    obtain ⟨i, hiZ, hiD, hmin⟩ := hwo.2.2.2 Z ⟨i₀, hi₀Z, hi₀D⟩
    have prev_solved : ∀ j : Num M, member j D → column R j i →
        ∃ H : Real M, Through D R op H j := by
      intro j hjD hRji
      by_contra hnoj
      exact hmin j ((hZ j).mpr hnoj) hjD hRji
    obtain ⟨V, hV⟩ := hcl.previous U i
    obtain ⟨Q, hQ⟩ := hcl.extend i V
    have hQ_lt : ∀ j : Num M, member j D → column R j i →
        ∀ t : Num M, column Q j t ↔ column U j t := by
      intro j hjD hRji t
      constructor
      · intro hc
        rcases (hQ (pair j t)).mp hc with hmemV | ⟨t', heq, _⟩
        · obtain ⟨j', t', _, _, heq, hUjt⟩ := (hV (pair j t)).mp hmemV
          obtain ⟨rfl, rfl⟩ := hpair j t j' t' heq
          exact hUjt
        · obtain ⟨rfl, _⟩ := hpair j t i t' heq
          exact (hwo.1 j hjD hRji).elim
      · intro hUjt
        exact (hQ (pair j t)).mpr (Or.inl ((hV (pair j t)).mpr ⟨j, t, hjD, hRji, rfl, hUjt⟩))
    have hQ_self : ∀ t : Num M, column Q i t ↔ op i t V := by
      intro t
      constructor
      · intro hc
        rcases (hQ (pair i t)).mp hc with hmemV | ⟨t', heq, hop⟩
        · obtain ⟨j', t', _, hRji, heq, _⟩ := (hV (pair i t)).mp hmemV
          obtain ⟨rfl, _⟩ := hpair i t j' t' heq
          exact (hwo.1 i hiD hRji).elim
        · obtain ⟨_, rfl⟩ := hpair i t i t' heq
          exact hop
      · intro hop
        exact (hQ (pair i t)).mpr (Or.inr ⟨t, rfl, hop⟩)
    have hQ_through : Through D R op Q i := by
      intro j hjD hjle
      rcases hjle with hRji | rfl
      · obtain ⟨W, hW, hcolW⟩ :=
          union_stage_of_exists_through hwo hpair hext hcl hU hjD (prev_solved j hjD hRji)
        refine ⟨W, ?_, fun t => (hQ_lt j hjD hRji t).trans (hcolW t)⟩
        exact previous_congr
          (fun k hkD hRkj t =>
            (hQ_lt k hkD (hwo.2.1 k j i hkD hjD hiD hRkj hRji) t).symm)
          hW
      · refine ⟨V, ?_, hQ_self⟩
        exact previous_congr (fun k hkD hRki t => (hQ_lt k hkD hRki t).symm) hV
    exact ((hZ i).mp hiZ) ⟨Q, hQ_through⟩
  exact ⟨U, union_range hU, fun i hiD =>
    union_stage_of_exists_through hwo hpair hext hcl hU hiD (all_solved i hiD)⟩

end TR0.Glue
