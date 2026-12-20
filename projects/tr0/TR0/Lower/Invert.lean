import TR0.Lower.Boost
import TR0.Lower.SharpLaws

/-!
# Lowering sharpened steps and slots along `raiseText`

Inverts `SharpStep m (raiseText i m w) z` and `slot (raiseText i m w) k e b z`
back down to level `i` for standard finite words satisfying `Word.ok i w` with
`i ≤ m`.
-/

namespace TR0.LowerBound

open BMSBounds.Forest
open BMSBounds.Forest.Word

private def raisePt (i m : ℕ) (x : Point) : Point :=
  (m + (x.1 - i), rename (insert i m) x.2)

private theorem raiseText_eq_map (i m : ℕ) (w : Text) :
    raiseText i m w = w.map (raisePt i m) := rfl

private theorem raiseText_append_singleton_inv {i m : ℕ} {w u' : Text} {x' : Point}
    (eq : raiseText i m w = u' ++ [x']) :
    ∃ u x, w = u ++ [x] ∧ u' = raiseText i m u ∧ x' = raisePt i m x := by
  rw [raiseText_eq_map] at eq
  obtain ⟨u, t, hw, hu, ht⟩ := List.map_eq_append_iff.mp eq
  cases t with
  | nil => simp at ht
  | cons x t' =>
    cases t' with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht
      exact ⟨u, x, hw, hu.symm, ht.symm⟩
    | cons y ys => simp at ht

private theorem raiseText_cons_inv {i m : ℕ} {w u' : Text} {x' : Point}
    (eq : raiseText i m w = x' :: u') :
    ∃ x u, w = x :: u ∧ x' = raisePt i m x ∧ u' = raiseText i m u := by
  cases w with
  | nil => simp [raiseText] at eq
  | cons x u =>
    simp only [raiseText_eq_map, List.map_cons, List.cons.injEq] at eq
    exact ⟨x, u, rfl, eq.1.symm, eq.2.symm⟩

/-- `idx (insert i m)` reflects and preserves `0`. -/
theorem idx_insert_eq_zero (i m j : ℕ) : idx (insert i m) j = 0 ↔ j = 0 := by
  rw [idx_insert]
  split <;> omega

/-- Renaming along `insert i m` reflects and preserves zero header entries. -/
theorem get_raise_eq_zero (i m v k : ℕ) :
    get (rename (insert i m) v) k = 0 ↔ get v k = 0 := by
  rw [get_rename (by simp [idx_insert]), idx_insert_eq_zero]

/-- Lowering a mark at a raised depth `m + (p - i)` (`i ≤ m`, `i ≤ p`). -/
theorem lower_mark {i m v r p : ℕ} (hi : i ≤ m) (hp : i ≤ p)
    (hm : mark (rename (insert i m) v) r (m + (p - i))) : mark v r p := by
  unfold mark at hm ⊢
  rw [get_rename (by simp [idx_insert])] at hm
  cases h : get v r with
  | zero =>
    rw [h, (idx_insert_eq_zero i m 0).mpr rfl] at hm
    cases hm
  | succ j =>
    rw [h, idx_insert] at hm
    split at hm <;> omega

/-- A mark at depth `k < m` in a renamed header comes from `k < i` unchanged. -/
theorem lower_mark_small {i m v r k : ℕ} (hk : k < m)
    (hm : mark (rename (insert i m) v) r k) : k < i ∧ mark v r k := by
  unfold mark at hm ⊢
  rw [get_rename (by simp [idx_insert])] at hm
  cases h : get v r with
  | zero =>
    rw [h, (idx_insert_eq_zero i m 0).mpr rfl] at hm
    cases hm
  | succ j =>
    rw [h, idx_insert] at hm
    split at hm <;> exact ⟨by omega, by omega⟩

/-- Lowering a sharpened forest step from `raiseText i m w` back to `w`. -/
theorem lower_step {i m : ℕ} {w z : Text} (le : i ≤ m) (ok : Word.ok i w)
    (s : SharpStep m (raiseText i m w) z) :
    ∃ y, SharpStep i w y ∧ z = raiseText i m y := by
  rcases s with ⟨x', eq⟩ | ⟨p', d', e', u', l', v', eq, _, dl', hu', body⟩
  · obtain ⟨y, x, hw, hz, _⟩ := raiseText_append_singleton_inv eq
    exact ⟨y, .inl ⟨x, hw⟩, hz⟩
  · rw [raiseText_eq_map] at eq
    obtain ⟨p, rest, hwp, hp', hrest⟩ := List.map_eq_append_iff.mp eq
    rw [← raiseText_eq_map] at hp'
    obtain ⟨⟨d, e⟩, tail, hrt, hde, htail⟩ := raiseText_cons_inv hrest
    obtain ⟨u, ⟨l, v⟩, htu, hu, hlv⟩ := raiseText_append_singleton_inv htail.symm
    have hde' := Prod.mk.inj hde
    have hlv' := Prod.mk.inj hlv
    have hd' : d' = m + (d - i) := hde'.1
    have he' : e' = rename (insert i m) e := hde'.2
    have hl' : l' = m + (l - i) := hlv'.1
    have hv' : v' = rename (insert i m) v := hlv'.2
    have hw : w = p ++ (d, e) :: (u ++ [(l, v)]) := by
      rw [hwp, hrt, htu]
    have hmem_d : (d, e) ∈ w := by rw [hw]; simp
    have hmem_l : (l, v) ∈ w := by rw [hw]; simp
    have di : i ≤ d := ok.1 (d, e) hmem_d
    have il_i : i ≤ l := ok.1 (l, v) hmem_l
    have dl : d < l := by omega
    have h_u : high (d + 1) u := by
      intro x hx
      have hx_i : i ≤ x.1 := ok.1 x (by rw [hw]; simp [hx])
      have hx' : d' + 1 ≤ m + (x.1 - i) :=
        hu' (raisePt i m x) (by rw [hu, raiseText_eq_map]; exact List.mem_map_of_mem hx)
      omega
    rcases body with ⟨hl_eq, hv_zero, n, hn, hz⟩ | ⟨r, n, hmark', hv_zero, hz⟩
    · have hl_d : l = d + 1 := by omega
      have hv_z : ∀ k, get v k = 0 := fun k => by
        rw [hv'] at hv_zero
        exact (get_raise_eq_zero i m v k).mp (hv_zero k)
      refine ⟨p ++ copies ((d, e) :: u) n,
        .inr ⟨p, d, e, u, l, v, hw, di, dl, h_u, .inl ⟨hl_d, hv_z, n, hn, rfl⟩⟩, ?_⟩
      rw [hz, raiseText_cat, raiseText_copies, ← hp']
      have hcons : raiseText i m ((d, e) :: u) = (d', e') :: u' := by
        simp [raiseText_eq_map, raisePt, ← hd', ← he', hu]
      rw [hcons]
    · rw [hv', hd'] at hmark'
      have hmark : mark v r d := lower_mark le di hmark'
      have hv_z : ∀ k, r < k → get v k = 0 := fun k hk => by
        rw [hv'] at hv_zero
        exact (get_raise_eq_zero i m v k).mp (hv_zero k hk)
      refine ⟨p ++ (d, e) :: branches u d l (mix r e v) n,
        .inr ⟨p, d, e, u, l, v, hw, di, dl, h_u, .inr ⟨r, n, hmark, hv_z, rfl⟩⟩, ?_⟩
      rw [hz, raiseText_cat, ← hp']
      have hcons : raiseText i m ((d, e) :: branches u d l (mix r e v) n) =
          (d', e') :: raiseText i m (branches u d l (mix r e v) n) := by
        simp [raiseText_eq_map, raisePt, ← hd', ← he']
      rw [hcons, raiseText_branches le di dl h_u (mix r e v) n,
          raise_rename_mix, ← hd', ← hl', ← he', ← hv', hu]

/-- Lowering an external slot at `k < m` on `raiseText i m w` forces `k < i`
and produces a matching slot on `w`. -/
theorem lower_slot {i m k e h : ℕ} {w b z : Text} (le : i ≤ m) (ok : Word.ok i w)
    (lt : k < m) (sc : Scoped ground h k e) (s : slot (raiseText i m w) k e b z) :
    k < i ∧ ∃ y, slot w k e b y ∧ z = raiseText i m y := by
  obtain ⟨u', l', v', r, eq, hmark', hb, hz⟩ := s
  obtain ⟨u, ⟨l, v⟩, hw, hu, hlv⟩ := raiseText_append_singleton_inv eq
  have hlv' := Prod.mk.inj hlv
  have hl' : l' = m + (l - i) := hlv'.1
  have hv' : v' = rename (insert i m) v := hlv'.2
  rw [hv'] at hmark'
  obtain ⟨hk, hmark⟩ := lower_mark_small lt hmark'
  have hl_i : i ≤ l := ok.1 (l, v) (by rw [hw]; simp)
  refine ⟨hk, graft u k l (mix r e v) b, ⟨u, l, v, r, hw, hmark, hb, rfl⟩, ?_⟩
  rw [hz, graft, graft, raiseText_cat]
  have hcons : raiseText i m ((l, mix r e v) :: shift (insert k l) b) =
      (m + (l - i), rename (insert i m) (mix r e v)) ::
        raiseText i m (shift (insert k l) b) := rfl
  rw [hcons, ← hu, raise_rename_mix, rename_of_small sc hk.le m,
      raiseText_external le hk hl_i hb, ← hl', ← hv']

#print axioms lower_step
#print axioms lower_slot

end TR0.LowerBound
