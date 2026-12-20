import TR0.Lower.Gear
import Forest.Maps

/-!
# Depth-raising identities for `raiseText` on standard finite words

Standard `ℕ`-only commutation and validity laws for `raiseText i m`, which
shifts depths at or above `i` to `m + (· - i)` and renames header entries
along `Word.insert i m`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds.Forest (Scoped)
open BMSBounds.Forest.Word
open StandardCertificateTrace (below_iff)

/-- Raising distributes over word concatenation. -/
theorem raiseText_cat (i m : ℕ) (w g : Text) :
    raiseText i m (w ++ g) = raiseText i m w ++ raiseText i m g := by
  simp [raiseText, List.map_append]

/-- Every depth in `raiseText i m g` is at least `m`. -/
theorem raiseText_high (i m : ℕ) (g : Text) : high m (raiseText i m g) := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact Nat.le_add_right ..

/-- Raising preserves validity, moving the root depth from `i` to `m`. -/
theorem raiseText_valid {i m : ℕ} {g : Text} (hi : i ≤ m) (vg : ok i g) :
    ok m (raiseText i m g) := by
  have _ := hi
  cases g with
  | nil => exact ok_nil
  | cons x z =>
    obtain ⟨hx, _⟩ := ok_cons.mp vg
    exact ok_cons.mpr ⟨by simp [hx], raiseText_high i m z⟩

/-- Raising commutes with repeating a word. -/
theorem raiseText_copies (i m : ℕ) (w : Text) (n : ℕ) :
    raiseText i m (copies w n) = copies (raiseText i m w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies_succ, raiseText_cat, ih, copies_succ]

/-- Renaming along `insert i m` commutes with mixing header digits. -/
theorem raise_rename_mix (r e v i m : ℕ) :
    rename (insert i m) (mix r e v) =
      mix r (rename (insert i m) e) (rename (insert i m) v) := by
  simp [rename, mix, List.map_append, List.map_take, List.map_drop]

private theorem idx_insert_comm {i m p l : ℕ} (hi : i ≤ m) (hp : i ≤ p) (hl : p < l) (j : ℕ) :
    idx (insert i m) (idx (insert p l) j) =
      idx (insert (m + (p - i)) (m + (l - i))) (idx (insert i m) j) := by
  by_cases h1 : j < i + 1
  · have h2 : j < p + 1 := by omega
    have h3 : j < m + (p - i) + 1 := by omega
    simp only [idx_insert, h1, h2, h3, ↓reduceIte]
  · by_cases h2 : j < p + 1
    · have h3 : m + 1 + (j - (i + 1)) < m + (p - i) + 1 := by omega
      simp only [idx_insert, h1, h2, h3, ↓reduceIte]
    · have h3 : ¬ l + 1 + (j - (p + 1)) < i + 1 := by omega
      have h4 : ¬ m + 1 + (j - (i + 1)) < m + (p - i) + 1 := by omega
      simp only [idx_insert, h1, h2, h3, h4, ↓reduceIte]
      omega

private theorem idx_insert_external {i m k l : ℕ} (hk : k < i) (hl : i ≤ l) (j : ℕ) :
    idx (insert i m) (idx (insert k l) j) = idx (insert k (m + (l - i))) j := by
  by_cases h : j < k + 1
  · have h1 : j < i + 1 := by omega
    simp only [idx_insert, h, h1, ↓reduceIte]
  · have h1 : ¬ l + 1 + (j - (k + 1)) < i + 1 := by omega
    simp only [idx_insert, h, h1, ↓reduceIte]
    omega

/-- Raising a word at `i ≤ m` commutes with an internal insertion `insert p l` (`i ≤ p < l`). -/
theorem raiseText_shift {i m p l : ℕ} {w : Text}
    (hi : i ≤ m) (hp : i ≤ p) (hl : p < l) (hw : high i w) :
    raiseText i m (shift (insert p l) w) =
      shift (insert (m + (p - i)) (m + (l - i))) (raiseText i m w) := by
  have hc : idx (insert i m) ∘ idx (insert p l) =
      idx (insert (m + (p - i)) (m + (l - i))) ∘ idx (insert i m) := by
    funext j
    dsimp only [Function.comp_apply]
    exact idx_insert_comm hi hp hl j
  induction w with
  | nil => simp only [raiseText, shift, List.map_nil]
  | cons x w ih =>
    have hd : i ≤ x.1 := hw x (List.mem_cons_self ..)
    have hfst : m + (idx (insert p l) x.1 - i) =
        idx (insert (m + (p - i)) (m + (l - i))) (m + (x.1 - i)) := by
      by_cases h : x.1 < p + 1
      · have h' : m + (x.1 - i) < m + (p - i) + 1 := by omega
        simp only [idx_insert, h, h', ↓reduceIte]
      · have h' : ¬ m + (x.1 - i) < m + (p - i) + 1 := by omega
        simp only [idx_insert, h, h', ↓reduceIte]
        omega
    have hsnd : rename (insert i m) (rename (insert p l) x.2) =
        rename (insert (m + (p - i)) (m + (l - i))) (rename (insert i m) x.2) := by
      simp only [rename, digits_code, List.map_map, hc]
    have ht := ih (high_cons.mp hw).2
    simp only [raiseText, shift, act, List.map_cons] at ht ⊢
    rw [List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨hfst, hsnd⟩, ht⟩

/-- Raising a high word at `i ≤ m` commutes with `branches` at `p, l` (`i ≤ p < l`). -/
theorem raiseText_branches {i m p l : ℕ} {w : Text}
    (hi : i ≤ m) (hp : i ≤ p) (hl : p < l) (hw : high (p + 1) w) (a n : ℕ) :
    raiseText i m (branches w p l a n) =
      branches (raiseText i m w) (m + (p - i)) (m + (l - i)) (rename (insert i m) a) n := by
  induction n with
  | zero => simp only [branches_zero]
  | succ n ih =>
    rw [branches_succ, branches_succ, graft, graft, raiseText_cat]
    have hlow : high i (branches w p l a n) := (hw.branches hl a n).lower (by omega)
    rw [show raiseText i m ((l, a) :: shift (insert p l) (branches w p l a n)) =
          (m + (l - i), rename (insert i m) a) ::
            raiseText i m (shift (insert p l) (branches w p l a n)) from rfl,
        raiseText_shift hi hp hl hlow, ih]

/-- Raising a word shifted by an external insertion `insert k l` (`k < i ≤ l`) collapses to
`shift (insert k (m + (l - i)))`. -/
theorem raiseText_external {i m k l : ℕ} {b : Text}
    (hi : i ≤ m) (hk : k < i) (hl : i ≤ l) (hb : high (k + 1) b) :
    raiseText i m (shift (insert k l) b) = shift (insert k (m + (l - i))) b := by
  have _ := hi
  have hc : idx (insert i m) ∘ idx (insert k l) = idx (insert k (m + (l - i))) := by
    funext j
    dsimp only [Function.comp_apply]
    exact idx_insert_external (m := m) hk hl j
  induction b with
  | nil => simp only [raiseText, shift, List.map_nil]
  | cons x b ih =>
    have hd : k + 1 ≤ x.1 := hb x (List.mem_cons_self ..)
    have hfst : m + (idx (insert k l) x.1 - i) = idx (insert k (m + (l - i))) x.1 := by
      have h : ¬ x.1 < k + 1 := by omega
      simp only [idx_insert, h, ↓reduceIte]
      omega
    have hsnd : rename (insert i m) (rename (insert k l) x.2) =
        rename (insert k (m + (l - i))) x.2 := by
      simp only [rename, digits_code, List.map_map, hc]
    have ht := ih (high_cons.mp hb).2
    simp only [raiseText, shift, act, List.map_cons] at ht ⊢
    rw [List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨hfst, hsnd⟩, ht⟩

/-- Renaming along `insert i m` fixes every header scoped below `k ≤ i`. -/
theorem rename_of_small {e h k i : ℕ} (sc : Scoped ground h k e) (hk : k ≤ i) (m : ℕ) :
    rename (insert i m) e = e := by
  have hmap : (digits e).map (idx (insert i m)) = digits e := by
    refine List.ext_getElem (by simp) fun r hr hr' => ?_
    rw [List.getElem_map]
    cases he : (digits e)[r] with
    | zero => simp [idx_insert]
    | succ j =>
      have hm : mark e r j := by
        simp only [mark, BMSBounds.Forest.Word.get, List.getElem?_eq_getElem hr', he,
          Option.getD_some]
      have hj : j < k := (below_iff ..).mp (sc r j hm).2
      simp [idx_insert, show j + 1 < i + 1 by omega]
  simpa only [rename, hmap] using code_digits e

end TR0.LowerBound
