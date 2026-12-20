import TR0.Lower.Invert

/-!
# Collar and skip step inversion on standard finite words

Inverts `SharpStep m` across a depth-`m` collar `(m, e) :: (T ++ ...)` over a
raised word `raiseText i (m + 1) G` (`collar_step`) and over a skipped
sub-collar `(m + 1, f) :: raiseText i (m + 2) G` (`skip_step`), for standard
`ℕ` words with `i ≤ m`.
-/

namespace TR0.LowerBound

open BMSBounds.Forest.Word

private theorem sharp_under_raw {d e : ℕ} {g z : Text}
    (h : ok (d + 1) g) (nz : g ≠ []) (s : SharpStep d ((d, e) :: g) z) :
    (∃ y, SharpStep (d + 1) g y ∧ z = (d, e) :: y) ∨
    (∃ w l v n, g = w ++ [(l, v)] ∧ l = d + 1 ∧ 0 < n ∧
      (∀ k, get v k = 0) ∧ z = copies ((d, e) :: w) n) ∨
    (∃ w l v r n, g = w ++ [(l, v)] ∧ mark v r d ∧ (∀ k, r < k → get v k = 0) ∧
      d < l ∧ high (d + 1) w ∧ z = (d, e) :: branches w d l (mix r e v) n) := by
  rcases s with ⟨y, eq⟩ | ⟨p, i, f, w, l, v, eq, _, il, hi, body⟩
  · cases z with
    | nil => exact (nz (List.cons.inj eq).2).elim
    | cons x z =>
      obtain ⟨rfl, t⟩ := List.cons.inj eq
      exact .inl ⟨z, .inl ⟨y, t⟩, rfl⟩
  · cases p with
    | nil =>
      obtain ⟨same, rfl⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      rcases body with ⟨hl, hv, n, hn, rfl⟩ | ⟨r, n, hm, hhi, rfl⟩
      · exact .inr (.inl ⟨w, l, v, n, rfl, hl, hn, hv, rfl⟩)
      · exact .inr (.inr ⟨w, l, v, r, n, rfl, hm, hhi, il, hi, rfl⟩)
    | cons x p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have di : d + 1 ≤ i := (high_cons.mp (high_cat.mp h.1).2).1
      left
      rcases body with ⟨hl, hv, n, hn, rfl⟩ | ⟨r, n, hr, hhi, rfl⟩
      · exact ⟨_, .inr ⟨p, i, f, w, l, v, rfl, di, il, hi, .inl ⟨hl, hv, n, hn, rfl⟩⟩, rfl⟩
      · exact ⟨_, .inr ⟨p, i, f, w, l, v, rfl, di, il, hi, .inr ⟨r, n, hr, hhi, rfl⟩⟩, rfl⟩

private theorem split_last {w : Text} (hw : w ≠ []) :
    ∃ u x, w = u ++ [x] :=
  ⟨w.dropLast, w.getLast hw, (List.dropLast_append_getLast hw).symm⟩

private theorem append_singleton_eq {a b : Text} {x y : Point}
    (h : a ++ [x] = b ++ [y]) : a = b ∧ x = y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hr
  exact ⟨List.reverse_inj.mp hr.2, hr.1⟩

private theorem raiseText_nonempty {i k : ℕ} {G : Text} (ng : G ≠ []) :
    raiseText i k G ≠ [] := by
  cases G with
  | nil => exact (ng rfl).elim
  | cons x xs => simp [raiseText]

/-- Invert a sharpened step at level `m` across a collar `(m, e) :: (T ++ raiseText i (m + 1) G)`.
The step either acts inside `G` (via `lower_step`) or deletes the last point of `G` and repeats
the entire remaining block including the collar. -/
theorem collar_step {i m e : ℕ} {T G z : Text} (le : i ≤ m) (vT : ok (m + 1) T)
    (vg : ok i G) (ng : G ≠ [])
    (st : SharpStep m ((m, e) :: (T ++ raiseText i (m + 1) G)) z) :
    ∃ Y, SharpStep i G Y ∧
      (z = (m, e) :: (T ++ raiseText i (m + 1) Y) ∨
       ∃ n, z = copies ((m, e) :: (T ++ raiseText i (m + 1) Y)) n) := by
  have vG : ok (m + 1) (raiseText i (m + 1) G) := raiseText_valid (by omega) vg
  have nG : raiseText i (m + 1) G ≠ [] := raiseText_nonempty ng
  have hok : ok (m + 1) (T ++ raiseText i (m + 1) G) := vT.cat vG
  have hnz : T ++ raiseText i (m + 1) G ≠ [] := by simp [nG]
  rcases sharp_under_raw hok hnz st with
    ⟨y, s1, hz⟩ |
    ⟨w, l, v, n, eq, _, _, _, hz⟩ |
    ⟨w, l, v, r, n, eq, hm, _, _, _, _⟩
  · obtain ⟨y', s2, hy⟩ := SharpStep.right s1 vG nG
    obtain ⟨Y, sY, hy'⟩ := lower_step (by omega) vg s2
    exact ⟨Y, sY, .inl (by rw [hz, hy, hy'])⟩
  · obtain ⟨Y, x, hG⟩ := split_last ng
    have hsplit : (T ++ raiseText i (m + 1) Y) ++
        [(m + 1 + (x.1 - i), rename (insert i (m + 1)) x.2)] = w ++ [(l, v)] := by
      have := eq
      rw [hG, raiseText_cat] at this
      simpa [raiseText, List.append_assoc] using this
    obtain ⟨hw, _⟩ := append_singleton_eq hsplit
    exact ⟨Y, .inl ⟨x, hG⟩, .inr ⟨n, by rw [hz, hw]⟩⟩
  · obtain ⟨Y, x, hG⟩ := split_last ng
    have hsplit : (T ++ raiseText i (m + 1) Y) ++
        [(m + 1 + (x.1 - i), rename (insert i (m + 1)) x.2)] = w ++ [(l, v)] := by
      have := eq
      rw [hG, raiseText_cat] at this
      simpa [raiseText, List.append_assoc] using this
    obtain ⟨_, hlv⟩ := append_singleton_eq hsplit
    have hv : v = rename (insert i (m + 1)) x.2 := (Prod.mk.inj hlv).2.symm
    rw [hv] at hm
    obtain ⟨hlt, _⟩ := lower_mark_small (show m < m + 1 by omega) hm
    omega

/-- Invert a sharpened step at level `m` across a collar followed by a deeper sub-collar
`(m + 1, f) :: raiseText i (m + 2) G`. Outer parallel repeats and outer nested branches are
both ruled out, so the step must run inside the sub-collar at level `m + 1`. -/
theorem skip_step {i m e f : ℕ} {T G z : Text} (le : i ≤ m) (vT : ok (m + 1) T)
    (vg : ok i G) (ng : G ≠ [])
    (st : SharpStep m ((m, e) :: (T ++ (m + 1, f) :: raiseText i (m + 2) G)) z) :
    ∃ Y, SharpStep (m + 1) ((m + 1, f) :: raiseText i (m + 2) G) Y ∧
      z = (m, e) :: (T ++ Y) := by
  have _ := vg
  have vH : ok (m + 1) ((m + 1, f) :: raiseText i (m + 2) G) :=
    ok_cons.mpr ⟨rfl, (raiseText_high i (m + 2) G).lower (by omega)⟩
  have nH : ((m + 1, f) :: raiseText i (m + 2) G) ≠ [] := by simp
  have hok : ok (m + 1) (T ++ (m + 1, f) :: raiseText i (m + 2) G) := vT.cat vH
  have hnz : T ++ (m + 1, f) :: raiseText i (m + 2) G ≠ [] := by simp
  rcases sharp_under_raw hok hnz st with
    ⟨y, s1, hz⟩ |
    ⟨w, l, v, n, eq, hl, _, _, _⟩ |
    ⟨w, l, v, r, n, eq, hm, _, _, _, _⟩
  · obtain ⟨Y, sY, hy⟩ := SharpStep.right s1 vH nH
    exact ⟨Y, sY, by rw [hz, hy]⟩
  · obtain ⟨Y, x, hG⟩ := split_last ng
    have hsplit : (T ++ (m + 1, f) :: raiseText i (m + 2) Y) ++
        [(m + 2 + (x.1 - i), rename (insert i (m + 2)) x.2)] = w ++ [(l, v)] := by
      have := eq
      rw [hG, raiseText_cat] at this
      simpa [raiseText, List.append_assoc] using this
    obtain ⟨_, hlv⟩ := append_singleton_eq hsplit
    have hl' : l = m + 2 + (x.1 - i) := (Prod.mk.inj hlv).1.symm
    omega
  · obtain ⟨Y, x, hG⟩ := split_last ng
    have hsplit : (T ++ (m + 1, f) :: raiseText i (m + 2) Y) ++
        [(m + 2 + (x.1 - i), rename (insert i (m + 2)) x.2)] = w ++ [(l, v)] := by
      have := eq
      rw [hG, raiseText_cat] at this
      simpa [raiseText, List.append_assoc] using this
    obtain ⟨_, hlv⟩ := append_singleton_eq hsplit
    have hv : v = rename (insert i (m + 2)) x.2 := (Prod.mk.inj hlv).2.symm
    rw [hv] at hm
    obtain ⟨hlt, _⟩ := lower_mark_small (show m < m + 2 by omega) hm
    omega

#print axioms collar_step
#print axioms skip_step

end TR0.LowerBound
