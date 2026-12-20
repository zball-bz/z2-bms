import TR0.Lower.Forest
import Forest.Laws

/-!
# Verification of the sharpened forest laws in the standard model

Defines `sharpGround`, replacing only the `step` field of
`BMSBounds.Forest.Word.ground` with `SharpStep` while keeping every other
field (including the broad `Word.slot`) definitionally equal, and proves
`sharp_rules : ∀ h, Rules sharpGround h`.

Adapts `step.right`, `step.under`, `thread_steps`, `horizontal`, `step_law`,
and `vertical` from `.lake/packages/bms_row_bounds/bms-bounds/Forest/`
(`Split.lean`, `Unroot.lean`, `Laws.lean`).
-/

namespace TR0.LowerBound

open Encodable (encode)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (succ)
open BMSBounds.Forest
open BMSBounds.Forest.Word
open StandardCertificateTrace (below_iff)

/-- Sharpened numeric forest operations in the standard model, identical to
`BMSBounds.Forest.Word.ground` on every field except `step`. -/
def sharpGround : Ops fullModel :=
  { Word.ground with step := fun d g z => SharpStep d (Word.word g) (Word.word z) }

/-- Factoring a sharpened suffix move through an arbitrary left context,
preserving all side conditions in the residual step.
Adapted from `BMSBounds.Forest.Word.step.right` (`Forest/Split.lean`). -/
theorem SharpStep.right {d : Nat} {f g z : Text}
    (s : SharpStep d (f ++ g) z) (h : ok d g) (nz : g ≠ []) :
    ∃ y, SharpStep d g y ∧ z = f ++ y := by
  rcases s with ⟨x, eq⟩ | ⟨p, i, e, w, l, v, eq, di, il, hi, body⟩
  · obtain ⟨q, rfl, hq⟩ := divide_last eq nz
    exact ⟨q, .inl ⟨x, hq⟩, rfl⟩
  · have deep : high (d + 1) (w ++ [(l, v)]) :=
      high_cat.mpr ⟨hi.lower (by omega), high_cons.mpr ⟨by dsimp; omega, high_nil⟩⟩
    obtain ⟨q, rfl, hq⟩ := divide_high eq h nz deep
    rcases body with ⟨hl, hv, m, hm, rfl⟩ | ⟨r, m, hr, hhi, rfl⟩
    · exact ⟨_, .inr ⟨q, i, e, w, l, v, hq, di, il, hi, .inl ⟨hl, hv, m, hm, rfl⟩⟩,
        List.append_assoc ..⟩
    · exact ⟨_, .inr ⟨q, i, e, w, l, v, hq, di, il, hi, .inr ⟨r, m, hr, hhi, rfl⟩⟩,
        List.append_assoc ..⟩

/-- Inverting the addition of a root for `SharpStep`. When the redex lies
strictly inside `g`, all side conditions are preserved in the residual step;
when the new root itself is the redex, the extra side conditions are discarded
after identifying the branch.
Adapted from `BMSBounds.Forest.Word.step.under` (`Forest/Unroot.lean`). -/
theorem SharpStep.under {d e : Nat} {g z : Text}
    (h : ok (d + 1) g) (nz : g ≠ []) (s : SharpStep d ((d, e) :: g) z) :
    (∃ y, SharpStep (d + 1) g y ∧ z = (d, e) :: y) ∨
    (∃ y m, SharpStep (d + 1) g y ∧ z = copies ((d, e) :: y) m) ∨
    (∃ w l v r m, g = w ++ [(l, v)] ∧ mark v r d ∧ d < l ∧ high (d + 1) w ∧
      z = (d, e) :: branches w d l (mix r e v) m) := by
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
        rcases body with ⟨_, _, m, _, rfl⟩ | ⟨r, m, p, _, rfl⟩
        · exact .inr (.inl ⟨w, m, .inl ⟨_, rfl⟩, rfl⟩)
        · exact .inr (.inr ⟨w, l, v, r, m, rfl, p, il, hi, rfl⟩)
    | cons x p =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        have di : d + 1 ≤ i := (high_cons.mp (high_cat.mp h.1).2).1
        left
        rcases body with ⟨hl, hv, m, hm, rfl⟩ | ⟨r, m, hr, hhi, rfl⟩
        · exact ⟨_, .inr ⟨p, i, f, w, l, v, rfl, di, il, hi, .inl ⟨hl, hv, m, hm, rfl⟩⟩, rfl⟩
        · exact ⟨_, .inr ⟨p, i, f, w, l, v, rfl, di, il, hi, .inr ⟨r, m, hr, hhi, rfl⟩⟩, rfl⟩

/-- Thread witness for `sharpGround`, using a sharp deletion step at time `0`
and reusing the old `Word.slot` steps afterwards.
Adapted from `BMSBounds.Forest.Word.thread_steps` (`Forest/Unroot.lean`). -/
theorem sharp_thread_steps {d e : Nat} (w : Text) (l v r m : Nat) (p : mark v r d)
    (dl : d < l) (h : high (d + 1) w) :
    Thread sharpGround d e (encode (w ++ [(l, v)]))
      (encode ((d, e) :: branches w d l (mix r e v) m)) := by
  let F := branches w d l (mix r e v)
  refine ⟨timeCode m F, m, ?_, ?_, ?_⟩
  · change SharpStep (d + 1) (word (encode (w ++ [(l, v)])))
      (word (Word.ground.atTime (timeCode m F) (0 : Nat)))
    rw [time_read (Nat.zero_le m), word_code, word_code]
    exact .inl ⟨(l, v), rfl⟩
  · dsimp only [sharpGround]
    rw [time_read (le_refl m)]
    change encode ((d, e) :: word (encode (F m))) = _
    rw [word_code]
  · intro k hk
    have lt := (below_iff ..).mp hk
    dsimp only [sharpGround]
    change Word.ground.hole _ _ _ _ (Word.ground.atTime (timeCode m F) ((k : Nat) + 1))
    rw [time_read lt, time_read lt.le]
    simp only [Word.ground, word_code]
    exact ⟨w, l, v, r, rfl, p, h.branches dl _ _, branches_succ ..⟩

/-- Horizontal forest laws for `sharpGround`, reusing all non-`step` fields
from `BMSBounds.Forest.Word.horizontal`.
Adapted from `BMSBounds.Forest.Word.horizontal` (`Forest/Split.lean`). -/
theorem sharp_horizontal : Horizontal sharpGround where
  empty := Word.horizontal.empty
  join := Word.horizontal.join
  right := Word.horizontal.right
  node := Word.horizontal.node
  stop := by
    intro d z s
    simp only [sharpGround, Word.ground, word_code] at s
    exact Word.no_step d (word z) s.toStep
  stopHole := Word.horizontal.stopHole
  step := by
    intro d f g z _ vg nz s
    simp only [sharpGround, Word.ground, word_code] at s
    obtain ⟨y, mv, eq⟩ := SharpStep.right s vg (word_ne nz)
    refine ⟨encode y, ?_⟩
    simp only [sharpGround, Word.ground, word_code]
    exact ⟨mv, mv.valid vg, (code_word z).symm.trans (congrArg encode eq)⟩
  hole := Word.horizontal.hole

/-- Root-inversion step law for `sharpGround`.
Adapted from `BMSBounds.Forest.Word.step_law` (`Forest/Laws.lean`). -/
theorem sharp_step_law {d e g z : Nat} (h : ok (d + 1) (word g)) (nz : word g ≠ [])
    (s : SharpStep d ((d, e) :: word g) (word z)) :
    (∃ y, sharpGround.step (succ d) g y ∧ sharpGround.valid (succ d) y ∧
      z = sharpGround.node d e y) ∨
    (∃ y, sharpGround.step (succ d) g y ∧ sharpGround.valid (succ d) y ∧
      Copies sharpGround (sharpGround.node d e y) z) ∨
    Thread sharpGround d e g z := by
  rcases SharpStep.under h nz s with
    ⟨y, t, r⟩ | ⟨y, m, t, r⟩ | ⟨w, l, v, r, m, eq, p, dl, hw, wz⟩
  · refine .inl ⟨encode y, ?_, ?_, ?_⟩
    · change SharpStep (d + 1) (word g) (word (encode y))
      rwa [word_code]
    · change ok (d + 1) (word (encode y))
      rw [word_code]
      exact t.valid h
    · dsimp only [sharpGround]
      rw [node_code]
      exact (code_word z).symm.trans (congrArg encode r)
  · refine .inr (.inl ⟨encode y, ?_, ?_, ?_⟩)
    · change SharpStep (d + 1) (word g) (word (encode y))
      rwa [word_code]
    · change ok (d + 1) (word (encode y))
      rw [word_code]
      exact t.valid h
    · dsimp only [sharpGround]
      rw [node_code, ← code_word z, r]
      exact copy_steps _ _
  · right; right
    rw [← code_word g, eq, ← code_word z, wz]
    exact sharp_thread_steps w l v r m p dl hw

/-- Vertical forest laws for `sharpGround`, reusing `plug`, `hole`, and
`holeValid` from `BMSBounds.Forest.Word.vertical`.
Adapted from `BMSBounds.Forest.Word.vertical` (`Forest/Laws.lean`). -/
theorem sharp_vertical (h : Nat) : Vertical sharpGround h where
  singleton := by
    intro d f z s
    change SharpStep d (word (Word.ground.node d f Word.ground.nil)) (word z) at s
    rw [word_node, word_nil] at s
    exact (code_word z).symm.trans (congrArg encode (Word.single s.toStep))
  plug := (Word.vertical h).plug
  hole := (Word.vertical h).hole
  step := by
    intro d f g z hv nz s
    change SharpStep d (word (Word.ground.node d f g)) (word z) at s
    rw [word_node] at s
    exact sharp_step_law hv (word_ne nz) s
  stepValid := fun a s => SharpStep.valid s a
  holeValid := (Word.vertical h).holeValid

/-- Transfer `BMSBounds.Forest.Word.maps` directly to `sharpGround`, since
every field of `Maps` depends only on the unchanged operations. -/
theorem sharp_maps (h : Nat) : Maps sharpGround h :=
  let M := Word.maps h
  ⟨M.ident, M.comp, M.endAt, M.before, M.atZero, M.extend,
   M.valid, M.nil, M.nonempty, M.join, M.node⟩

/-- The sharpened forest operations satisfy all `Rules` in the standard model
for every header height `h`. -/
theorem sharp_rules (h : Nat) : Rules sharpGround h :=
  ⟨sharp_maps h, sharp_horizontal, sharp_vertical h⟩

end TR0.LowerBound
