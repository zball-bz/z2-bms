import TR0.Lower.Append
import TR0.Lower.Front
import TR0.Lower.Project

/-!
# Tail-box move inversion and inductiveness

Defines `BaseCase` (front-appending across all layouts) and `TailCase`
(tail-box-appending across all layouts), proves one-step move inversion
`tail_move`, and establishes `tail_inductive` reducing `InductiveOn` for
`TailCase` to `BaseCase` and `appends_of_moves`.

Note: `E.laws.ver.hole` in the external-call branch of `tail_move` requires
`D.join (J.strip d u) (J.boost (succ d) (succ (succ d)) H) ≠ D.nil`. That
nonemptiness is not derivable from `E`, `vec`, `rst`, `col`, `bat`, and `ne`
alone (an abstract monoid model can cancel `a_d * b_d = nil` on depth `≥ 2`
while keeping `D.node` nonempty and a depth-`1` hole on `node 1 (bar 0) nil`),
so `tail_move` and `tail_inductive` take the minimal hypothesis
`jnz : ∀ d f g, D.valid d f → D.valid d g → g ≠ D.nil → D.join f g ≠ D.nil`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real succ)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits Present Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {h : Nat}

/-- Every front over a layout of `(a, A, w)` preserves permissions under
horizontal join. -/
def BaseCase (D : Ops M) (J : Gear M) {X : Real M} (L : Language (bits X) h)
    (P : Calls M) (t : TR0.Order.Tape M) (a A : Bits M) (w : Num M) : Prop :=
  ∀ d p u, Stack L A (succ d) p → Layout D J L t a A d p w u →
    ∀ Z, front D J d u = Z → Appends D P A d p Z

/-- Family of suffixes `H` whose tail box behind any layout front of
`(a, A, w)` preserves permissions under horizontal join. -/
def TailCase (D : Ops M) (J : Gear M) {X : Real M} (L : Language (bits X) h)
    (P : Calls M) (t : TR0.Order.Tape M) (a A : Bits M) (w : Num M) : Family M :=
  fun j p H => ∀ d, j = succ d → ∀ u, Layout D J L t a A d p w u →
    ∀ Z, tailBox D J d u H = Z → Appends D P A d p Z

/-- Invert a one-step move on a nonempty tail box back to a move on its suffix
`H`, possibly followed by `Copies` repetition of the resulting tail box. -/
theorem tail_move {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {d p w u H z : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (col : Collar D J h)
    (jnz : ∀ d f g, D.valid d f → D.valid d g → g ≠ D.nil → D.join f g ≠ D.nil)
    (hl : Layout D J L t a A d p w u)
    (hH : D.valid (succ d) H) (hne : H ≠ D.nil)
    (mv : Move D L P A (succ d) p (tailBox D J d u H) z) :
    ∃ Y, Move D L P A (succ d) p H Y ∧
      (z = tailBox D J d u Y ∨ Copies D (tailBox D J d u Y) z) := by
  have hu : D.valid (succ (succ d)) (J.strip d u) := Layout.valid E vec rst hl
  have hb : D.valid (succ (succ d)) (J.boost (succ d) (succ (succ d)) H) :=
    rst.valid (succ d) (succ (succ d)) H (ltNext E.model (succ d)) hH
  have hbn : J.boost (succ d) (succ (succ d)) H ≠ D.nil :=
    rst.nonempty (succ d) (succ (succ d)) H hne
  rcases mv with st | ⟨k, w0, e, b, hk, sw, sc, fit, yes, good, plug⟩
  · obtain ⟨Y, hY, hcase⟩ := col.step (succ d) (succ d) (J.bar d) (J.strip d u) H z
      (ltNext E.model (succ d)) hu hH hne st
    exact ⟨Y, Or.inl hY, hcase⟩
  · have hjv : D.valid (succ (succ d))
        (D.join (J.strip d u) (J.boost (succ d) (succ (succ d)) H)) :=
      E.laws.hor.join hu hb
    have hjn : D.join (J.strip d u) (J.boost (succ d) (succ (succ d)) H) ≠ D.nil :=
      jnz (succ (succ d)) _ _ hu hb hbn
    obtain ⟨y1, hy1, _, hz1⟩ := E.laws.ver.hole hjv hjn plug
    obtain ⟨y2, hy2, _, hy1eq⟩ := E.laws.hor.hole hu hb hbn (ltLift E.model hk) hy1
    obtain ⟨_, Y, hY, hy2eq⟩ := col.hole (succ d) (succ (succ d)) k e b H y2
      (ltNext E.model (succ d)) hH (ltLift E.model hk) sc hy2
    refine ⟨Y, Or.inr ⟨k, w0, e, b, hk, sw, sc, fit, yes, good, hY⟩, Or.inl ?_⟩
    rw [hz1, hy1eq, hy2eq]
    rfl

/-- `TailCase` is inductive on `A` whenever `BaseCase` holds. -/
theorem tail_inductive {X : Real M} {D : Ops M} [Readable D] {J : Gear M}
    {L : Language (bits X) h} {P : Calls M} {t : TR0.Order.Tape M}
    {a A : Bits M} {w : Num M}
    (E : System D L P) (vec : Vectors D J t) (rst : Restrict D J)
    (col : Collar D J h) (bat : Batch D J t)
    (ne : ∀ d f g, D.node d f g ≠ D.nil)
    (jnz : ∀ d f g, D.valid d f → D.valid d g → g ≠ D.nil → D.join f g ≠ D.nil)
    (pA : Present A) (base : BaseCase D J L P t a A w) :
    InductiveOn D L P A (TailCase D J L P t a A w) := by
  rintro j p H s vH ready d rfl u hl Z rfl
  by_cases emp : H = D.nil
  · rw [emp, tailBox_nil E rst d u]
    exact base d p u s hl _ rfl
  have vZ : D.valid (succ d) (tailBox D J d u H) :=
    Layout.tail_valid E vec rst hl vH
  have neZ : tailBox D J d u H ≠ D.nil := ne (succ d) _ _
  refine appends_of_moves E pA s vZ neZ ?_
  intro m q e sq al Y mv
  obtain ⟨v, hlv, hmv⟩ := Layout.weaken E vec rst hl al
  have hv_strip : D.valid (succ (succ d)) (J.strip d u) :=
    Layout.valid E vec rst hl
  have htm : D.move e (tailBox D J d u H) = tailBox D J m v (D.move e H) :=
    tailBox_move E rst al.1 hv_strip vH hmv
  rw [htm] at mv
  have vmH : D.valid (succ m) (D.move e H) := E.laws.maps.valid al.1 vH
  have nemH : D.move e H ≠ D.nil := E.laws.maps.nonempty al.1 vH emp
  obtain ⟨H', hH', hcase⟩ := tail_move E vec rst col jnz hlv vmH nemH mv
  have appH' : Appends D P A m q (tailBox D J m v H') :=
    ready (succ m) q e (D.move e H) sq al rfl H' hH' m rfl v hlv _ rfl
  rcases hcase with rfl | copies
  · exact appH'
  · have vH' : D.valid (succ m) H' := move_valid E vmH hH'
    have vtH' : D.valid (succ m) (tailBox D J m v H') :=
      Layout.tail_valid E vec rst hlv vH'
    exact Appends.copies E bat pA vtH' appH' copies

end TR0.LowerBound
