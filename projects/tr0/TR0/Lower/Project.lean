import TR0.Lower.Support
import TR0.Lower.Graph

/-!
# Projecting external calls onto a slice and updating support records

Proves validity preservation for `Move` (`move_valid`), projection of an
external hole call on a host stack down to a prefix slice (`project_call`),
and the combined routing and boosted-support update (`support_update`).
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real below succ)
open BMSBounds.ColumnDescent (Bits bits Language)
open BMSBounds.Forest

variable {M : Uniform.Model} {h : Nat}

/-- A forest move preserves validity at the current stack depth. -/
theorem move_valid {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {a : Bits M} {i w G z : Num M}
    (E : System D L P) (hG : D.valid i G) (mv : Move D L P a i w G z) :
    D.valid i z := by
  rcases mv with st | ⟨k, w0, e, b, _, _, _, _, _, _, hl⟩
  · exact E.laws.ver.stepValid hG st
  · exact E.laws.ver.holeValid hG hl

/-- An external call on the host stack `(A, succ d, p)` below `i` projects to
a `Move` on the prefix slice `(a, i, w)` using `Slice.agree` and `Scoped`. -/
theorem project_call {X : Real M} {D : Ops M} {L : Language (bits X) h} {P : Calls M}
    {a A : Bits M} {d p i w k w0 e b G z : Num M}
    (E : System D L P)
    (s : Stack L A (succ d) p) (hi : below i (succ d))
    (htip : label A (succ d) p i = a) (sl : Slice A (succ d) p i w)
    (hk : below k i) (sw : Slice A (succ d) p (succ k) w0)
    (sc : Scoped D h k e)
    (fit : Fits D L A (succ d) p e (label A (succ d) p (succ k)))
    (yes : P (label A (succ d) p (succ k)) k w0 b)
    (good : D.valid (succ k) b) (plug : D.hole G k e b z) :
    Move D L P a i w G z := by
  have _ := s
  have _ := hi
  have agree : ∀ {j}, below j (succ i) → label a i w j = label A (succ d) p j := by
    intro j hj
    rw [← htip]
    exact sl.agree E.model hj
  have hsk : below (succ k) (succ i) := (succLt E.model).mpr hk
  have hlk : label a i w (succ k) = label A (succ d) p (succ k) := agree hsk
  refine Or.inr ⟨k, w0, e, b, hk, ?_, sc, ?_, ?_, good, plug⟩
  · intro j hj
    have hji : below j (succ i) := BMSBounds.FragmentPairing.below_trans E.model hj hsk
    rw [hlk, sw j hj, agree hji]
  · intro c j he
    have hjk : below j k := (sc c j he).2
    have hji : below j i := BMSBounds.FragmentPairing.below_trans E.model hjk hk
    have hsj : below (succ j) (succ i) := (succLt E.model).mpr hji
    refine ⟨hji, ?_⟩
    rw [agree hsj, hlk]
    exact (fit c j he).2
  · rw [hlk]
    exact yes

/-- A `Move` on a weakened forest at a prefix slice `(a, i, w)` induces a
`route` step from `arg b v f` to `arg i w z` and preserves boosted `Support`
over the host stack `(A, succ d, p)`. -/
theorem support_update {X : Real M} {D : Ops M} {J : Gear M}
    {L : Language (bits X) h} {P : Calls M}
    {a A : Bits M} {d p i w b v f e z : Num M}
    (E : System D L P)
    (s : Stack L A (succ d) p) (hi : below i (succ d))
    (htip : label A (succ d) p i = a) (sl : Slice A (succ d) p i w)
    (sw : Stack L a i w) (al : Along D a b v i w e)
    (vf : D.valid b f) (mv : Move D L P a i w (D.move e f) z) :
    route D L P a (arg b v f) (arg i w z) ∧
      Support D J L a A d p (arg i w z) (J.boost i (succ (succ (succ d))) z) := by
  have _ := s
  refine ⟨⟨b, v, f, i, w, e, D.move e f, z, rfl, rfl, sw, al, rfl, mv⟩, ?_⟩
  have hz : D.valid i z := move_valid E (E.laws.maps.valid al.1 vf) mv
  obtain ⟨ei, hei, hidx, hmv⟩ := E.laws.maps.ident i
  refine ⟨i, w, z, i, ei, z, rfl, sw, hz, hi, htip, hei, ?_, hmv z, rfl⟩
  intro j hj l hl
  rw [← hl, hidx j, ← htip]
  exact sl.agree E.model (ltLift E.model hj)

end TR0.LowerBound
