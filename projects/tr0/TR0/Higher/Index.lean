import Ramified.Witnesses
import Forest.Columns

/-!
Generalizes `BMSBounds.RelativeChains.universal` from
`.lake/packages/bms_row_bounds/bms-bounds/RelativeChains/Universal.lean`
from eligible coded models (`owns a`) to arbitrary `Rich (bits X) A` domains,
and packages uniform universal probe naming as `Indexed` with saturation
agreement (`Indexed.agree`).
-/

namespace TR0.Higher
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num Real pair zero below)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part Matrix FilterTest ArithmeticMatrix ArithmeticFilter)
open RelativeChains (Domain Program Cert bitAt matrixCode filterCode unroll)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- A numerical parameter denoted by a closed arithmetic term in every context. -/
def Denoted (d : Num M) : Prop :=
  ∀ C : ColumnDescent.Context M, C.Tm (fun _ => d)

private theorem cert_available (hm : Theory.Models M (BMSBounds.theory n))
    {X : Bits M} {A : Domain M} (r : Rich X A)
    {p v : Bits M} (ap : A p) (av : A v) (a : Program) :
    ∃ F D, A F ∧ A D ∧ Cert X p v F D (a.code M) := by
  let rel : Matrix M := fun u q w =>
    Cert X (fst q) (snd q) (fst w) (snd w) u
  have ar : ArithmeticMatrix X rel := by
    intro C u q w _ t s e
    unfold rel fst snd
    repeat' with_reducible (first | apply RelativeChains.certAr | col_atom)
  obtain ⟨F, D, pF, pD, hc⟩ := available hm (r.real r.seed) (r.real ap) (r.real av) a
  have hpack : rel (a.code M) (mix p v) (mix F D) := by
    simpa only [rel, fst_mix hm, snd_mix hm] using hc
  obtain ⟨w, aw, hw⟩ := r.choose (r.join ap av) ar (a.code M)
    ⟨mix F D, present_mix hm pF pD, hpack⟩
  refine ⟨fst w, snd w, r.project hm aw (number M 0), r.project hm aw (number M 1), ?_⟩
  simpa only [rel, fst_mix hm, snd_mix hm] using hw

/-- Generalizes `BMSBounds.RelativeChains.universal` from eligible coded models
to arbitrary `Rich (bits X) A` domains. -/
theorem probe_universal (hm : Theory.Models M (BMSBounds.theory n)) {X : Real M} (k : Nat)
    (ok : Matrix M) (ban : FilterTest M)
    (hok : ArithmeticMatrix (bits X) ok) (hban : ArithmeticFilter (bits X) ban) :
    ∃ d, Denoted d ∧ ∀ (A : Domain M), Rich (bits X) A → ∀ b p, A p →
      (probe (bits X) A (k + 1) (number M k) (pair d b) p ↔
        ∃ v, A v ∧ ok b p v ∧ ∀ l, below l (number M k) → ∀ j i e,
          ban b p v l j i e → ¬ probe (bits X) A (k + 1) l e (part (part v j) i)) := by
  obtain ⟨f, good⟩ := matrixCode hm hok
  obtain ⟨g, bad⟩ := filterCode hm hban
  refine ⟨pair (f.code M) (g.code M),
    fun C => (BMSBounds.Forest.codeTm C f).pair (BMSBounds.Forest.codeTm C g),
    fun A r b p ap => ?_⟩
  have pp := r.real ap
  have small : below (number M k) (number M (k + 1)) :=
    (FiniteLabels.below_succ hm _ _).mpr (.inr rfl)
  simp only [probe_tests hm r (k + 1)]
  rw [unroll hm small]
  constructor
  · rintro ⟨f', g', b', eq, v, av, F, _, D, _, G, _, E, _, cert, cert', yes, filters⟩
    obtain ⟨pairEq, rfl⟩ := FragmentPairing.injective hm eq
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm pairEq
    have pv := r.real av
    unfold bitAt at yes filters
    rw [f.sound hm cert] at yes
    rw [g.sound hm cert'] at filters
    exact ⟨v, av, (good _ _ _ pp pv _).mp yes, fun l lk j i e be =>
      filters l lk j i e ((bad _ _ _ pp pv l j i e _).mpr be)⟩
  · rintro ⟨v, av, yes, filters⟩
    have pv := r.real av
    obtain ⟨F, D, aF, aD, cert⟩ := cert_available hm r ap av f
    obtain ⟨G, E, aG, aE, cert'⟩ := cert_available hm r ap av g
    refine ⟨_, _, _, rfl, v, av, F, aF, D, aD, G, aG, E, aE, cert, cert', ?_, ?_⟩
    · unfold bitAt
      rw [f.sound hm cert]
      exact (good _ _ _ pp pv _).mpr yes
    · intro l lk j i e be
      unfold bitAt at be
      rw [g.sound hm cert'] at be
      exact filters l lk j i e ((bad _ _ _ pp pv l j i e _).mp be)

abbrev Query (M : Structure.{0,0,0,0} sig) :=
  RelativeChains.Domain M → Num M → Bits M → Prop

def Indexed (X : Real M) (k : Nat) (Q : Query M) : Prop :=
  ∃ d, Denoted d ∧ ∀ A, Rich (bits X) A → ∀ b p, A p →
    (probe (bits X) A (k + 1) (number M k) (pair d b) p ↔ Q A b p)

theorem Indexed.agree (hm : Theory.Models M (BMSBounds.theory n))
    {X : Real M} {k H : Nat} {Q : Query M} {A B : Domain M} {b : Num M} {p : Bits M}
    (iq : Indexed X k Q) (sa : Saturates (bits X) H B A)
    (ar : Rich (bits X) A) (bx : B (bits X)) (bp : B p) (le : k + 1 ≤ H) :
    Q B b p ↔ Q A b p := by
  obtain ⟨d, _, hd⟩ := iq
  have br : Rich (bits X) B := sa.rich hm ar bx
  rw [← hd B br b p bp, ← hd A ar b p (sa.1 bp)]
  have h := sa.agree hm le bp (slot 0 (zero M)) (number M k) (pair d b)
  rwa [arg_id hm p] at h

end TR0.Higher
