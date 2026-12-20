import TR0.Higher.Decode
import TR0.Lower.Access

/-!
# Stage models decoded from product-order jump recursion solutions

Given a solution `F` to the jump recursion along `(blocks D, blockOrder R)`
with `P ∈ K.dom`, a block index `i ∈ D`, and captured cuts at every substep
`(i, m)`, proves `stage_data`: the decoded stage model `stage F i` owns
`bits X`, `P`, and the initial cut `slice (blocks D) (blockOrder R) F (pair i 0)`,
and is `(d + 2)`-saturated inside `Captured X K d H`. No assumption is made
that `F ∈ K.dom`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair zero succ below)
open FormalEndpoint (number)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits part owns)
open BMSBounds.RelativeChains (Domain)
open TR0.LowerBound (rich_compl)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {X : Real M} {K : Catalogue M} {d H : Nat}

private theorem inputAt_slot0 (hm : Theory.Models M (BMSBounds.theory n))
    (Y P V : Bits M) :
    inputAt Y P V (slot 0 (zero M)) = mix Y P := by
  funext z
  apply propext
  unfold inputAt
  constructor
  · rintro (⟨_, h⟩ | ⟨e, _⟩ | ⟨_, _, e, _⟩)
    · exact h
    · cases (disjoint hm e).1
    · cases (disjoint hm e).1
  · intro h
    exact Or.inl ⟨rfl, h⟩

private theorem inputAt_slot1 (hm : Theory.Models M (BMSBounds.theory n))
    (Y P V : Bits M) :
    inputAt Y P V (slot 1 (zero M)) = mix V V := by
  funext z
  apply propext
  unfold inputAt
  constructor
  · rintro (⟨e, _⟩ | ⟨_, h⟩ | ⟨_, _, e, _⟩)
    · cases (disjoint hm e).1
    · exact h
    · cases (disjoint hm e).1
  · intro h
    exact Or.inr (Or.inl ⟨rfl, h⟩)

private theorem inputAt_slot2 (hm : Theory.Models M (BMSBounds.theory n))
    (Y P V : Bits M) (r k : Num M) :
    inputAt Y P V (slot 2 (pair r k)) = fun z => ¬ V (pair r (pair k z)) := by
  funext z
  apply propext
  unfold inputAt
  constructor
  · rintro (⟨e, _⟩ | ⟨e, _⟩ | ⟨r', k', e, h⟩)
    · cases (disjoint hm e).1
    · cases (disjoint hm e).1
    · obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm (disjoint hm e).2
      exact h
  · intro h
    exact Or.inr (Or.inr ⟨r, k, rfl, h⟩)

private theorem task_slot1_iff (hm : Theory.Models M (BMSBounds.theory n))
    (Y : Bits M) (h : Nat) (A : Domain M) (x y : Bits M) (j : Num M) (w : Bits M) :
    Task Y h A x y (slot 1 j) w ↔ w = part x j := by
  constructor
  · intro t
    exact t.2.1 j rfl
  · rintro rfl
    refine ⟨fun e => ?_, fun j' e => ?_, fun _ e => ?_, fun _ _ _ e => ?_⟩
    all_goals try cases (disjoint hm e).1
    exact congrArg (part x) (disjoint hm e).2

private theorem answer_eq_jump (hm : Theory.Models M (BMSBounds.theory n))
    {D R P F : Bits M} {i : Num M}
    (sol : Solves K (bits X) d (blocks D) (blockOrder R) P F)
    (hi : D i) (l x y b : Num M) :
    answer F i l (key x y b) =
      fun k => jump K (bits X) d P
        (slice (blocks D) (blockOrder R) F (pair i l)) (pair (key x y b) k) := by
  funext k
  apply propext
  unfold answer
  have hmem : blocks D (pair i l) := (blocks_pair hm).mpr hi
  change ¬ part F (pair i l) (pair (key x y b) k) ↔ _
  rw [sol (pair i l) hmem (pair (key x y b) k), Classical.not_not]

private theorem answer_captured (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) (high : d + 32 ≤ H)
    {D R F : Bits M} {i : Num M} (hi : D i)
    (cuts : ∀ m, Captured X K d H (slice (blocks D) (blockOrder R) F (pair i m)))
    (l k : Num M) :
    Captured X K d H (answer F i l k) := by
  have hlt : below l (succ l) := (FiniteLabels.below_succ hm l l).mpr (Or.inr rfl)
  have hbef := before_block_same hm (R := R) hi hlt
  rw [← answer_previous hm (F := F) (k := k) hbef]
  have hcut := ((cuts (succ l)).project hm lib (pair i l)).project hm lib k
  have rC : Rich (bits X) (Captured X K d H) :=
    captured_rich hm le lib (by omega)
  exact rich_compl hm rC hcut

/-- For any solution `F` to the jump recursion over `(blocks D, blockOrder R)`
with `P ∈ K.dom` and captured cuts along block `i ∈ D`, the decoded stage real
`stage F i` owns `bits X`, `P`, and the block-zero cut, and is
`(d + 2)`-saturated inside `Captured X K d H`. -/
theorem stage_data (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) (high : d + 32 ≤ H)
    {D R P F : Bits M} (pp : K.dom P)
    (sol : Solves K (bits X) d (blocks D) (blockOrder R) P F)
    {i : Num M} (hi : D i)
    (cuts : ∀ m, Captured X K d H (slice (blocks D) (blockOrder R) F (pair i m))) :
    owns (stage F i) (bits X) ∧
    owns (stage F i) P ∧
    owns (stage F i) (slice (blocks D) (blockOrder R) F (pair i (zero M))) ∧
    Saturates (bits X) (d + 2) (owns (stage F i)) (Captured X K d H) := by
  have hSub : ∀ w, owns (stage F i) w → Captured X K d H w := by
    intro w hw
    obtain ⟨l, k, rfl⟩ := (owns_stage_iff hm).mp hw
    exact answer_captured hm le lib high hi cuts l k
  have owns_project : ∀ q j,
      owns (stage F i)
        (part (inputAt (bits X) P (slice (blocks D) (blockOrder R) F (pair i (zero M))) q) j) := by
    intro q j
    let V0 := slice (blocks D) (blockOrder R) F (pair i (zero M))
    have hV0 : K.dom V0 := (cuts (zero M)).1
    have hq : K.dom (inputAt (bits X) P V0 q) := inputAt_mem hm lib.ok.rich pp hV0 q
    have hpart : K.dom (part (inputAt (bits X) P V0 q) j) :=
      lib.ok.rich.project hm hq j
    have yes : ∃ w, K.dom w ∧
        Task (bits X) (d + 2) K.dom (inputAt (bits X) P V0 q) (inputAt (bits X) P V0 q)
          (slot 1 j) w :=
      ⟨part (inputAt (bits X) P V0 q) j, hpart, (task_slot1_iff hm ..).mpr rfl⟩
    have ⟨htask, _⟩ := jump_column hm le lib pp hV0 q q (slot 1 j) yes
    have heq : answer F i (zero M) (key q q (slot 1 j)) =
        part (inputAt (bits X) P V0 q) j :=
      (answer_eq_jump hm sol hi (zero M) q q (slot 1 j)).trans
        ((task_slot1_iff hm ..).mp htask)
    exact (owns_stage_iff hm).mpr ⟨zero M, key q q (slot 1 j), heq⟩
  have ownsX : owns (stage F i) (bits X) := by
    have h := owns_project (slot 0 (zero M)) (number M 0)
    rw [inputAt_slot0 hm] at h
    exact fst_mix hm (bits X) P ▸ h
  have ownsP : owns (stage F i) P := by
    have h := owns_project (slot 0 (zero M)) (number M 1)
    rw [inputAt_slot0 hm] at h
    exact snd_mix hm (bits X) P ▸ h
  have ownsV0 : owns (stage F i) (slice (blocks D) (blockOrder R) F (pair i (zero M))) := by
    have h := owns_project (slot 1 (zero M)) (number M 0)
    rw [inputAt_slot1 hm] at h
    exact fst_mix hm (slice (blocks D) (blockOrder R) F (pair i (zero M))) _ ▸ h
  have hSatK : Saturates (bits X) (d + 2) (owns (stage F i)) K.dom := by
    refine ⟨fun hw => (hSub _ hw).1, fun u hu v hv b yes => ?_⟩
    obtain ⟨l1, k1, rfl⟩ := (owns_stage_iff hm).mp hu
    obtain ⟨l2, k2, rfl⟩ := (owns_stage_iff hm).mp hv
    have hAbove : ∃ m, below l1 m ∧ below l2 m := by
      rcases FragmentPairing.below_trichotomy hm l1 l2 with h12 | rfl | h21
      · refine ⟨succ l2, ?_, (FiniteLabels.below_succ hm l2 l2).mpr (Or.inr rfl)⟩
        exact (FiniteLabels.below_succ hm l1 l2).mpr (Or.inl h12)
      · exact ⟨succ l1, (FiniteLabels.below_succ hm l1 l1).mpr (Or.inr rfl),
          (FiniteLabels.below_succ hm l1 l1).mpr (Or.inr rfl)⟩
      · refine ⟨succ l1, (FiniteLabels.below_succ hm l1 l1).mpr (Or.inr rfl), ?_⟩
        exact (FiniteLabels.below_succ hm l2 l1).mpr (Or.inl h21)
    obtain ⟨m, hl1, hl2⟩ := hAbove
    let V := slice (blocks D) (blockOrder R) F (pair i m)
    let q1 := slot 2 (pair (pair i l1) k1)
    let q2 := slot 2 (pair (pair i l2) k2)
    have hV : K.dom V := (cuts m).1
    have hq1 : inputAt (bits X) P V q1 = answer F i l1 k1 := by
      rw [inputAt_slot2 hm]
      exact answer_previous hm (before_block_same hm hi hl1)
    have hq2 : inputAt (bits X) P V q2 = answer F i l2 k2 := by
      rw [inputAt_slot2 hm]
      exact answer_previous hm (before_block_same hm hi hl2)
    rw [← hq1, ← hq2] at yes ⊢
    have ⟨htask, _⟩ := jump_column hm le lib pp hV q1 q2 b yes
    refine ⟨answer F i m (key q1 q2 b), (owns_stage_iff hm).mpr ⟨m, key q1 q2 b, rfl⟩, ?_⟩
    rwa [answer_eq_jump hm sol hi m q1 q2 b]
  have hSatC : Saturates (bits X) (d + 2) (owns (stage F i)) (Captured X K d H) :=
    saturates_restrict hm hSatK (captured_saturates hm le lib (by omega)) hSub
  exact ⟨ownsX, ownsP, ownsV0, hSatC⟩

end TR0.Higher
