import TR0.Higher.Jump
import TR0.Higher.Maps

/-!
# Reading the jump relation across bands and columns

Proves closure of any `Rich (bits X)` domain under `inputAt` (`inputAt_mem`),
identifies `Catalogue.select` with `TR0.Higher.Chooses` over `K.dom`
(`select_iff_chooses`), equates `jump` with `readJump` over `K.dom` (`jump_read`)
and over every `Band` containing `bits X`, `P`, and `V` (`Band.jump_read`), and
shows that every satisfiable jump column is a member of `K.dom` satisfying its
corresponding `Task` (`jump_column`).
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real pair)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits Present)
open BMSBounds.RelativeChains (Domain)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}
variable {X : Real M} {K : Catalogue M} {d H : Nat}

/-- Every `Rich (bits X)` domain containing `P` and `V` contains every
oracle input `inputAt (bits X) P V i`. -/
theorem inputAt_mem (hm : Theory.Models M (BMSBounds.theory n))
    {A : Domain M} (r : Rich (bits X) A)
    {P V : Bits M} (hP : A P) (hV : A V) (i : Num M) :
    A (inputAt (bits X) P V i) := by
  let f : Num M → Bits M → Bits M :=
    fun i' p => inputAt (bits X) (Ramified.fst p) (Ramified.snd p) i'
  have af : AMap (bits X) f := fun hX hi hp =>
    inputAt_ar hX (AMap.identity.fst hX hi hp) (AMap.identity.snd hX hi hp) hi
  have hmem : A (f i (mix P V)) := af.mem hm r (r.join hP hV) i
  simpa only [f, fst_mix hm, snd_mix hm] using hmem

/-- Over `K.dom`, presenting a `Catalogue.select` witness coincides with
`TR0.Higher.Chooses`. -/
theorem select_iff_chooses (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) {x y : Bits M} (hx : K.dom x) (hy : K.dom y)
    {b : Num M} {s : Bits M} :
    (Present s ∧ K.select (bits X) d x y b s) ↔ Chooses K (bits X) d K.dom x y b s := by
  rw [chooses_iff_first hm lib.ok.readable lib.ok.order lib.ok.nested lib.ok.rich lib.can]
  constructor
  · rintro ⟨ps, sel⟩
    exact Catalogue.selected_first hm ps sel
  · intro firstS
    have valDom : K.dom (K.val s) := ⟨s, firstS.1, firstS.2.1, rfl⟩
    have taskS : Task (bits X) (d + 2) K.dom x y b (K.val s) :=
      (Catalogue.qualifies_iff hm lib.ok.rich valDom).mp firstS.2.2.1
    have wins : K.wins (bits X) (d + 1) x y b :=
      (Catalogue.wins_iff hm lib.ok.rich (d + 1) hx hy b).mpr ⟨K.val s, valDom, taskS⟩
    obtain ⟨t, pt, selT⟩ :=
      (Catalogue.selection hm le lib.ok.readable lib.ok.order lib.ok.rich).exists_of hx hy wins
    have eq : t = s := lib.ok.order.unique (Catalogue.selected_first hm pt selT) firstS
    exact eq ▸ ⟨pt, selT⟩

/-- For parameters `P, V ∈ K.dom`, `jump` agrees with `readJump` over `K.dom`. -/
theorem jump_read (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) {P V : Bits M} (hP : K.dom P) (hV : K.dom V) (t : Num M) :
    jump K (bits X) d P V t ↔ readJump K (bits X) d K.dom P V t := by
  unfold jump readJump
  constructor
  · rintro ⟨i, j, b, k, ht, s, ps, sel, hk⟩
    have hi := inputAt_mem hm lib.ok.rich hP hV i
    have hj := inputAt_mem hm lib.ok.rich hP hV j
    exact ⟨i, j, b, k, ht, s,
      (select_iff_chooses hm le lib hi hj).mp ⟨ps, sel⟩, hk⟩
  · rintro ⟨i, j, b, k, ht, s, ch, hk⟩
    have hi := inputAt_mem hm lib.ok.rich hP hV i
    have hj := inputAt_mem hm lib.ok.rich hP hV j
    obtain ⟨ps, sel⟩ := (select_iff_chooses hm le lib hi hj).mpr ch
    exact ⟨i, j, b, k, ht, s, ps, sel, hk⟩

/-- Over any `Band` containing `bits X`, `P`, and `V`, `readJump` agrees with
`jump`. -/
theorem Band.jump_read (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) {f : K.Family} (pf : Band K (bits X) d f)
    (fx : f.domain (bits X)) {P V : Bits M} (fp : f.domain P) (fv : f.domain V)
    (t : Num M) :
    readJump K (bits X) d f.domain P V t ↔ jump K (bits X) d P V t := by
  have richF : Rich (bits X) f.domain := pf.rich hm lib fx
  refine Iff.trans ?_ (TR0.Higher.jump_read hm le lib (pf.sat.1 fp) (pf.sat.1 fv) t).symm
  unfold readJump
  refine exists_congr fun i => exists_congr fun j => exists_congr fun b =>
    exists_congr fun k => and_congr_right fun _ => exists_congr fun s =>
    and_congr_left fun _ => ?_
  have fi := inputAt_mem hm richF fp fv i
  have fj := inputAt_mem hm richF fp fv j
  exact Band.chooses_iff hm lib.ok.readable lib.ok.order lib.ok.nested lib.ok.rich
    lib.can pf fx fi fj

/-- Every satisfiable query `(i, j, b)` over `P, V ∈ K.dom` determines a unique
jump column in `K.dom` that satisfies the corresponding `Task`. -/
theorem jump_column (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) {P V : Bits M} (hP : K.dom P) (hV : K.dom V)
    (i j b : Num M)
    (yes : ∃ y, K.dom y ∧
      Task (bits X) (d + 2) K.dom (inputAt (bits X) P V i) (inputAt (bits X) P V j) b y) :
    Task (bits X) (d + 2) K.dom (inputAt (bits X) P V i) (inputAt (bits X) P V j) b
      (fun k => jump K (bits X) d P V (pair (key i j b) k)) ∧
    K.dom (fun k => jump K (bits X) d P V (pair (key i j b) k)) := by
  have hi : K.dom (inputAt (bits X) P V i) := inputAt_mem hm lib.ok.rich hP hV i
  have hj : K.dom (inputAt (bits X) P V j) := inputAt_mem hm lib.ok.rich hP hV j
  have wins : K.wins (bits X) (d + 1) (inputAt (bits X) P V i) (inputAt (bits X) P V j) b :=
    (Catalogue.wins_iff hm lib.ok.rich (d + 1) hi hj b).mpr yes
  obtain ⟨s, ps, sel⟩ :=
    (Catalogue.selection hm le lib.ok.readable lib.ok.order lib.ok.rich).exists_of hi hj wins
  have ch : Chooses K (bits X) d K.dom (inputAt (bits X) P V i) (inputAt (bits X) P V j) b s :=
    (select_iff_chooses hm le lib hi hj).mp ⟨ps, sel⟩
  have hcol : (fun k => jump K (bits X) d P V (pair (key i j b) k)) = K.val s := by
    funext k
    apply propext
    constructor
    · rintro ⟨i', j', b', k', heq, s', ps', sel', hk'⟩
      obtain ⟨hkey, hk⟩ := FragmentPairing.injective hm heq
      obtain ⟨hi', hjb⟩ := FragmentPairing.injective hm hkey
      obtain ⟨hj', hb'⟩ := FragmentPairing.injective hm hjb
      cases hi'
      cases hj'
      cases hb'
      cases hk
      have hs' : s' = s :=
        lib.ok.order.unique (Catalogue.selected_first hm ps' sel')
          (Catalogue.selected_first hm ps sel)
      exact hs' ▸ hk'
    · intro hk
      exact ⟨i, j, b, k, rfl, s, ps, sel, hk⟩
  rw [hcol]
  exact ⟨ch.2.2.1, ⟨s, ps, ch.2.1, rfl⟩⟩

end TR0.Higher
