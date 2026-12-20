import TR0.Higher.HistIndex

/-!
# Arithmetic accumulation of valid jump recursion history bits

Packages `Indexed` predicates as `RelativeChains.tests` formulas via
`Indexed.arithmetic`, defines `accum` collecting `(j, t)` across predecessor
columns `j` and histories `part V l` owned by `V`, and proves `accum_mem`:
if `owns V` is `Rich (bits X)` and contains `D`, `R`, `P` with `V ∈ K.dom`,
then `accum K (bits X) d D R P V i ∈ K.dom`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open BMSBounds BMSBounds.Ramified
open DiagramColumns (Num Real pair)
open FormalEndpoint (number)
open ColumnDescent (Bits bits part owns)
open ColumnDescent.Context (Ar Tm)
open RelativeChains (graphAr tests testsAr)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Unpack an `Indexed` predicate into a uniform `RelativeChains.tests` reading. -/
theorem Indexed.arithmetic (hm : Theory.Models M (BMSBounds.theory n))
    {X : Real M} {k : Nat} {Q : Query M} (iq : Indexed X k Q) :
    ∃ a, Denoted a ∧ ∀ A, Rich (bits X) A → ∀ b p, A p →
      (tests (bits X) (k + 1) A (number M k) (pair a b) p ↔ Q A b p) := by
  obtain ⟨a, ha, h⟩ := iq
  exact ⟨a, ha, fun A r b p ap => by
    have := h A r b p ap
    rwa [probe_tests hm r (k + 1)] at this⟩

/-- Pairs `(j, t)` with `j` before `i` along `(D, R)` such that some column
`part V l` is a valid `(owns V)`-read history up to `j` failing `readJump` at `t`. -/
def accum (K : Catalogue M) (X : Bits M) (d : Nat) (D R P V : Bits M) (i : Num M) : Bits M :=
  fun z => ∃ j t l, z = pair j t ∧ TR0.LowerBound.before D R i j ∧
    ValidHistory K X d (owns V) D R P (part V l) j ∧
    ¬readJump K X d (owns V) P (part V l) t

/-- `accum` belongs to `K.dom` whenever `owns V` is `Rich (bits X)`, owns `D`,
`R`, `P`, and `V ∈ K.dom`. -/
theorem accum_mem (hm : Theory.Models M (BMSBounds.theory n))
    {X : Real M} {K : Catalogue M} {H : Nat} (lib : Library X K H) (d : Nat)
    {D R P V : Bits M} (rv : Rich (bits X) (owns V))
    (vd : owns V D) (vr : owns V R) (vp : owns V P) (kv : K.dom V)
    (i : Num M) : K.dom (accum K (bits X) d D R P V i) := by
  have aFst : AMap (bits X) (fun _ q => fst q) :=
    fun hX hb hp => AMap.identity.fst hX hb hp
  have aSnd : AMap (bits X) (fun _ q => snd q) :=
    fun hX hb hp => AMap.identity.snd hX hb hp
  have aFSnd : AMap (bits X) (fun _ q => snd (fst q)) :=
    fun hX hb hp => aFst.snd hX hb hp
  have nId : NMap (bits X) (fun b _ => b) :=
    fun hX hb hp hv => NMap.identity hX hb hp hv
  obtain ⟨a, ha, haSpec⟩ := (indexed_valid hm lib d
    (D := fun _ q => fst (fst q))
    (R := fun _ q => fst (snd (fst q)))
    (P := fun _ q => snd (snd (fst q)))
    (Y := fun _ q => snd q)
    (i := fun j _ => j)
    (fun hX hb hp => aFst.fst hX hb hp)
    (fun hX hb hp => aFSnd.fst hX hb hp)
    (fun hX hb hp => aFSnd.snd hX hb hp)
    aSnd nId).arithmetic hm
  obtain ⟨b, hb, hbSpec⟩ := (indexed_readJump hm lib d
    (P := fun _ q => fst q)
    (V := fun _ q => snd q)
    (t := fun t _ => t)
    aFst aSnd nId).arithmetic hm
  let f : Num M → Bits M → Bits M := fun i' p z =>
    ∃ j t l, z = pair j t ∧
      TR0.LowerBound.before (fst p) (fst (snd p)) i' j ∧
      tests (bits X) (d + 29 + 1) (owns (snd (snd (snd p)))) (number M (d + 29)) (pair a j)
        (mix (mix (fst p) (mix (fst (snd p)) (fst (snd (snd p)))))
          (part (snd (snd (snd p))) l)) ∧
      ¬tests (bits X) (d + 16 + 1) (owns (snd (snd (snd p)))) (number M (d + 16)) (pair b t)
        (mix (fst (snd (snd p))) (part (snd (snd (snd p))) l))
  have af : AMap (bits X) f := by
    intro C bi p hX hbi hp
    let hD := hp.part (Tm.number C 0)
    let hR := (hp.part (Tm.number C 1)).part (Tm.number C 0)
    let hP := ((hp.part (Tm.number C 1)).part (Tm.number C 1)).part (Tm.number C 0)
    let hV := ((hp.part (Tm.number C 1)).part (Tm.number C 1)).part (Tm.number C 1)
    change C.more.Ar (fun w =>
      ∃ j t l, w.2 = pair j t ∧
        TR0.LowerBound.before (fst (p w.1)) (fst (snd (p w.1))) (bi w.1) j ∧
        tests (bits X) (d + 29 + 1) (owns (snd (snd (snd (p w.1))))) (number M (d + 29))
          (pair a j)
          (mix (mix (fst (p w.1)) (mix (fst (snd (p w.1))) (fst (snd (snd (p w.1))))))
            (part (snd (snd (snd (p w.1)))) l)) ∧
        ¬tests (bits X) (d + 16 + 1) (owns (snd (snd (snd (p w.1))))) (number M (d + 16))
          (pair b t)
          (mix (fst (snd (snd (p w.1)))) (part (snd (snd (snd (p w.1)))) l)))
    refine Ar.ex (Ar.ex (Ar.ex ?_))
    let C4 := C.more.more.more.more
    let tz : C4.Tm (fun w => w.1.1.1.2) := (Tm.last C).wk.wk.wk
    let tj : C4.Tm (fun w => w.1.1.2) := (Tm.last C.more).wk.wk
    let tt : C4.Tm (fun w => w.1.2) := (Tm.last C.more.more).wk
    let tl : C4.Tm (fun w => w.2) := Tm.last C.more.more.more
    let hX4 := hX.wk.wk.wk.wk
    let hbi4 := hbi.wk.wk.wk.wk
    let hD4 := hD.wk.wk.wk.wk
    let hR4 := hR.wk.wk.wk.wk
    let hP4 := hP.wk.wk.wk.wk
    let hV4 := hV.wk.wk.wk.wk
    let hPart := hV4.part tl
    have hEq : C4.Ar (fun w => w.1.1.1.2 = pair w.1.1.2 w.1.2) := Ar.eq tz (tj.pair tt)
    have hBef : C4.Ar (fun w =>
        TR0.LowerBound.before (fst (p w.1.1.1.1)) (fst (snd (p w.1.1.1.1))) (bi w.1.1.1.1)
          w.1.1.2) :=
      (hD4.atTm tj).and (graphAr hR4 tj hbi4)
    have hT1 := testsAr (bits X) (d + 29 + 1) hX4 (Tm.number C4 (d + 29)) ((ha C4).pair tj)
      (mixAr (mixAr hD4 (mixAr hR4 hP4)) hPart) hV4
    have hT2 := (testsAr (bits X) (d + 16 + 1) hX4 (Tm.number C4 (d + 16)) ((hb C4).pair tt)
      (mixAr hP4 hPart) hV4).neg
    exact hEq.and (hBef.and (hT1.and hT2))
  have kd : K.dom D := by
    obtain ⟨l, rfl⟩ := vd
    exact lib.ok.rich.project hm kv l
  have kr : K.dom R := by
    obtain ⟨l, rfl⟩ := vr
    exact lib.ok.rich.project hm kv l
  have kp : K.dom P := by
    obtain ⟨l, rfl⟩ := vp
    exact lib.ok.rich.project hm kv l
  have hmem : K.dom (f i (mix D (mix R (mix P V)))) :=
    af.mem hm lib.ok.rich (lib.ok.rich.join kd (lib.ok.rich.join kr (lib.ok.rich.join kp kv))) i
  have hEq : f i (mix D (mix R (mix P V))) = accum K (bits X) d D R P V i := by
    funext z
    apply propext
    simp only [f, accum, fst_mix hm, snd_mix hm]
    refine exists_congr fun j => exists_congr fun t => exists_congr fun l =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    have hv1 : ValidHistory K (bits X) d (owns V) D R P (part V l) j ↔
        tests (bits X) (d + 29 + 1) (owns V) (number M (d + 29)) (pair a j)
          (mix (mix D (mix R P)) (part V l)) := by
      have hq := haSpec (owns V) rv j (mix (mix D (mix R P)) (part V l))
        (rv.join (rv.join vd (rv.join vr vp)) ⟨l, rfl⟩)
      simpa only [fst_mix hm, snd_mix hm] using hq.symm
    have hv2 : readJump K (bits X) d (owns V) P (part V l) t ↔
        tests (bits X) (d + 16 + 1) (owns V) (number M (d + 16)) (pair b t)
          (mix P (part V l)) := by
      have hq := hbSpec (owns V) rv t (mix P (part V l)) (rv.join vp ⟨l, rfl⟩)
      simpa only [fst_mix hm, snd_mix hm] using hq.symm
    exact and_congr hv1.symm (not_congr hv2.symm)
  exact hEq ▸ hmem

end TR0.Higher
