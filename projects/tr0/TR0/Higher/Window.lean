import TR0.Higher.Transfer

/-!
# Simultaneous history window for jump recursion slices

Given a captured parameter triple `mix D (mix R P)`, a solution `F` to the jump
recursion along an internal well-order `(D, graph R)`, and an index `i ∈ D`
whose strictly earlier slices all lie in `K.dom`, `history_window` produces a
single catalogue member `V ∈ K.dom` whose column domain `owns V` is
`Rich (bits X)`, owns `D`, `R`, `P`, and every strictly earlier slice
`slice D R F j`, certifies `ValidHistory` over `owns V` for each such slice,
and computes every column `part F j` via `¬readJump` over `owns V`.
No assumption is made that the union of earlier slice codes belongs to `K`.
-/

namespace TR0.Higher

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real)
open BMSBounds BMSBounds.Ramified
open BMSBounds.ColumnDescent (Bits bits part owns Present)
open BMSBounds.RelativeChains (graph)
open TR0.LowerBound (before)

variable {M : Structure.{0,0,0,0} sig} {n : Nat}

/-- Produces a single `V ∈ K.dom` whose `Rich (bits X)` column domain owns
`D`, `R`, `P`, and every strictly earlier slice `slice D R F j` (`before D R i j`),
validates each earlier slice as a `ValidHistory` over `owns V`, and reads every
earlier column `part F j` as `¬readJump` over `owns V`. Does not assume the union
of earlier slice codes belongs to `K`. -/
theorem history_window {X : Real M} {K : Catalogue M} {d H : Nat}
    (hm : Theory.Models M (BMSBounds.theory n)) (le : d + 2 ≤ n)
    (lib : Library X K H) (high : d + 32 ≤ H)
    {D R P F : Bits M} {i : Num M}
    (wo : TR0.Order.WO D (graph R))
    (pF : Present F)
    (hp : Captured X K d H (mix D (mix R P)))
    (sol : Solves K (bits X) d D R P F)
    (hi : D i)
    (prev : ∀ j, before D R i j → K.dom (slice D R F j)) :
    ∃ V : Bits M,
      K.dom V ∧ Rich (bits X) (owns V) ∧ owns V D ∧ owns V R ∧ owns V P ∧
      ∀ j, before D R i j →
        owns V (slice D R F j) ∧
        ValidHistory K (bits X) d (owns V) D R P (slice D R F j) j ∧
        ∀ t, part F j t ↔ ¬readJump K (bits X) d (owns V) P (slice D R F j) t := by
  obtain ⟨hDRP, z, kz, rs⟩ := hp
  obtain ⟨kD, kR, kP⟩ := unpack_params hm lib.ok.rich hDRP
  have pD : Present D := lib.ok.rich.real kD
  have pR : Present R := lib.ok.rich.real kR
  obtain ⟨U, pU, hU⟩ := slices_table hm pD pR pF
  have pB : Present (before D R i) := before_present hm pD pR i
  have hdom : ∀ j, before D R i j → K.dom (part U j) :=
    fun j hj => (hU j).symm ▸ prev j hj
  obtain ⟨f, V, pf, fx, fz, fs, kv, vx, sat⟩ :=
    cover hm le lib.ok kz pB pU hdom
  have rf : Rich (bits X) f.domain := pf.rich hm lib fx
  have rV : Rich (bits X) (owns V) := sat.rich hm rf vx
  have vDRP : owns V (mix D (mix R P)) := rs f pf fx fz (owns V) vx sat
  obtain ⟨vD, vR, vP⟩ := unpack_params hm rV vDRP
  have fD : f.domain D := sat.1 vD
  have fR : f.domain R := sat.1 vR
  have fP : f.domain P := sat.1 vP
  refine ⟨V, kv, rV, vD, vR, vP, fun j hj => ?_⟩
  have fj : f.domain (slice D R F j) := hU j ▸ fs j hj
  have vj : ValidHistory K (bits X) d K.dom D R P (slice D R F j) j :=
    valid_slice hm le lib wo hj.1 sol kP
      (fun k hk => prev k ⟨hk.1, wo.trans hk.1 hj.1 hi hk.2 hj.2⟩)
  have rj : Retains X K d H (mix z (slice D R F j)) (slice D R F j) :=
    retains_history hm le lib high wo hj.1 rs vj
  have vsj : owns V (slice D R F j) :=
    rj f pf fx (rf.join fz fj) (owns V) vx sat
  have vfj : ValidHistory K (bits X) d f.domain D R P (slice D R F j) j :=
    (Band.valid_iff hm le lib pf fx fD fR fP fj j).mpr vj
  have vvj : ValidHistory K (bits X) d (owns V) D R P (slice D R F j) j :=
    (valid_agree hm lib high rf vx sat vD vR vP vsj j).mpr vfj
  refine ⟨vsj, vvj, fun t => ?_⟩
  exact (sol j hj.1 t).trans
    (not_congr ((Band.jump_read hm le lib pf fx fP fj t).symm.trans
      (readJump_agree hm lib high rf vx sat vP vsj t).symm))

end TR0.Higher
