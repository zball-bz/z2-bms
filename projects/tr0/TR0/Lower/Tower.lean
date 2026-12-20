import TR0.Lower.World
import TR0.Lower.Limit
import TR0.Order.History

/-!
# World towers along Kleene-Brouwer transition histories

Packages a coded family `V` of semantic worlds indexed by valid runs
`Run t E s` on a tree tape `t`, with parameter ownership, internal freshness
(every owned set sits inside an owned smaller world), and cofinal child worlds
along edges of `E` (`Tower`).

Main results:
- `tower_of_chain`: turns any `Chain (bits X) h A D R a U` along `D = Run t E s`
  and `graph R ↔ KB t` into a `Tower` for `RelativeChains.language hm X h` by
  coding the predecessor-union anchors `anchor (bits X) D R U i`.
- `first_tower`: builds a level-1 `Tower` over `Present` inside any model of
  `TR0.theory n` (`1 ≤ n`) from a readable tree tape `t`, coded graph `E`, and
  internally reachable start state `s`, via `history_wo.toInternal` and
  `first_chain`.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num Real column pair zero)
open BMSBounds
open BMSBounds.ColumnDescent (Bits bits part owns Present Language Context ArithmeticMatrix Matrix)
open BMSBounds.RelativeChains (Graph graph graphAr Domain)
open BMSBounds.Ramified (Rich present_rich room)
open TR0.Order

variable {M : Structure.{0, 0, 0, 0} sig} {n h : Nat}

/-- Coded family `V` of semantic worlds indexed by live runs of `(t, E, s)` with
parameter `a`, internal freshness via owned smaller worlds, and cofinal child
worlds strictly below in `KB t` along every edge of `E`. -/
structure Tower {X : Real M} (L : Language (bits X) h)
    (A : RelativeChains.Domain M) (a : Bits M)
    (t : Tape M) (E : Graph M) (s : Num M) (V : Bits M) : Prop where
  real : Present V
  world : ∀ {p x}, Run t E s p → At t s p x → World L A (part V p)
  param : ∀ {p x}, Run t E s p → At t s p x → owns (part V p) a
  fresh : ∀ {p x y}, Run t E s p → At t s p x → owns (part V p) y →
    ∃ b, World L A b ∧ owns (part V p) b ∧ owns b y
  child : ∀ {p x y z}, Run t E s p → At t s p x → owns (part V p) y → E x z →
    ∃ q, Run t E s q ∧ At t s q z ∧ KB t q p ∧
      owns (part V p) (part V q) ∧ owns (part V q) y

private theorem not_owns_self {X W : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (rw : Rich X (owns W)) (hw : owns W W) : False := by
  let F : Matrix M := fun _ p v => ∀ k, v k ↔ ¬ part p k k
  have ar : ArithmeticMatrix X F := fun _ _ ep ev =>
    Context.Ar.all <|
      (ev.wk.atTm (Context.Tm.last _)).iff
        ((ep.wk.part (Context.Tm.last _)).atTm (Context.Tm.last _)).neg
  obtain ⟨W0, hW0⟩ := rw.real hw
  obtain ⟨C, ⟨x0⟩, hW0V, _⟩ :=
    Context.parameters W0 W0 (zero M) (zero M) (zero M) (zero M)
  have hd : C.V (fun _ k => ¬ part (bits W0) k k) :=
    ((hW0V.wk.part (Context.Tm.last C)).atTm (Context.Tm.last C)).neg
  obtain ⟨D0, hD0⟩ := hd.realize hm x0
  have hF : F (zero M) W (bits D0) := fun k => by
    rw [← hW0]
    exact Iff.of_eq (congrFun hD0 k)
  obtain ⟨_, ⟨k, rfl⟩, hv⟩ := rw.choose hw ar (zero M) ⟨bits D0, ⟨D0, rfl⟩, hF⟩
  exact iff_not_self (hv k)

private theorem before_ar {C : Context M} {d r : C.D → Bits M} {fi : C.D → Num M}
    (hd : C.V d) (hr : C.V r) (hi : C.Tm fi) :
    C.V (fun v => before (d v) (r v) (fi v)) := by
  let tj := Context.Tm.last C
  exact (hd.wk.atTm tj).and (graphAr hr.wk tj hi.wk)

private theorem merged_ar {C : Context M} {x b u : C.D → Bits M}
    (hx : C.V x) (hb : C.V b) (hu : C.V u) :
    C.V (fun v => merged (x v) (b v) (u v)) := by
  let zTm := Context.Tm.last C
  let lTm := Context.Tm.last C.more
  let tTm := Context.Tm.last C.more.more
  have hasStage : C.more.more.more.Ar
      (fun v => ∃ j k, v.1.2 = pair j k ∧ b v.1.1.1 j) := by
    let jTm := Context.Tm.last C.more.more.more
    let kTm := Context.Tm.last C.more.more.more.more
    refine Context.Ar.ex <| Context.Ar.ex ?_
    exact Context.Ar.and
      (Context.Ar.eq lTm.wk.wk.wk (jTm.wk.pair kTm))
      (hb.wk.wk.wk.wk.wk.atTm jTm.wk)
  have inStage : C.more.more.more.Ar
      (fun v => ∃ j k, v.1.2 = pair j k ∧ b v.1.1.1 j ∧
        part (part (u v.1.1.1) j) k v.2) := by
    let jTm := Context.Tm.last C.more.more.more
    let kTm := Context.Tm.last C.more.more.more.more
    refine Context.Ar.ex <| Context.Ar.ex ?_
    refine Context.Ar.and (Context.Ar.eq lTm.wk.wk.wk (jTm.wk.pair kTm)) ?_
    refine Context.Ar.and (hb.wk.wk.wk.wk.wk.atTm jTm.wk) ?_
    exact ((hu.wk.wk.wk.wk.wk.part jTm.wk).part kTm).atTm tTm.wk.wk
  unfold Context.V merged
  refine Context.Ar.ex <| Context.Ar.ex ?_
  refine Context.Ar.and (Context.Ar.eq zTm.wk.wk (lTm.wk.pair tTm)) ?_
  exact Context.Ar.or inStage (Context.Ar.and (Context.Ar.neg hasStage) (hx.wk.wk.wk.atTm tTm))

private theorem present_dom_of_chain {X : Real M} {A : Domain M} {a : Bits M}
    {t : Tape M} {E : Graph M} {s : Num M} {D R U : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n)) (tr : Tree t)
    (hD : D = Run t E s) (hR : ∀ i j, graph R i j ↔ KB t i j)
    (c : Chain (bits X) h A D R a U) :
    Present D := by
  have htnil : D t.nil := hD ▸ run_nil tr
  obtain ⟨k, hk⟩ := c.pred t.nil htnil
  have pB0 : Present (before D R t.nil) := hk ▸ (c.stage t.nil htnil).part hm k
  obtain ⟨RB0, hRB0⟩ := pB0
  have hD_iff : ∀ j, D j ↔ j = t.nil ∨ before D R t.nil j := by
    intro j
    constructor
    · intro hj
      by_cases he : j = t.nil
      · exact .inl he
      · exact .inr ⟨hj, (hR j t.nil).mpr (kb_iff.mpr (.inl ⟨tr.nil j, Ne.symm he⟩))⟩
    · rintro (rfl | ⟨hj, _⟩)
      · exact htnil
      · exact hj
  obtain ⟨C, ⟨w⟩, hBV, _, hnil, _⟩ :=
    Context.parameters RB0 RB0 t.nil (zero M) (zero M) (zero M)
  let tx := Context.Tm.last C
  have har : C.more.Ar (fun v => D v.2) :=
    ((Context.Ar.eq tx hnil.wk).or ((hBV.wk.atTm tx).congr fun _ => by rw [hRB0])).congr
      fun v => (hD_iff v.2).symm
  obtain ⟨RD, hRD⟩ := Context.line hm w D har
  exact ⟨RD, funext fun j => propext (hRD j)⟩

private theorem present_order_of_chain {X : Real M} {A : Domain M} {a : Bits M}
    {t : Tape M} {D R U : Bits M}
    (hm : Theory.Models M (BMSBounds.theory n)) (cl : Rich (bits X) A)
    (tr : Tree t) (pD : Present D)
    (hR : ∀ i j, graph R i j ↔ KB t i j)
    (c : Chain (bits X) h A D R a U) :
    ∃ R' : Bits M, Present R' ∧ ∀ i j, D i → D j → (graph R' j i ↔ graph R j i) := by
  obtain ⟨RD, hRD⟩ := pD
  obtain ⟨RU, hRU⟩ := c.real
  obtain ⟨C, ⟨w⟩, hDV, hUV, _⟩ :=
    Context.parameters RD RU (zero M) (zero M) (zero M) (zero M)
  let jTm := (Context.Tm.last C.more).wk
  let iTm := Context.Tm.last C.more.more
  have howns : C.more.more.more.Ar (fun v => owns (part U v.2) (part U v.1.2)) :=
    ((hUV.wk.wk.wk.part iTm).owns (hUV.wk.wk.wk.part jTm)).congr fun _ => by rw [hRU]
  have har : C.more.more.more.Ar
      (fun v => D v.1.2 ∧ D v.2 ∧ owns (part U v.2) (part U v.1.2)) :=
    ((hDV.wk.wk.wk.atTm jTm).congr fun _ => by rw [hRD]).and <|
      ((hDV.wk.wk.wk.atTm iTm).congr fun _ => by rw [hRD]).and howns
  obtain ⟨RR, hRR⟩ := Context.tab₂ hm w
    (fun j i => D j ∧ D i ∧ owns (part U i) (part U j)) har
  refine ⟨bits RR, ⟨RR, rfl⟩, fun i j hi hj => ?_⟩
  change column RR j i ↔ graph R j i
  rw [hRR j i]
  constructor
  · rintro ⟨_, _, hij⟩
    have hlin := kb_linear hm tr D
    rcases hlin.cmp hj hi with hji | rfl | hij'
    · exact (hR j i).mpr hji
    · exact (not_owns_self hm (c.rich hm cl hi) hij).elim
    · have hji_own := c.owns_earlier hm cl hj hi ((hR i j).mpr hij')
      obtain ⟨k1, hk1⟩ := hij
      obtain ⟨k2, hk2⟩ := hji_own
      have hself : owns (part U i) (part U i) := by
        have hproj := (c.rich hm cl hi).project hm ⟨k1, hk1⟩ k2
        rwa [hk2] at hproj
      exact (not_owns_self hm (c.rich hm cl hi) hself).elim
  · intro hji
    exact ⟨hj, hi, c.owns_earlier hm cl hi hj hji⟩

/-- Constructs a `Tower` for `RelativeChains.language hm X h` from a `Chain`
indexed by `D = Run t E s` and `graph R ↔ KB t`, coding the predecessor-union
anchors `anchor (bits X) D R U i` via arithmetic comprehension. -/
theorem tower_of_chain {X : Real M} {A : Domain M} {a : Bits M}
    {t : Tape M} {E : Graph M} {s : Num M}
    (hm : Theory.Models M (BMSBounds.theory n))
    (cl : Rich (bits X) A) (tr : Tree t)
    (D R U : Bits M) (hD : D = Run t E s)
    (hR : ∀ i j, graph R i j ↔ KB t i j)
    (c : Chain (bits X) h A D R a U) :
    ∃ V : Bits M, Tower (RelativeChains.language hm X h) A a t E s V := by
  have pD : Present D := present_dom_of_chain hm tr hD hR c
  obtain ⟨R', pR', hR'⟩ := present_order_of_chain hm cl tr pD hR c
  obtain ⟨C, ⟨w⟩, hXV, hDV, hR'V, hUV, _⟩ :=
    room (zero M) (zero M) (zero M) ⟨X, rfl⟩ pD pR' c.real
  let iTm := (Context.Tm.last C.more).wk
  let zTm := Context.Tm.last C.more.more
  have har : C.more.more.more.Ar (fun v => anchor (bits X) D R' U v.1.2 v.2) :=
    (merged_ar hXV.wk.wk.wk (before_ar hDV.wk.wk.wk hR'V.wk.wk.wk iTm) hUV.wk.wk.wk).atTm zTm
  obtain ⟨V, hV⟩ := Context.tab₂ hm w (fun i z => anchor (bits X) D R' U i z) har
  have pV : Present (bits V) := ⟨V, rfl⟩
  have hpart : ∀ {i}, D i → part (bits V) i = anchor (bits X) D R U i := by
    intro i hi
    have hb : before D R' i = before D R i := by
      funext j
      apply propext
      exact and_congr_right fun hj => hR' i j hi hj
    funext z
    apply propext
    change column V i z ↔ anchor (bits X) D R U i z
    rw [hV i z]
    unfold anchor
    rw [hb]
  have cmp : ∀ j k, D j → D k → graph R j k ∨ j = k ∨ graph R k j := by
    intro j k hj hk
    rcases (kb_linear hm tr D).cmp hj hk with hjk | rfl | hkj
    · exact .inl ((hR j k).mpr hjk)
    · exact .inr (.inl rfl)
    · exact .inr (.inr ((hR k j).mpr hkj))
  refine ⟨bits V, pV, ?_, ?_, ?_, ?_⟩
  · intro p x hp hat
    have hpD : D p := hD ▸ hp
    obtain ⟨q, hq, hqp⟩ := history_below tr hp hat
    have hqB : before D R p q := ⟨hD ▸ hq, (hR q p).mpr hqp⟩
    have hne : ∃ j, before D R p j := ⟨q, hqB⟩
    have base : owns (anchor (bits X) D R U p) (bits X) :=
      (c.anchor_iff hm hpD hne (bits X)).mpr ⟨q, hqB, c.seed q hqB.1⟩
    have sat := c.anchor_saturates hm cl hpD hne cmp
    have ps : Present (anchor (bits X) D R U p) := hpart hpD ▸ pV.part hm p
    exact (hpart hpD).symm ▸ world_of_saturates hm ps cl base sat
  · intro p x hp hat
    have hpD : D p := hD ▸ hp
    obtain ⟨q, hq, hqp⟩ := history_below tr hp hat
    have hqB : before D R p q := ⟨hD ▸ hq, (hR q p).mpr hqp⟩
    rw [hpart hpD]
    exact (c.anchor_iff hm hpD ⟨q, hqB⟩ a).mpr ⟨q, hqB, c.parameter q hqB.1⟩
  · intro p x y hp hat hy
    have hpD : D p := hD ▸ hp
    obtain ⟨q0, hq0, hq0p⟩ := history_below tr hp hat
    have hne : ∃ j, before D R p j := ⟨q0, hD ▸ hq0, (hR q0 p).mpr hq0p⟩
    rw [hpart hpD] at hy ⊢
    obtain ⟨i, hiB, hiy⟩ := (c.anchor_iff hm hpD hne y).mp hy
    obtain ⟨j, hj, hij, hjp⟩ := history_fresh hm tr hp hat ((hR i p).mp hiB.2)
    have hjB : before D R p j := ⟨hD ▸ hj, (hR j p).mpr hjp⟩
    refine ⟨part U i, world_of_saturates hm (c.stage i hiB.1) cl (c.seed i hiB.1) (c.sat i hiB.1), ?_, hiy⟩
    exact (c.anchor_iff hm hpD ⟨j, hjB⟩ (part U i)).mpr
      ⟨j, hjB, c.owns_earlier hm cl hjB.1 hiB.1 ((hR i j).mpr hij)⟩
  · intro p x y z hp hat hy hxz
    have hpD : D p := hD ▸ hp
    obtain ⟨q0, hq0, hq0p⟩ := history_below tr hp hat
    have hne : ∃ j, before D R p j := ⟨q0, hD ▸ hq0, (hR q0 p).mpr hq0p⟩
    rw [hpart hpD] at hy ⊢
    obtain ⟨i, hiB, hiy⟩ := (c.anchor_iff hm hpD hne y).mp hy
    obtain ⟨q, hq, hqz, hiq, hqp⟩ := history_cofinal hm tr hp hat ((hR i p).mp hiB.2) hxz
    have hqD : D q := hD ▸ hq
    have hqB : before D R p q := ⟨hqD, (hR q p).mpr hqp⟩
    have hiqB : before D R q i := ⟨hiB.1, (hR i q).mpr hiq⟩
    refine ⟨q, hq, hqz, hqp, ?_, ?_⟩
    · rw [hpart hqD]
      exact (c.anchor_iff hm hpD ⟨q, hqB⟩ (anchor (bits X) D R U q)).mpr
        ⟨q, hqB, c.owns_anchor hm cl hqD⟩
    · rw [hpart hqD]
      exact (c.anchor_iff hm hqD ⟨i, hiqB⟩ y).mpr ⟨i, hiqB, hiy⟩

/-- Constructs a level-1 `Tower` over `Present` inside any model of
`TR0.theory n` (`1 ≤ n`) for a readable tree tape `t`, coded graph `E`, and
internally reachable start state `s`. -/
theorem first_tower {a : Bits M} {t : Tape M} {E : Graph M} {s : Num M}
    (hm : Theory.Models M (TR0.theory n)) (hn : 1 ≤ n)
    (X : Real M) (pa : Present a) [TR0.Order.Readable t]
    (tr : Tree t) (hc : Coded E) (hr : Reached E s) :
    ∃ V : Bits M, Tower (RelativeChains.language (TR0.models_ca hm) X 1) Present a t E s V := by
  have hm' : Theory.Models M (BMSBounds.theory n) := TR0.models_ca hm
  obtain ⟨P, rfl⟩ := pa
  obtain ⟨d, r, hd, hr_iff, hwo⟩ := (history_wo hm' tr hc hr).toInternal
  obtain ⟨U, c⟩ := first_chain hm hn d r X P hwo
  exact tower_of_chain hm' (present_rich hm' ⟨X, rfl⟩) tr (bits d) (bits r) (bits U) hd hr_iff c

end TR0.LowerBound
