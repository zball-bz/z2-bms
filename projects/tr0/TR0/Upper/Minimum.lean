import TR0.Upper.Interpret
import TR0.Upper.Pool

/-!
# Generic least-witness realization for TR₀ upper bounds

- `J E s q X i`: `X.Before q` and `q` is row-0 sealed at `s` against any `Visit`
  producing `E t (X.rename f) l` for some `l < i`.
- `J.carry`, `J.excludes`: persistence under full prefix `Carry`, and exclusion of
  any actual smaller witness `l < i` when `q` is row-0 live.
- `min_visit`: whenever `s.e 0 q u`, `s.e 0 u s.a`, `s.e 1 y s.a`, `X.Before q`,
  and `E s X i`, some `Visit` at `u` realizes both `E` and `J` for some `l ≤ i`
  (via a `Ban` predicate, strong induction on `i`, and a single row-1 `fork_all`).
- `Pool.minimum_generic`: for any persistent `E : Eval Tag`, generically every
  realized `(x, i)` admits a realized least numeric witness `l`.
-/

set_option autoImplicit false

open Z2BMS.Matrix

namespace TR0.Upper

/-- A name `X` supported below `q` is sealed at row 0 against any `Visit` realizing
an `E`-witness strictly smaller than `i`. -/
def J {Tag : Type} (E : Eval Tag) (s : Site) (q : Nat)
    (X : Z2BMS.Model.Name Tag) (i : Nat) : Prop :=
  X.Before q ∧ Seal s 0 q (fun t f => ∃ l < i, E t (X.rename f) l)

/-- `J` persists under any full prefix `Carry` transport. -/
theorem J.carry {Tag : Type} {E : Eval Tag} {s t : Site} {q i : Nat}
    {X : Z2BMS.Model.Name Tag} {f : Nat → Nat}
    (h : J E s q X i) (hc : Carry s t s.a f) :
    J E t (f q) (X.rename f) i := by
  refine ⟨Z2BMS.Model.Name.before_rename (fun _ hr => hc.mono hr) h.1, ?_⟩
  have hseal := h.2.carry hc
  simpa only [Z2BMS.Model.Name.rename_comp] using hseal

/-- A row-0 live key satisfying `J E s q X i` excludes every actual witness `l < i`. -/
theorem J.excludes {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s : Site} {q i l : Nat} {X : Z2BMS.Model.Name Tag}
    (hlive : s.e 0 q s.a) (hJ : J E s q X i)
    (hl : l < i) (hEl : E s X l) : False :=
  hJ.2.excludes hlive fun _ _ hj => by
    have hfix : X.rename _ = X :=
      (Z2BMS.Model.Name.rename_congr_of_before hj.fix hJ.1).trans
        (Z2BMS.Model.Name.rename_id X)
    refine ⟨l, hl, ?_⟩
    rw [hfix]
    have h := hE hj.keep X l hEl
    rwa [Z2BMS.Model.Name.rename_id] at h

/-- Lift a `Visit` at `f u` back along a prefix `Carry` whose domain contains `u`. -/
private theorem liftVisit {s t v : Site} {p u : Nat} {f g : Nat → Nat}
    (hc : Carry s t p f) (hvis : Visit t v (f u) g) (hu : u < p) :
    Visit s v u (g ∘ f) where
  mono := hvis.mono.comp hc.mono
  room := fun _ hx => hvis.room _ (hc.mono hx)
  edge := fun hy e => hvis.edge (hc.mono hy) (hc.edge (lt_trans hy hu) e)
  le := le_of_lt (lt_of_lt_of_le hvis.down hc.le)
  down := lt_of_lt_of_le hvis.down hc.le
  enter := fun e => hvis.enter (hc.edge hu e)

/-- No `Visit` to `u` realizes both `E` and `J` for any `l ≤ n`. -/
private def Ban {Tag : Type} (E : Eval Tag) (s : Site) (q u : Nat)
    (X : Z2BMS.Model.Name Tag) (n : Nat) : Prop :=
  ∀ t f, Visit s t u f → ∀ l ≤ n, E t (X.rename f) l → ¬ J E t (f q) (X.rename f) l

private theorem Ban.carry {Tag : Type} {E : Eval Tag} {s t : Site} {p q u n : Nat}
    {X : Z2BMS.Model.Name Tag} {f : Nat → Nat}
    (hB : Ban E s q u X n) (hc : Carry s t p f) (hu : u < p) :
    Ban E t (f q) (f u) (X.rename f) n := by
  intro v g hvis l hl hEl hJl
  simp only [Z2BMS.Model.Name.rename_comp] at hEl hJl
  exact hB v (g ∘ f) (liftVisit hc hvis hu) l hl hEl hJl

private theorem Ban.mono {Tag : Type} {E : Eval Tag} {s : Site} {q u m n : Nat}
    {X : Z2BMS.Model.Name Tag} (hB : Ban E s q u X n) (hmn : m ≤ n) :
    Ban E s q u X m :=
  fun t f hvis l hl => hB t f hvis l (hl.trans hmn)

private theorem Ban.blocks {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s : Site} {q u n : Nat} {X : Z2BMS.Model.Name Tag}
    (hB : Ban E s q u X n) (hqu : q < u) (hu_live : s.e 0 u s.a)
    (hEn : E s X n) (hJn : J E s q X n) : False := by
  obtain ⟨t, f, hj⟩ := jump hu_live (le_refl u) hu_live.lt
  have hfix_q : f q = q := hj.fix q hqu
  have hfix_X : X.rename f = X :=
    (Z2BMS.Model.Name.rename_congr_of_before
      (fun r hr => hj.fix r (lt_trans hr hqu)) hJn.1).trans
      (Z2BMS.Model.Name.rename_id X)
  have hEt : E t (X.rename f) n := by
    rw [hfix_X]
    have h := hE hj.keep X n hEn
    rwa [Z2BMS.Model.Name.rename_id] at h
  have hJt : J E t (f q) (X.rename f) n := by
    rw [hfix_q, hfix_X]
    simpa only [Z2BMS.Model.Name.rename_id, id_eq] using hJn.carry hj.keep
  exact hB t f hj.toVisit n (le_refl n) hEt hJt

private theorem Ban.force {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s : Site} {q u d n : Nat} {X : Z2BMS.Model.Name Tag}
    (hB : Ban E s q u X n) (hX : X.Before q) (hqu : q < u)
    (hu_live : s.e 0 u s.a) (hEn : E s X n)
    (hqd : s.e 0 q d) (hd : d < s.a) :
    ∃ t f, Visit s t d f ∧ ∃ l < n, E t (X.rename f) l := by
  by_contra hno
  apply hB.blocks hE hqu hu_live hEn
  refine ⟨hX, d, hqd, hd, ?_⟩
  intro t f hvis ⟨l, hl, hEl⟩
  exact hno ⟨t, f, hvis, l, hl, hEl⟩

/-- Given `q <₀ u <₀ s.a`, a row-1 edge into `s.a`, `X.Before q`, and `E s X i`,
some `Visit` to `u` realizes both `E` and `J` for a witness `l ≤ i`. -/
theorem min_visit {Tag : Type} {E : Eval Tag} (hE : Persistent E)
    {s : Site} {q u y i : Nat} {X : Z2BMS.Model.Name Tag}
    (hqu : s.e 0 q u) (hu_live : s.e 0 u s.a) (hy : s.e 1 y s.a)
    (hX : X.Before q) (hEi : E s X i) :
    ∃ t f, Visit s t u f ∧ ∃ l ≤ i,
      E t (X.rename f) l ∧ J E t (f q) (X.rename f) l := by
  by_contra hno
  have hB : Ban E s q u X i := fun t f hvis l hl hEl hJl =>
    hno ⟨t, f, hvis, l, hl, hEl, hJl⟩
  have suffice : ∀ (n : Nat) (t : Site) (q' u' : Nat) (X' : Z2BMS.Model.Name Tag)
      (r : Nat → Nat),
      Ban E t q' u' X' n → X'.Before q' → q' < u' → t.e 0 u' t.a →
      E t X' n → r n < t.a →
      (∀ c ≤ n, t.e 0 q' (r c) ∧ t.e 0 u' (r c)) →
      (∀ c m, c < m → m ≤ n → t.e 0 (r c) (r m)) → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t q' u' X' r bar hX' hq'u' hu'live hEn at_n links order
      obtain ⟨v, f, hvis, l, hlt, hEl⟩ :=
        bar.force hE hX' hq'u' hu'live hEn (links n le_rfl).1 at_n
      have hu'd : t.e 0 u' (r n) := (links n le_rfl).2
      refine ih l hlt v (f q') (f u') (X'.rename f) (f ∘ r)
        ((bar.carry hvis.toCarry hu'd.lt).mono hlt.le)
        (Z2BMS.Model.Name.before_rename (fun _ hr => hvis.mono hr) hX')
        (hvis.mono hq'u')
        (hvis.enter hu'd)
        hEl
        (hvis.room _ (order l n hlt le_rfl).lt)
        ?_ ?_
      · intro c hc
        have old := links c (hc.trans hlt.le)
        have hcd : r c < r n := (order c n (lt_of_le_of_lt hc hlt) le_rfl).lt
        exact ⟨hvis.edge hcd old.1, hvis.edge hcd old.2⟩
      · intro c m hcm hml
        have hmd : r m < r n := (order m n (lt_of_le_of_lt hml hlt) le_rfl).lt
        exact hvis.edge hmd (order c m hcm (hml.trans hlt.le))
  obtain ⟨B, hf, _⟩ := fork_all s.inside hy (i + 1)
  let r : Nat → Nat := fun c => SSO.shift y s.a c y
  let t : Site := ⟨B, r (i + 1), hf.fit hy.lt⟩
  have hcarry : Carry s t s.a id :=
    { mono := strictMono_id
      room := fun c hc => by
        show c < SSO.shift y s.a (i + 1) y
        rw [SSO.shift_head]
        omega
      edge := fun hy' e => hf.old hy' e
      le := le_of_lt hf.down }
  have hBt : Ban E t q u X i := by
    simpa only [Z2BMS.Model.Name.rename_id, id_eq] using hB.carry hcarry hu_live.lt
  have hEt : E t X i := by
    simpa only [Z2BMS.Model.Name.rename_id] using hE hcarry X i hEi
  have hu_t : t.e 0 u t.a := hf.feed (Nat.le_refl (i + 1)) Nat.zero_lt_one hu_live
  have hr_i : r i < t.a :=
    (hf.chain (Nat.lt_succ_self i) (Nat.le_refl (i + 1)) Nat.zero_lt_one).lt
  exact suffice i t q u X r hBt hX hqu.lt hu_t hEt hr_i
    (fun c hc =>
      ⟨hf.feed (by omega) Nat.zero_lt_one (hqu.trans hu_live),
       hf.feed (by omega) Nat.zero_lt_one hu_live⟩)
    (fun c m hcm hmi => hf.chain hcm (by omega) Nat.zero_lt_one)

/-- Single-key high refresh that additionally exposes `G.s.e 0 d' G.s.a` for the
returned stopping point `d'`. -/
private theorem high_refresh_key {n : Nat} (F : Frame n) (hpos : 0 < F.size) :
    ∃ (G : Frame n) (q d' : Nat),
      Move F G id ∧
      G.size = F.size - 1 ∧
      rank G.s.A < rank F.s.A ∧
      (∀ c, c < F.s.a → c < G.w) ∧
      F.s.a ≤ q ∧
      G.live n q ∧
      G.s.e (n + 1) G.w d' ∧
      G.s.e 0 d' G.s.a ∧
      d' < G.s.a ∧
      ∀ c, c < G.size → G.v c < d' := by
  let m := F.size - 1
  have hm : m < F.size := by omega
  obtain ⟨B, hf⟩ := SSO.fork F.s.inside F.hi 1
  let f : Nat → Nat := SSO.shift F.w F.s.a 1
  let q : Nat := SSO.shift F.w F.s.a 0 F.w
  have hmono : StrictMono f := SSO.shift_mono hf.lt
  have hzm_lt : F.z m < F.s.a := lt_trans (F.zv hm).lt (F.v_lt hm)
  have hxm_lt : F.x m < F.s.a := lt_trans (F.xz hm).lt hzm_lt
  let t : Site := ⟨B, f (F.z m), hf.fit hzm_lt⟩
  have hvis : Visit F.s t (F.z m) f :=
    { mono := hmono
      room := fun _ hx => hmono hx
      edge := fun hy e => hf.map (lt_trans hy hzm_lt) e
      le := le_of_lt hf.down
      down := hf.down
      enter := fun e => hf.map hzm_lt e }
  let G : Frame n :=
    F.rebase (m := m) (d := F.z m) (le_of_lt hm) (F.wz hm)
      (fun hi => lt_trans (F.sep hi hm) (F.xz hm).lt) hzm_lt hvis
  have ha_le_q : F.s.a ≤ q := by simp [q, SSO.shift_head]
  have hq_live : G.live n q := hf.chain Nat.zero_lt_one (Nat.le_refl 1) (Nat.lt_succ_self n)
  have ha_lt_w : ∀ c, c < F.s.a → c < G.w := fun c hc =>
    lt_of_lt_of_le hc (le_trans ha_le_q (le_of_lt hq_live.lt))
  have hmove : Move F G id :=
    { file :=
        { mono := strictMono_id
          room := fun c hc => lt_trans (ha_lt_w c hc) G.hi.lt
          edge := fun hy e => hf.old hy e
          le := le_of_lt hf.down }
      live := fun hj hlive =>
        hf.feed (Nat.le_refl 1) (Nat.lt_succ_of_le hj)
          (hlive.trans (F.hi.lower (Nat.lt_succ_of_le hj))) }
  exact ⟨G, q, f (F.x m), hmove, rfl, hf.down, ha_lt_w, ha_le_q, hq_live,
    hf.map hxm_lt (F.wx hm), hf.map hzm_lt (F.xz hm), hmono (F.xz hm).lt,
    fun _ hc => hmono (F.sep hc hm)⟩

namespace Pool

/-- For any persistent `E : Eval Tag`, generically every realized `(x, i)` admits a
register `l` realizing `E` whose numeric slot is minimal among all realized `j`. -/
theorem minimum_generic {Tag : Type} {k : Nat} (E : Eval Tag) (hE : Persistent E) :
    (basis Tag k).Generic (fun L =>
      ∀ x i : Nat,
        L (fun p => E p.F.s (p.reg x).name (p.reg i).num) →
        ∃ l : Nat,
          L (fun p => E p.F.s (p.reg x).name (p.reg l).num) ∧
          ∀ j : Nat,
            L (fun p => (p.reg j).num < (p.reg l).num) →
            ¬ L (fun p => E p.F.s (p.reg x).name (p.reg j).num)) := by
  have hgen :
      (basis Tag k).Generic (fun L =>
        ∀ x : Nat, ∀ i : Nat,
          L (fun p => E p.F.s (p.reg x).name (p.reg i).num) →
          ∃ l, max x i + 1 ≤ l ∧
            L (fun p =>
              E p.F.s (p.reg x).name (p.reg l).num ∧
              J E p.F.s (p.reg l).key (p.reg x).name (p.reg l).num ∧
              p.F.live 0 (p.reg l).key)) := by
    refine SSO.Forcing.Generic.forall' fun x => SSO.Forcing.Generic.forall' fun i => ?_
    refine demand_one
      (fun p => E p.F.s (p.reg x).name (p.reg i).num)
      (fun l p =>
        E p.F.s (p.reg x).name (p.reg l).num ∧
        J E p.F.s (p.reg l).key (p.reg x).name (p.reg l).num ∧
        p.F.live 0 (p.reg l).key)
      (max x i + 1) 1 ?_
    intro p a hcost hpre hbound
    obtain ⟨G, q, d', hFG, hGsize, hGrank, hold_lt, ha_le_q, hq_live,
      hd_edge, hd_a, hd_lt, hv_lt⟩ := high_refresh_key p.F (by omega)
    have hq_live0 : G.s.e 0 q G.w := hq_live.lower (Nat.zero_lt_succ k)
    have hqd : G.s.e 0 q d' := hq_live0.trans (hd_edge.lower (Nat.zero_lt_succ (k + 1)))
    have hGw_hi : G.s.e 1 G.w G.s.a := G.hi.lower (show 1 < k + 2 by omega)
    have hX_before : (p.reg x).name.Before q :=
      fun c hc => lt_of_lt_of_le ((p.ok x).2 c hc) ha_le_q
    have hEG : E G.s (p.reg x).name (p.reg i).num := by
      simpa only [Z2BMS.Model.Name.rename_id] using
        hE hFG.file (p.reg x).name (p.reg i).num hpre
    obtain ⟨t, f, hvis, l, _, hEl, hJl⟩ :=
      min_visit hE hqd hd_a hGw_hi hX_before hEG
    let H : Frame (k + 1) :=
      G.rebase (m := G.size) (d := d') (le_refl G.size) hd_edge
        (fun hc => hv_lt _ hc) hd_lt hvis
    have hrank : rank H.s.A < rank p.F.s.A := lt_trans hvis.down hGrank
    have hmove : Move p.F H f :=
      { file :=
          { mono := hvis.mono
            room := fun c hc => hvis.room c (lt_trans (hold_lt c hc) hd_edge.lt)
            edge := fun hy e =>
              hvis.edge (lt_trans (hold_lt _ hy) hd_edge.lt) (hFG.file.edge hy e)
            le := le_of_lt hrank }
        live := fun hj hx => hvis.edge hd_edge.lt (hFG.live hj hx) }
    have hHlive : H.live 0 (f q) := hvis.edge hd_edge.lt hq_live0
    let out : Z2BMS.Model.Cell Tag := ⟨l, f q, .seed⟩
    have hout : out.Before H.s.a :=
      ⟨hvis.room q hqd.lt, Z2BMS.Model.Name.before_seed H.s.a⟩
    have hHsize : H.size = G.size := rfl
    refine ⟨H, f, out, hmove, by omega, hout, ?_⟩
    intro r g hHr hagree hreg
    have hx_lt : x < a := by omega
    rw [hagree x hx_lt, hreg]
    simp only [Z2BMS.Model.Cell.rename_name, Z2BMS.Model.Cell.rename_num,
      Z2BMS.Model.Cell.rename_key]
    refine ⟨?_, ?_, hHr.live (Nat.zero_le (k + 1)) hHlive⟩
    · simpa only [Z2BMS.Model.Name.rename_comp] using hE hHr.file _ l hEl
    · simpa only [Z2BMS.Model.Name.rename_comp] using hJl.carry hHr.file
  exact hgen.imp fun L h x i hxi => by
    obtain ⟨l, _, hl⟩ := h x i hxi
    refine ⟨l, L.imp hl fun _ hp => hp.1, fun j hlt hj => ?_⟩
    obtain ⟨p, ⟨_, hJ, hlive⟩, hltp, hjp⟩ := L.some (L.both hl (L.both hlt hj))
    exact J.excludes hE (hlive.trans (p.F.hi.lower (Nat.zero_lt_succ (k + 1)))) hJ hltp hjp

end Pool

end TR0.Upper
