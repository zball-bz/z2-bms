import TR0.Lower.Nest
import TR0.Lower.SharpLaws

/-!
# Final tip laws and arithmetic guard

Defines `FinalTip` and the first-order interface `Tips` characterizing
nonempty nodes, diagonal insertion maps, scoped tall headers, and terminal
bar/unit tips under `N.run`. Proves `tipsNat` on the standard model
`sharpGround`, `gearNat h`, `nestNat h`, and certifies `tipsGuard` as a
`Uniform.Guard` for effective families matching the standard realization.
-/

namespace TR0.LowerBound

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open DiagramColumns (Num below succ)
open FormalEndpoint (number)
open BMSBounds.Forest
open BMSBounds.Forest.Uniform (Guard)
open StandardCertificateTrace (below_iff)
open Encodable (encode)

/-- A terminal tip node over a prefix `B` valid at `succ d` and leaf depth `l`
admits only `N.run` steps with target header `r` and no holes below `d`. -/
def FinalTip {M : Uniform.Model} (D : Ops M) (N : Nest M)
    (d f B l v r : Num M) : Prop :=
  (∀ z, D.step d (D.node d f (D.join B (D.node l v D.nil))) z →
    ∃ m, z = D.node d f (N.run B d l r m)) ∧
  (∀ i e b z, below i d →
    ¬ D.hole (D.node d f (D.join B (D.node l v D.nil))) i e b z)

/-- First-order tip axioms for a forest algebra `D`, gear `J`, and
nested-branch code `N` at header height `h`. -/
structure Tips {M : Uniform.Model} (D : Ops M) (J : Gear M) (N : Nest M) (h : Nat) : Prop where
  ne : ∀ d f g, D.node d f g ≠ D.nil
  ins : ∀ d, D.emb (succ d) (succ (succ d)) (N.ins d) ∧
    ∀ i, below i (succ d) → D.idx (N.ins d) i = i
  tall : ∀ d f, Scoped D h d f →
    ∀ k i, D.edge (N.tall d f) k i → below k (number M h) ∧ i = d
  bar : ∀ d f B l, D.valid (succ d) B → below d l →
    FinalTip D N d f B l (J.bar d) (N.tall d f)
  one : ∀ d f B l, D.valid (succ d) B → below d l →
    FinalTip D N d f B l (J.one d) f

private theorem number_std (n : Nat) : number fullModel n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [number, ih]; rfl

private theorem append_singleton_eq {a b : Word.Text} {x y : Word.Point}
    (eq : a ++ [x] = b ++ [y]) : a = b ∧ x = y := by
  have hlen : a.length = b.length := by
    have := congrArg List.length eq
    simp at this
    omega
  exact ⟨List.append_inj_left eq hlen, (List.cons.inj (List.append_inj_right eq hlen)).1⟩

private theorem word_tip (d f B l v : Nat) :
    Word.word (sharpGround.node d f (sharpGround.join B (sharpGround.node l v sharpGround.nil))) =
      ((d, f) :: Word.word B) ++ [(l, v)] := by
  change Word.word (encode ((d, f) :: Word.word (encode (Word.word B ++
    Word.word (encode ((l, v) :: Word.word (encode ([] : Word.Text)))))))) = _
  simp only [Word.word_code, List.cons_append]

private theorem bar_get (h d k : Nat) :
    Word.get (barCode h d) k = if k < h + 1 then d + 1 else 0 := by
  simp only [Word.get, barCode, Word.digits_code]
  split
  · rename_i hk
    simp [hk]
  · rename_i hk
    simp [hk]

private theorem bar_mark_top (h d : Nat) : Word.mark (barCode h d) h d := by
  simp [Word.mark, bar_get]

private theorem bar_zero_after (h d k : Nat) (hk : h < k) :
    Word.get (barCode h d) k = 0 := by
  rw [bar_get, if_neg (by omega)]

private theorem bar_only (h d r i : Nat) (hm : Word.mark (barCode h d) r i) : i = d := by
  unfold Word.mark at hm
  rw [bar_get] at hm
  split at hm <;> omega

private theorem one_get (h d k : Nat) :
    Word.get ((gearNat h).one d) k = if k = 0 then d + 1 else 0 := by
  change Word.get (encode ((d + 1) :: List.replicate h 0)) k = _
  cases k with
  | zero =>
    simp only [Word.get, Word.digits_code, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte]
  | succ k =>
    simp only [Word.get, Word.digits_code, List.getElem?_cons_succ,
      List.getElem?_replicate, Nat.succ_ne_zero, ↓reduceIte]
    split <;> rfl

private theorem one_mark_zero (h d : Nat) : Word.mark ((gearNat h).one d) 0 d := by
  simp [Word.mark, one_get]

private theorem one_zero_after (h d k : Nat) (hk : 0 < k) :
    Word.get ((gearNat h).one d) k = 0 := by
  rw [one_get, if_neg (by omega)]

private theorem one_only (h d r i : Nat) (hm : Word.mark ((gearNat h).one d) r i) : i = d := by
  unfold Word.mark at hm
  rw [one_get] at hm
  split at hm <;> omega

private theorem mix_zero (f v : Nat) : Word.mix 0 f v = f := by
  simp only [Word.mix, List.take_zero, List.nil_append, List.drop_zero, Word.code_digits]

private theorem node_run_eq (h d f B l target m : Nat) :
    sharpGround.node d f ((nestNat h).run B d l target m) =
      encode ((d, f) :: Word.branches (Word.word B) d l target m) := by
  change encode ((d, f) :: Word.word (encode (Word.branches (Word.word B) d l target m))) = _
  rw [Word.word_code]

private theorem finalTip_of_leaf {h d f B l v r0 target : Nat}
    (vB : Word.ok (d + 1) (Word.word B)) (_dl : d < l)
    (hm0 : Word.mark v r0 d)
    (hzero : ∀ k, r0 < k → Word.get v k = 0)
    (honly : ∀ r i, Word.mark v r i → i = d)
    (htgt : Word.mix r0 f v = target) :
    FinalTip sharpGround (nestNat h) d f B l v target := by
  constructor
  · intro z hs
    change SharpStep d
      (Word.word (sharpGround.node d f (sharpGround.join B (sharpGround.node l v sharpGround.nil))))
      (Word.word z) at hs
    rw [word_tip] at hs
    rcases hs with ⟨x, eq⟩ | ⟨p, i, e, u, l', v', eq, _, _, _, body⟩
    · obtain ⟨hz, _⟩ := append_singleton_eq eq
      refine ⟨0, ?_⟩
      rw [node_run_eq, Word.branches_zero, hz, Word.code_word]
    · have eq' : ((d, f) :: Word.word B) ++ [(l, v)] = (p ++ (i, e) :: u) ++ [(l', v')] := by
        simpa [List.append_assoc] using eq
      obtain ⟨hpref, hlast⟩ := append_singleton_eq eq'
      have hl' : l' = l := (Prod.mk.inj hlast).1.symm
      have hv' : v' = v := (Prod.mk.inj hlast).2.symm
      rw [hl', hv'] at body
      rcases body with ⟨_, hvz, _⟩ | ⟨r', m, hmr, hrz, hz⟩
      · exfalso
        have := hvz r0
        unfold Word.mark at hm0
        omega
      · have hid : i = d := honly r' i hmr
        rw [hid] at hpref hz
        cases p with
        | cons x p' =>
          exfalso
          have htail : p' ++ (d, e) :: u = Word.word B := (List.cons.inj hpref).2.symm
          have hmem : (d, e) ∈ Word.word B := by rw [← htail]; simp
          have hge : d + 1 ≤ d := vB.1 (d, e) hmem
          omega
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hpref
          obtain ⟨hde, hu⟩ := hpref
          have he : e = f := (Prod.mk.inj hde).2.symm
          have hr_eq : r' = r0 := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := hrz r0 hlt
              unfold Word.mark at hm0
              omega
            · have := hzero r' hgt
              unfold Word.mark at hmr
              omega
          refine ⟨m, ?_⟩
          have hz' : Word.word z = (d, f) :: Word.branches (Word.word B) d l target m := by
            rw [he, ← hu, hr_eq, htgt] at hz
            simpa using hz
          rw [node_run_eq, ← hz', Word.code_word]
  · intro i e b z hi hhole
    have hlt : (i : Nat) < d := (below_iff ..).mp hi
    change Word.slot
      (Word.word (sharpGround.node d f (sharpGround.join B (sharpGround.node l v sharpGround.nil))))
      i e (Word.word b) (Word.word z) at hhole
    rw [word_tip] at hhole
    obtain ⟨u, l', v', r', eq, hmr, _, _⟩ := hhole
    obtain ⟨_, hlast⟩ := append_singleton_eq eq
    have hv' : v' = v := (Prod.mk.inj hlast).2.symm
    rw [hv'] at hmr
    exact Nat.ne_of_lt hlt (honly r' i hmr)

/-- Standard-model verification of `Tips` for every header height `h`. -/
theorem tipsNat (h : Nat) : Tips sharpGround (gearNat h) (nestNat h) h where
  ne d f g heq := by
    have h1 := congrArg Word.word heq
    dsimp only [sharpGround, Word.ground] at h1
    rw [Word.word_code, Word.word_code] at h1
    exact List.cons_ne_nil _ _ h1
  ins d := by
    refine ⟨Word.emb_insert (Nat.lt_succ_self d), ?_⟩
    intro i hi
    have hlt : i < d + 1 := (below_iff ..).mp hi
    dsimp only [sharpGround, Word.ground, nestNat]
    rw [Word.idx_insert, if_pos hlt]
  tall d f sc k i he := by
    change Word.mark (Word.mix h f (barCode h d)) k i at he
    unfold Word.mark at he
    rw [Word.get_mix (bar_mark_top h d) f k] at he
    by_cases hk : (k : Nat) < h
    · rw [if_pos hk, bar_get, if_pos (Nat.lt_succ_of_lt hk)] at he
      refine ⟨?_, (Nat.succ.inj he).symm⟩
      rw [number_std]
      exact (below_iff ..).mpr hk
    · rw [if_neg hk] at he
      have hsc := (sc k i he).1
      rw [number_std] at hsc
      exact (hk ((below_iff ..).mp hsc)).elim
  bar d f B l vB dl :=
    finalTip_of_leaf vB ((below_iff ..).mp dl)
      (bar_mark_top h d) (bar_zero_after h d) (bar_only h d) rfl
  one d f B l vB dl :=
    finalTip_of_leaf vB ((below_iff ..).mp dl)
      (one_mark_zero h d) (one_zero_after h d) (one_only h d) (mix_zero f _)

private theorem ne_ar {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (_j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (_a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ => ∀ d f g, (D M).node d f g ≠ (D M).nil) := by
  nest_numeric e _j _t _a

private theorem ins_ar {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (_j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ d, (D M).emb (succ d) (succ (succ d)) ((N M).ins d) ∧
        ∀ i, below i (succ d) → (D M).idx ((N M).ins d) i = i) := by
  nest_numeric e _j _t a

private theorem tall_ar {h : Nat} {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (_j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ d f, Scoped (D M) h d f →
        ∀ k i, (D M).edge ((N M).tall d f) k i → below k (number M h) ∧ i = d) := by
  dsimp only [Scoped]
  nest_numeric e _j _t a

private theorem bar_ar {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ d f B l, (D M).valid (succ d) B → below d l →
        FinalTip (D M) (N M) d f B l ((J M).bar d) ((N M).tall d f)) := by
  dsimp only [FinalTip]
  nest_numeric e j _t a

private theorem one_ar {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    {T : TR0.Order.Family} (e : Uniform.Effective D) (j : Gear.Effective J)
    (_t : TR0.Order.Effective T) (a : Nest.Effective N) :
    Uniform.closed.Ar (fun M _ =>
      ∀ d f B l, (D M).valid (succ d) B → below d l →
        FinalTip (D M) (N M) d f B l ((J M).one d) f) := by
  dsimp only [FinalTip]
  nest_numeric e j _t a

/-- Uniform arithmetic guard certifying `Tips` for effective forest, gear, and
nested-branch families matching `sharpGround`, `gearNat h`, and `nestNat h`. -/
theorem tipsGuard {h : Nat} {D : Uniform.Algebra} {J : Gear.Family} {N : Nest.Family}
    (e : Uniform.Effective D) (j : Gear.Effective J) (a : Nest.Effective N)
    (hD : D fullModel = sharpGround) (hJ : J fullModel = gearNat h)
    (hN : N fullModel = nestNat h) :
    Guard (fun M => Tips (D M) (J M) (N M) h) := by
  obtain ⟨_, t, _⟩ := TR0.Order.tapes
  have c : Tips (D fullModel) (J fullModel) (N fullModel) h := by
    rw [hD, hJ, hN]
    exact tipsNat h
  have g0 := Guard.ofTrue (fun M => @Tips.mk M (D M) (J M) (N M) h)
  have g1 := g0.use (ne_ar e j t a) c.ne
  have g2 := g1.use (ins_ar e j t a) c.ins
  have g3 := g2.use (tall_ar e j t a) c.tall
  have g4 := g3.use (bar_ar e j t a) c.bar
  have g5 := g4.use (one_ar e j t a) c.one
  exact g5

#print axioms tipsNat
#print axioms tipsGuard

end TR0.LowerBound
