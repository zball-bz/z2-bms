import Z2BM4.Source.Foundation.BMS.SeedExpansion
import Z2BM4.Source.Foundation.BMS.Lemma25

open YesMetaZFC.BMS

namespace Z2BMS.Matrix

/-! ## Lexicographic well-foundedness on fixed-length `List Nat` -/

private def LexLT : List Nat → List Nat → Prop
  | a :: as, b :: bs => a < b ∨ (a = b ∧ LexLT as bs)
  | _, _ => False

private def FixedLex (h : Nat) (x y : List Nat) : Prop :=
  x.length = h ∧ y.length = h ∧ LexLT x y

private theorem acc_fixedLex : ∀ (h : Nat) (l : List Nat), l.length = h →
    Acc (FixedLex h) l
  | 0, [], _ =>
      Acc.intro [] fun y hrel => by
        cases y with
        | nil => exact False.elim hrel.2.2
        | cons _ _ => exact False.elim hrel.2.2
  | h + 1, a :: as, hl => by
      have inner : ∀ (m : Nat) (bs : List Nat), bs.length = h →
          Acc (FixedLex (h + 1)) (m :: bs) := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ihm =>
            intro bs hbs
            have hbsAcc : Acc (FixedLex h) bs := acc_fixedLex h bs hbs
            induction hbsAcc with
            | intro bs _ ihbs =>
                apply Acc.intro
                rintro y ⟨hyLen, _, hyLex⟩
                cases y with
                | nil => simp at hyLen
                | cons b cs =>
                    have hcs : cs.length = h := Nat.succ.inj hyLen
                    rcases hyLex with hlt | ⟨heq, htail⟩
                    · exact ihm b hlt cs hcs
                    · subst b
                      exact ihbs cs ⟨hcs, hbs, htail⟩ hcs
      exact inner a as (Nat.succ.inj hl)

private theorem lexLT_of_first_diff :
    ∀ {x y : List Nat} {i vx vy : Nat},
      (∀ j, j < i → x[j]? = y[j]?) →
      x[i]? = some vx →
      y[i]? = some vy →
      vx < vy →
      LexLT x y
  | [], _, _, _, _, _, hx, _, _ => by simp at hx
  | _, [], _, _, _, _, _, hy, _ => by simp at hy
  | a :: as, b :: bs, 0, vx, vy, _, hx, hy, hlt => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy
      exact Or.inl hlt
  | a :: as, b :: bs, i + 1, vx, vy, hEq, hx, hy, hlt => by
      have hHead := hEq 0 (Nat.zero_lt_succ i)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hHead
      subst hHead
      refine Or.inr ⟨rfl, lexLT_of_first_diff (i := i) ?_ ?_ ?_ hlt⟩
      · intro j hj
        simpa only [List.getElem?_cons_succ] using hEq (j + 1) (Nat.succ_lt_succ hj)
      · simpa only [List.getElem?_cons_succ] using hx
      · simpa only [List.getElem?_cons_succ] using hy

/-! ## Local BMS helpers -/

private theorem greatestBelow?_congr {k : Nat} {p q : Nat → Bool}
    (hEq : ∀ c, c < k → p c = q c) :
    greatestBelow? k p = greatestBelow? k q := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [greatestBelow?, hEq k (Nat.lt_succ_self k)]
      rw [ih (fun c hc => hEq c (Nat.lt_succ_of_lt hc))]

private theorem greatestBelow?_eq_of_false_above {a u : Nat} {p q : Nat → Bool}
    (hle : u ≤ a)
    (hFalse : ∀ c, u ≤ c → c < a → p c = false)
    (hEq : ∀ c, c < u → p c = q c) :
    greatestBelow? a p = greatestBelow? u q := by
  induction a with
  | zero =>
      have hu : u = 0 := Nat.eq_zero_of_le_zero hle
      subst hu
      rfl
  | succ a ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact greatestBelow?_congr hEq
      · have hle' : u ≤ a := Nat.le_of_lt_succ hlt
        simp only [greatestBelow?, hFalse a hle' (Nat.lt_succ_self a),
          Bool.false_eq_true, ↓reduceIte]
        exact ih hle' (fun c hc1 hc2 => hFalse c hc1 (Nat.lt_succ_of_lt hc2))

private theorem parent_eq_of_entry?_eq_below_rows {left right : BMSArray} :
    ∀ (row target : Nat),
      target < left.length →
      target < right.length →
      (∀ col, col ≤ target → ∀ j, j ≤ row → entry? left col j = entry? right col j) →
      parent row left target = parent row right target
  | 0, target, hLeft, hRight, hEntry => by
      apply parent_congr_below_target hLeft hRight
      intro cand hCand
      exact parentEligible_zero_congr
        (hEntry cand (Nat.le_of_lt hCand) 0 (Nat.le_refl 0))
        (hEntry target (Nat.le_refl target) 0 (Nat.le_refl 0))
  | row + 1, target, hLeft, hRight, hEntry => by
      apply parent_congr_below_target hLeft hRight
      intro cand hCand
      apply parentEligible_succ_congr
      · apply isAncestor_congr_below
        intro col hCol
        apply parent_eq_of_entry?_eq_below_rows row col (by omega) (by omega)
        intro ec hec j hj
        exact hEntry ec (Nat.le_trans hec hCol) j (Nat.le_trans hj (Nat.le_succ row))
      · exact hEntry cand (Nat.le_of_lt hCand) (row + 1) (Nat.le_refl _)
      · exact hEntry target (Nat.le_refl target) (row + 1) (Nat.le_refl _)

private theorem isAncestor_eq_of_entry?_eq_below_rows {left right : BMSArray}
    {row ancestor target : Nat}
    (hLeft : target < left.length)
    (hRight : target < right.length)
    (hEntry : ∀ col, col ≤ target → ∀ j, j ≤ row → entry? left col j = entry? right col j) :
    isAncestor left row ancestor target = isAncestor right row ancestor target := by
  apply isAncestor_congr_below
  intro col hCol
  exact parent_eq_of_entry?_eq_below_rows row col (by omega) (by omega)
    (fun ec hec j hj => hEntry ec (Nat.le_trans hec hCol) j hj)

private theorem trimZeroRows_eq_self_of_uniform_anchor {arr : BMSArray} {h : Nat}
    (un : UniformHeight h arr) (anchor : List.replicate h 1 ∈ arr) :
    trimZeroRows arr = arr := by
  have hHeight : trimHeight arr = h := by
    apply Nat.le_antisymm (trimHeight_le_of_uniform un)
    have hMem := supportHeight_le_trimHeight_of_mem anchor
    rwa [supportHeight_replicate_one h] at hMem
  unfold trimZeroRows
  rw [hHeight]
  have hMap : arr.map (fun col => col.take h) = arr.map id :=
    List.map_congr_left (fun col hcol => List.take_of_length_le (Nat.le_of_eq (un col hcol)))
  simpa only [List.map_id] using hMap

private theorem getElem?_expandRaw_eq_of_lt_lastIndex {array : ValidArray}
    (context : ExpansionContext array) (index : Nat)
    {column : Nat} (hColumn : column < context.lastIndex) :
    (expandRaw array.raw index)[column]? = array.raw[column]? := by
  by_cases hGood : column < context.parentColumn
  · exact context.getElem?_expandRaw_goodPart index hGood
  · let localColumn := column - context.parentColumn
    have hColumnEq : column = context.parentColumn + localColumn := by
      dsimp only [localColumn]
      omega
    have hLocal : localColumn < context.blockLength := by
      simp only [localColumn, ExpansionContext.blockLength]
      omega
    have hCopyZero := context.getElem?_expandRaw_copy_zero index hLocal
    simpa [ExpansionContext.copyPosition, ExpansionContext.copyStart, hColumnEq] using hCopyZero

private theorem zeroIterate_expansionPath (k : Nat) (B : ValidArray) :
    ExpansionPath B (zeroIterate k B) := by
  induction k with
  | zero => exact .refl B
  | succ k ih =>
      rw [zeroIterate_succ_eq_expand]
      exact .tail ih ⟨0, rfl⟩

private theorem entry?_append_singleton_lt {P : BMSArray} {z : List Nat} {c j : Nat}
    (hc : c < P.length) :
    entry? (P ++ [z]) c j = entry? P c j := by
  unfold entry?
  rw [List.getElem?_append_left hc]

private theorem entry?_append_singleton_eq {P : BMSArray} {z : List Nat} {j : Nat} :
    entry? (P ++ [z]) P.length j = z[j]? := by
  unfold entry?
  simp

private theorem parent_eq_parent_of_maxRow {P : BMSArray} {x y : List Nat} {r u : Nat}
    (hPar : parent r (P ++ [x]) P.length = some u)
    (hY : entry? (P ++ [y]) P.length r = entry? (P ++ [x]) u r)
    (hBelow : ∀ j, j < r → y[j]? = x[j]?) :
    parent r (P ++ [y]) P.length = parent r (P ++ [x]) u := by
  have hLenA : (P ++ [x]).length = P.length + 1 := by simp
  have hLenY : (P ++ [y]).length = P.length + 1 := by simp
  have huLt : u < P.length := parent_some_lt hPar
  have hTargetY : P.length < (P ++ [y]).length := by omega
  have hTargetU : u < (P ++ [x]).length := by omega
  rcases parent_some_entry_lt hPar with ⟨uVal, xVal, huEntry, hxEntry, huLtX⟩
  have hyEntry : entry? (P ++ [y]) P.length r = some uVal := by rw [hY, huEntry]
  rw [parent_eq_greatestBelow?, parent_eq_greatestBelow?]
  simp only [hTargetY, hTargetU, ↓reduceIte]
  apply greatestBelow?_eq_of_false_above (Nat.le_of_lt huLt)
  · intro c huc hca
    cases hEq : parentEligible r (P ++ [y]) P.length c with
    | false => rfl
    | true =>
        exfalso
        have hce : ∀ j, entry? (P ++ [y]) c j = entry? (P ++ [x]) c j := by
          intro j
          rw [entry?_append_singleton_lt hca, entry?_append_singleton_lt hca]
        have hEligX : parentEligible r (P ++ [x]) P.length c = true := by
          cases r with
          | zero =>
              simp only [parentEligible] at hEq ⊢
              rw [hce 0, hyEntry] at hEq
              rw [hxEntry]
              cases hc0 : entry? (P ++ [x]) c 0 with
              | none => simp [hc0] at hEq
              | some cv =>
                  simp only [hc0, decide_eq_true_eq] at hEq ⊢
                  exact Nat.lt_trans hEq huLtX
          | succ s =>
              simp only [parentEligible, Bool.and_eq_true] at hEq ⊢
              have hAncEq : isAncestor (P ++ [y]) s c P.length =
                  isAncestor (P ++ [x]) s c P.length := by
                apply isAncestor_eq_of_entry?_eq_below_rows hTargetY (by omega)
                intro col hcol j hj
                rcases Nat.eq_or_lt_of_le hcol with rfl | hcolLt
                · rw [entry?_append_singleton_eq, entry?_append_singleton_eq]
                  exact hBelow j (Nat.lt_of_le_of_lt hj (Nat.lt_succ_self s))
                · rw [entry?_append_singleton_lt hcolLt, entry?_append_singleton_lt hcolLt]
              refine ⟨by rw [← hAncEq]; exact hEq.1, ?_⟩
              have hLtVal := hEq.2
              rw [hce (s + 1), hyEntry] at hLtVal
              rw [hxEntry]
              cases hcs : entry? (P ++ [x]) c (s + 1) with
              | none => simp [hcs] at hLtVal
              | some cv =>
                  simp only [hcs, decide_eq_true_eq] at hLtVal ⊢
                  exact Nat.lt_trans hLtVal huLtX
        rcases Nat.eq_or_lt_of_le huc with rfl | hlt
        · cases r with
          | zero =>
              simp only [parentEligible, hce 0, hyEntry, huEntry, decide_eq_true_eq] at hEq
              exact Nat.lt_irrefl uVal hEq
          | succ s =>
              simp only [parentEligible, Bool.and_eq_true, hce (s + 1), hyEntry, huEntry,
                decide_eq_true_eq] at hEq
              exact Nat.lt_irrefl uVal hEq.2
        · have hcLe : c ≤ u := parent_some_isGreatest hPar c hca hEligX
          omega
  · intro c hcu
    have hca : c < P.length := Nat.lt_trans hcu huLt
    have hce (j : Nat) : entry? (P ++ [y]) c j = entry? (P ++ [x]) c j := by
      rw [entry?_append_singleton_lt hca, entry?_append_singleton_lt hca]
    cases r with
    | zero =>
        simp only [parentEligible, hce 0, hyEntry, huEntry]
    | succ s =>
        have hAncEq : isAncestor (P ++ [y]) s c P.length =
            isAncestor (P ++ [x]) s c P.length := by
          apply isAncestor_eq_of_entry?_eq_below_rows hTargetY (by omega)
          intro col hcol j hj
          rcases Nat.eq_or_lt_of_le hcol with rfl | hcolLt
          · rw [entry?_append_singleton_eq, entry?_append_singleton_eq]
            exact hBelow j (Nat.lt_of_le_of_lt hj (Nat.lt_succ_self s))
          · rw [entry?_append_singleton_lt hcolLt, entry?_append_singleton_lt hcolLt]
        have hAncU : isAncestor (P ++ [x]) s c P.length = isAncestor (P ++ [x]) s c u :=
          Bool.eq_iff_iff.mpr
            (isAncestor_iff_of_intermediate hcu (parent_succ_some_spec hPar).2.1)
        simp only [parentEligible, hAncEq, hAncU, hce (s + 1), hyEntry, huEntry]

private theorem exists_maximal_of_isAncestor {A : ValidArray} {P : BMSArray} {x : List Nat}
    {h r b : Nat} (raw : A.raw = P ++ [x]) (un : UniformHeight h A.raw)
    (edge : isAncestor A.raw r b P.length = true) :
    r < h ∧ ∃ H u, r ≤ H ∧ H < h ∧
      maximalParentRow A.raw = some H ∧ parent H A.raw P.length = some u := by
  rcases ancestor_entries_lt edge with ⟨bv, xv, _, hxEntry, _⟩
  have hRH : r < h := row_lt_uniformHeight_of_entry?_eq_some un hxEntry
  have hParR : (parent r A.raw P.length).isSome = true := by
    cases hpr : parent r A.raw P.length with
    | none =>
        have hF := isAncestor_eq_false_of_parent_none (ancestor := b) hpr
        simp [hF] at edge
    | some _ => rfl
  have hLen : A.raw.length = P.length + 1 := by simp [raw]
  have hxLen : x.length = h := un x (by simp [raw])
  have hMaxDef : maximalParentRow A.raw =
      greatestBelow? h (fun row => (parent row A.raw P.length).isSome) := by
    unfold maximalParentRow
    rw [hLen]
    have hxGet : A.raw[P.length]? = some x := by simp [raw]
    simp [hxGet, hxLen]
  cases hMax : maximalParentRow A.raw with
  | none =>
      rw [hMaxDef] at hMax
      have hNone := (greatestBelow?_eq_none_iff.mp hMax) r hRH
      simp [hParR] at hNone
  | some H =>
      rw [hMaxDef] at hMax
      have hHlt : H < h := greatestBelow?_some_lt hMax
      have hParHSome : (parent H A.raw P.length).isSome = true :=
        greatestBelow?_some_satisfies hMax
      have hRleH : r ≤ H := greatestBelow?_some_isGreatest hMax r hRH hParR
      cases hParH : parent H A.raw P.length with
      | none => simp [hParH] at hParHSome
      | some u =>
          exact ⟨hRH, H, u, hRleH, hHlt, rfl, hParH⟩

/-! ## Main theorem -/

private theorem expose_aux (h r b : Nat) (P : BMSArray) (anchor : List.replicate h 1 ∈ P) :
    ∀ (x : List Nat), Acc (FixedLex h) x →
      ∀ (A : ValidArray), A.raw = P ++ [x] →
        UniformHeight h A.raw →
        isAncestor A.raw r b P.length = true →
        ∃ Y : ValidArray, ExpansionPath A Y ∧ ∃ y : List Nat,
          Y.raw = P ++ [y] ∧ y.length = h ∧ y.take r = x.take r ∧
          maximalParentRow Y.raw = some r ∧ parent r Y.raw P.length = some b := by
  intro x hxAcc
  induction hxAcc with
  | intro x _ ih =>
      intro A raw un edge
      rcases exists_maximal_of_isAncestor raw un edge with
        ⟨hRH, H, u, hRleH, hHlt, hMax, hPar⟩
      have hxLen : x.length = h := un x (by simp [raw])
      by_cases hDone : H = r ∧ u = b
      · rcases hDone with ⟨rfl, rfl⟩
        exact ⟨A, .refl A, x, raw, hxLen, rfl, hMax, hPar⟩
      · have hLen : A.raw.length = P.length + 1 := by simp [raw]
        let ctx : ExpansionContext A := ⟨P.length, H, u, hLen, hMax, hPar⟩
        have huLt : u < P.length := ctx.parentColumn_lt_lastIndex
        have huBound : u < A.raw.length := by rw [hLen]; omega
        have hPLtA : P.length < A.raw.length := by rw [hLen]; omega
        have hBlockPos : 0 < ctx.blockLength := ctx.blockLength_pos
        have hPrefixRaw : (expandRaw A.raw 1).take P.length = P := by
          apply List.ext_getElem?
          intro c
          by_cases hc : c < P.length
          · rw [List.getElem?_take_of_lt hc,
              getElem?_expandRaw_eq_of_lt_lastIndex ctx 1 hc,
              raw, List.getElem?_append_left hc]
          · have hge : P.length ≤ c := Nat.le_of_not_lt hc
            rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
              List.getElem?_eq_none hge]
        have hAnchorRaw : List.replicate h 1 ∈ expandRaw A.raw 1 := by
          apply List.mem_of_mem_take (i := P.length)
          rwa [hPrefixRaw]
        have unRaw : UniformHeight h (expandRaw A.raw 1) :=
          uniformHeight_expandRaw un
        let A₁ : ValidArray := A.expand 1
        have hA₁Raw : A₁.raw = expandRaw A.raw 1 := by
          change trimZeroRows (expandRaw A.raw 1) = expandRaw A.raw 1
          exact trimZeroRows_eq_self_of_uniform_anchor unRaw hAnchorRaw
        let k : Nat := ctx.blockLength - 1
        have hA₁Len : A₁.raw.length = P.length + 1 + k := by
          rw [hA₁Raw, ctx.length_expandRaw 1]
          simp only [k, ExpansionContext.blockLength, ctx]
          omega
        have hPosCopy : ctx.copyPosition 1 0 = P.length := by
          simp only [ExpansionContext.copyPosition, ExpansionContext.copyStart,
            ExpansionContext.blockLength, ctx]
          omega
        have hCopyGet : A₁.raw[P.length]? =
            (copyBlock A.raw ctx.badPart H u 1 x)[0]? := by
          rw [hA₁Raw, ← hPosCopy]
          have h := ctx.getElem?_expandRaw_copy (index := 1) (copyNumber := 1)
            (localColumn := 0) (Nat.le_refl 1) hBlockPos
          have hxGetD : A.raw[P.length]?.getD [] = x := by simp [raw]
          simpa [ctx, hxGetD] using h
        have hALt : P.length < A₁.raw.length := by omega
        let y : List Nat := A₁.raw[P.length]
        have hYGet : A₁.raw[P.length]? = some y :=
          List.getElem?_eq_some_iff.mpr ⟨hALt, rfl⟩
        have hCopyEqY : (copyBlock A.raw ctx.badPart H u 1 x)[0]? = some y := by
          rw [← hCopyGet, hYGet]
        have hTakeEq : A₁.raw.take (P.length + 1) = P ++ [y] := by
          apply List.ext_getElem?
          intro c
          by_cases hc : c < P.length
          · rw [List.getElem?_take_of_lt (Nat.lt_succ_of_lt hc),
              hA₁Raw, getElem?_expandRaw_eq_of_lt_lastIndex ctx 1 hc,
              raw, List.getElem?_append_left hc, List.getElem?_append_left hc]
          · by_cases hce : c = P.length
            · subst c
              rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), hYGet]
              simp
            · have hgt : P.length + 1 ≤ c := by omega
              rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
                List.getElem?_eq_none (by simp; omega)]
        have unPY : UniformHeight h (P ++ [y]) := by
          intro col hcol
          have hMem : col ∈ A₁.raw := by
            apply List.mem_of_mem_take (i := P.length + 1)
            rwa [hTakeEq]
          exact unRaw col (by rwa [← hA₁Raw])
        have hyLen : y.length = h := unPY y (by simp)
        let Y : ValidArray := zeroIterate k A₁
        have hYRaw : Y.raw = P ++ [y] := by
          rw [raw_zeroIterate k A₁]
          have hSub : A₁.raw.length - k = P.length + 1 := by omega
          rw [hSub, hTakeEq]
          exact trimZeroRows_eq_self_of_uniform_anchor unPY (by simp [anchor])
        have hPath : ExpansionPath A Y :=
          ExpansionPath.trans (ExpansionPath.single ⟨1, rfl⟩) (zeroIterate_expansionPath k A₁)
        -- Coordinate description of `y`.
        have hyEntry (j : Nat) :
            y[j]? = entry? (copyBlock A.raw ctx.badPart H u 1 x) 0 j := by
          unfold entry?
          rw [hCopyEqY]
          rfl
        have hBad0 (j : Nat) : entry? ctx.badPart 0 j = entry? A.raw u j := by
          unfold entry?
          have hb := ctx.getElem?_badPart hBlockPos
          simpa [ctx] using congrArg (fun o => o.bind (fun l => l[j]?)) hb
        have hyBelow (j : Nat) (hj : j < H) : y[j]? = x[j]? := by
          have hjl : j < h := Nat.lt_trans hj hHlt
          rcases exists_entry_of_uniformHeight un huBound hjl with ⟨uj, huj⟩
          rcases exists_entry_of_uniformHeight un hPLtA hjl with ⟨xj, hxj⟩
          have hxGet : x[j]? = some xj := by
            rw [← entry?_append_singleton_eq (P := P) (z := x), ← raw]
            exact hxj
          have hAsc : ascending A.raw H u 0 j = true := by
            simp [ascending, hj]
          have hAncJ : isAncestor A.raw j u P.length = true :=
            isAncestor_of_lt_row hj (direct_parent_isAncestor hPar)
          rcases ancestor_entries_lt hAncJ with ⟨uj', xj', huj', hxj', hlt⟩
          have hujEq : uj' = uj := Option.some.inj (huj'.symm.trans huj)
          have hxjEq : xj' = xj := Option.some.inj (hxj'.symm.trans hxj)
          rw [hujEq, hxjEq] at hlt
          rw [hyEntry j,
            ExpansionContext.entry?_copyBlock_first_of_ascending A.raw ctx.badPart H u 1 j uj xj x
              (by rw [hBad0 j]; exact huj) hAsc hxGet,
            hxGet]
          congr 1
          omega
        have hyAtOrAbove (j : Nat) (hj1 : H ≤ j) (hj2 : j < h) :
            y[j]? = entry? A.raw u j := by
          rcases exists_entry_of_uniformHeight un huBound hj2 with ⟨uj, huj⟩
          have hBadGet : ctx.badPart[0]? = some (A.raw[u]) := by
            have hb := ctx.getElem?_badPart hBlockPos
            simpa [ctx, List.getElem?_eq_some_iff.mpr ⟨huBound, rfl⟩] using hb
          have hColGet : (A.raw[u])[j]? = some uj := by
            unfold entry? at huj
            rw [List.getElem?_eq_some_iff.mpr ⟨huBound, rfl⟩] at huj
            exact huj
          have hNotAsc : ascending A.raw H u 0 j = false := by
            simp [ascending, Nat.not_lt_of_ge hj1]
          rw [hyEntry j,
            ExpansionContext.entry?_copyBlock_of_not_ascending A.raw ctx.badPart H u 1 0 j uj x
              (A.raw[u]) hBadGet hColGet hNotAsc,
            huj]
        -- `y` strictly decreases lexicographically relative to `x`.
        have hLex : FixedLex h y x := by
          refine ⟨hyLen, hxLen, ?_⟩
          rcases parent_some_entry_lt hPar with ⟨uH, xH, huH, hxH, hltH⟩
          have hyH : y[H]? = some uH := by
            rw [hyAtOrAbove H (Nat.le_refl H) hHlt, huH]
          have hxH' : x[H]? = some xH := by
            rw [← entry?_append_singleton_eq (P := P) (z := x), ← raw]
            exact hxH
          exact lexLT_of_first_diff (i := H) (fun j hj => hyBelow j hj) hyH hxH' hltH
        have hTakeR : y.take r = x.take r := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < r
          · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj]
            exact hyBelow j (Nat.lt_of_lt_of_le hj hRleH)
          · have hge : r ≤ j := Nat.le_of_not_lt hj
            rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
              List.getElem?_eq_none (by rw [List.length_take]; omega)]
        -- Edge survival in `Y`.
        have hEdgeY : isAncestor Y.raw r b P.length = true := by
          rw [hYRaw]
          rcases Nat.lt_or_eq_of_le hRleH with hRltH | hReqH
          · have hAncEq : isAncestor (P ++ [y]) r b P.length =
                isAncestor (P ++ [x]) r b P.length := by
              apply isAncestor_eq_of_entry?_eq_below_rows (by simp) (by simp)
              intro col hcol j hj
              rcases Nat.eq_or_lt_of_le hcol with rfl | hcolLt
              · rw [entry?_append_singleton_eq, entry?_append_singleton_eq]
                exact hyBelow j (Nat.lt_of_le_of_lt hj hRltH)
              · rw [entry?_append_singleton_lt hcolLt, entry?_append_singleton_lt hcolLt]
            rw [hAncEq, ← raw]
            exact edge
          · have hne : b ≠ u := fun heq => hDone ⟨hReqH.symm, heq.symm⟩
            have edgeRaw : isAncestor (P ++ [x]) r b P.length = true := by rwa [← raw]
            have hParRaw : parent r (P ++ [x]) P.length = some u := by
              rw [hReqH, ← raw]
              exact hPar
            have hBU : isAncestor (P ++ [x]) r b u = true := by
              rcases (isAncestor_iff_of_parent_some hParRaw).mp edgeRaw with heq | hanc
              · exact absurd heq hne
              · exact hanc
            have hParY : parent r (P ++ [y]) P.length = parent r (P ++ [x]) u := by
              apply parent_eq_parent_of_maxRow hParRaw
              · rw [entry?_append_singleton_eq, hReqH,
                  hyAtOrAbove H (Nat.le_refl H) hHlt, raw]
              · intro j hj
                exact hyBelow j (by omega)
            cases hpu : parent r (P ++ [x]) u with
            | none =>
                have hF := isAncestor_eq_false_of_parent_none (ancestor := b) hpu
                simp [hF] at hBU
            | some w =>
                have hParYW : parent r (P ++ [y]) P.length = some w := by
                  rw [hParY, hpu]
                have hwLt : w < P.length := parent_some_lt hParYW
                rcases (isAncestor_iff_of_parent_some hpu).mp hBU with rfl | hBW
                · exact direct_parent_isAncestor hParYW
                · have hBWY : isAncestor (P ++ [y]) r b w = true := by
                    have hEq : isAncestor (P ++ [y]) r b w = isAncestor (P ++ [x]) r b w := by
                      apply isAncestor_eq_of_entry?_eq_below_rows (by simp; omega) (by simp; omega)
                      intro col hcol j _
                      have hcolLt : col < P.length := Nat.lt_of_le_of_lt hcol hwLt
                      rw [entry?_append_singleton_lt hcolLt, entry?_append_singleton_lt hcolLt]
                    rwa [hEq]
                  exact isAncestor_trans hBWY (direct_parent_isAncestor hParYW)
        have unY : UniformHeight h Y.raw := by rwa [hYRaw]
        rcases ih y hLex Y hYRaw unY hEdgeY with
          ⟨Z, hPathYZ, z, hZRaw, hzLen, hzTake, hZMax, hZPar⟩
        exact ⟨Z, ExpansionPath.trans hPath hPathYZ, z, hZRaw, hzLen,
          hzTake.trans hTakeR, hZMax, hZPar⟩

theorem expose {A : ValidArray} {P : BMSArray} {x : List Nat} {h r b : Nat}
    (raw : A.raw = P ++ [x]) (un : UniformHeight h A.raw)
    (anchor : List.replicate h 1 ∈ P)
    (edge : isAncestor A.raw r b P.length = true) :
    ∃ Y : ValidArray, ExpansionPath A Y ∧ ∃ y : List Nat,
      Y.raw = P ++ [y] ∧ y.length = h ∧ y.take r = x.take r ∧
      maximalParentRow Y.raw = some r ∧ parent r Y.raw P.length = some b :=
  expose_aux h r b P anchor x (acc_fixedLex h x (un x (by simp [raw]))) A raw un edge

end Z2BMS.Matrix
