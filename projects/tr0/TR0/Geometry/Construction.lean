import Z2BM4.Source.Foundation.BMS.SeedExpansion
import Z2BMS.Matrix.Expose
import TR0.Geometry.Shape

/-!
# Construction of the five-column target array from a taller seed

Using `Z2BMS.Matrix.expose` to realize any ancestor `(r, b)` of the last
column as its maximal parent row and parent column (preserving the column height
and the top `r` entries), we construct a finite `ExpansionPath` from
`validSeed (k + 4)` to a `ValidArray` with raw matrix `target k`, and deduce
`Generated` via `generated_of_path`. This module imports no ordinal-rank or
global well-foundedness machinery.

Let `h = k + 3`. Starting from `D = (validSeed (h + 1)).expand 2 = [0^h, 1^h, 2^h]`,
the four stages are:
1. Expose `(r = 1, b = 1)` in `D`, expand at `2` to get `[0^h, 1^h, Z, V]`.
2. Expose `(r = 2, b = 0)` in `F`, expand at `1` then `0` to get `[0^h, 1^h, Z, t, W]`.
3. Expose `(r = 0, b = 2)` in `G`, expand at `1` then `0` to get `[0^h, 1^h, Z, t, Z]`.
4. Expose `(r = 1, b = 0)` in `H`, expand at `1` then apply `zeroIterate 3`
   to drop the last three columns of the copied block and obtain
   `[0^h, 1^h, Z, t, e] = target k`.
-/

open YesMetaZFC.BMS

namespace TR0.Five

section Helpers

private theorem trimZeroRows_eq_self_of_uniform_of_mem_ones
    {h : Nat} {A : BMSArray}
    (hUnif : UniformHeight h A)
    (hOnes : List.replicate h 1 ∈ A) :
    trimZeroRows A = A := by
  have hLe : trimHeight A ≤ h := trimHeight_le_of_uniform hUnif
  have hGe : h ≤ trimHeight A := by
    simpa [supportHeight_replicate_one] using supportHeight_le_trimHeight_of_mem hOnes
  have hTrim : trimHeight A = h := Nat.le_antisymm hLe hGe
  unfold trimZeroRows
  rw [hTrim]
  have hMap : A.map (fun col => col.take h) = A.map id := by
    apply List.map_congr_left
    intro col hMem
    exact List.take_of_length_le (Nat.le_of_eq (hUnif col hMem))
  simpa using hMap

private theorem expansionPath_zeroIterate (n : Nat) (A : ValidArray) :
    ExpansionPath A (zeroIterate n A) := by
  induction n generalizing A with
  | zero => exact .refl A
  | succ n ih =>
      rw [zeroIterate_succ]
      exact ExpansionPath.trans (.single ⟨0, rfl⟩) (ih (A.expand 0))

private theorem raw_zeroIterate_of_uniform_of_mem_ones
    {h n : Nat} {A : ValidArray}
    (hUnif : UniformHeight h A.raw)
    (hOnes : List.replicate h 1 ∈ A.raw.take (A.raw.length - n)) :
    (zeroIterate n A).raw = A.raw.take (A.raw.length - n) := by
  rw [raw_zeroIterate]
  exact trimZeroRows_eq_self_of_uniform_of_mem_ones
    (fun col hMem => hUnif col (List.mem_of_mem_take hMem))
    hOnes

private theorem copyBlock_zero (array block : BMSArray) (m b : Nat) (lastCol : List Nat) :
    copyBlock array block m b 0 lastCol = block := by
  unfold copyBlock
  dsimp only
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_mapIdx]
    apply List.ext_getElem
    · simp
    · intro r hr₁ hr₂
      simp only [List.getElem_mapIdx]
      split
      · cases (block.head?.getD [])[r]? <;> cases lastCol[r]? <;> simp
      · rfl

private theorem copyBlock_m0 (array block : BMSArray) (b j : Nat) (lastCol : List Nat) :
    copyBlock array block 0 b j lastCol = block := by
  unfold copyBlock
  dsimp only
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_mapIdx]
    apply List.ext_getElem
    · simp
    · intro r hr₁ hr₂
      simp [ascending]

private theorem mapIdx_copyCol_m1 (array : BMSArray) (b j localCol : Nat)
    (firstCol lastCol : List Nat) (a0 f0 l0 : Nat) (rest : List Nat)
    (hF0 : firstCol[0]? = some f0) (hL0 : lastCol[0]? = some l0)
    (hAsc0 : (localCol == 0 || isAncestor array 0 b (b + localCol)) = true) :
    (a0 :: rest).mapIdx (fun row value =>
      if ascending array 1 b localCol row then
        match firstCol[row]?, lastCol[row]? with
        | some firstValue, some lastValue => value + j * (lastValue - firstValue)
        | _, _ => value
      else
        value) =
    (a0 + j * (l0 - f0)) :: rest := by
  rw [List.mapIdx_cons]
  have hHead : ascending array 1 b localCol 0 = true := by
    simp [ascending, hAsc0]
  simp only [hHead, ite_true, hF0, hL0]
  congr 1
  apply List.ext_getElem
  · simp
  · intro r hr₁ hr₂
    simp [ascending]

private theorem mapIdx_copyCol_m2 (array : BMSArray) (b j localCol : Nat)
    (firstCol lastCol : List Nat) (a0 a1 f0 f1 l0 l1 : Nat) (rest : List Nat)
    (hF0 : firstCol[0]? = some f0) (hF1 : firstCol[1]? = some f1)
    (hL0 : lastCol[0]? = some l0) (hL1 : lastCol[1]? = some l1)
    (hAsc0 : (localCol == 0 || isAncestor array 0 b (b + localCol)) = true)
    (hAsc1 : (localCol == 0 || isAncestor array 1 b (b + localCol)) = true) :
    (a0 :: a1 :: rest).mapIdx (fun row value =>
      if ascending array 2 b localCol row then
        match firstCol[row]?, lastCol[row]? with
        | some firstValue, some lastValue => value + j * (lastValue - firstValue)
        | _, _ => value
      else
        value) =
    (a0 + j * (l0 - f0)) :: (a1 + j * (l1 - f1)) :: rest := by
  rw [List.mapIdx_cons, List.mapIdx_cons]
  have hHead0 : ascending array 2 b localCol 0 = true := by
    simp [ascending, hAsc0]
  have hHead1 : ascending array 2 b localCol 1 = true := by
    simp [ascending, hAsc1]
  simp only [Nat.zero_add, hHead0, hHead1, ite_true, hF0, hF1, hL0, hL1]
  congr 2
  apply List.ext_getElem
  · simp
  · intro r hr₁ hr₂
    simp only [List.getElem_mapIdx]
    have hFalse : ascending array 2 b localCol (r + 1 + 1) = false := by
      unfold ascending
      have hNotLt : ¬ (r + 1 + 1 < 2) := by omega
      simp [hNotLt]
    simp [hFalse]

private theorem raw_expand_of_prefix
    {A : ValidArray} {P : BMSArray} {x : List Nat} {h m b n : Nat}
    (hRaw : A.raw = P ++ [x])
    (hUnif : UniformHeight h A.raw)
    (hOnes : List.replicate h 1 ∈ P)
    (hMax : maximalParentRow A.raw = some m)
    (hPar : parent m A.raw P.length = some b) :
    b < P.length ∧
    (A.expand n).raw =
      P.take b ++ (List.range (n + 1)).flatMap (fun j =>
        copyBlock A.raw (P.drop b) m b j x) ∧
    UniformHeight h (A.expand n).raw := by
  have hBLt : b < P.length := parent_some_lt hPar
  have hLen : A.raw.length = P.length + 1 := by simp [hRaw]
  have hLast : A.raw[P.length]?.getD [] = x := by
    rw [hRaw]
    simp
  have hTakeB : A.raw.take b = P.take b := by
    rw [hRaw, List.take_append_of_le_length (Nat.le_of_lt hBLt)]
  have hSlice : slice A.raw b (P.length - b) = P.drop b := by
    unfold slice
    rw [hRaw, List.drop_append_of_le_length (Nat.le_of_lt hBLt)]
    rw [List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  have hExpRaw : expandRaw A.raw n =
      P.take b ++ (List.range (n + 1)).flatMap (fun j =>
        copyBlock A.raw (P.drop b) m b j x) := by
    unfold expandRaw
    rw [hLen]
    simp only [hLast, hMax, hPar, hTakeB, hSlice]
  have hUnifExp : UniformHeight h (expandRaw A.raw n) :=
    uniformHeight_expandRaw hUnif
  have hOnesExp : List.replicate h 1 ∈ expandRaw A.raw n := by
    rw [hExpRaw]
    rw [← List.take_append_drop b P] at hOnes
    rcases List.mem_append.mp hOnes with hMem | hMem
    · exact List.mem_append_left _ hMem
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨0, by simp, ?_⟩
      simpa [copyBlock_zero] using hMem
  have hTrim : trimZeroRows (expandRaw A.raw n) = expandRaw A.raw n :=
    trimZeroRows_eq_self_of_uniform_of_mem_ones hUnifExp hOnesExp
  refine ⟨hBLt, ?_, ?_⟩
  · rw [ValidArray.raw_expand, YesMetaZFC.BMS.expand, hTrim, hExpRaw]
  · rw [ValidArray.raw_expand, YesMetaZFC.BMS.expand, hTrim]
    exact hUnifExp

end Helpers

theorem path (k : Nat) :
    ∃ A : ValidArray, ExpansionPath (validSeed (k + 4)) A ∧ A.raw = target k := by
  let h : Nat := k + 3
  let c0 : List Nat := List.replicate h 0
  let c1 : List Nat := List.replicate h 1
  let c2 : List Nat := List.replicate h 2
  let Z : List Nat := 2 :: List.replicate (k + 2) 1
  let V : List Nat := 3 :: List.replicate (k + 2) 1
  let t : List Nat := 3 :: 1 :: List.replicate (k + 1) 0
  let W : List Nat := 4 :: 2 :: List.replicate (k + 1) 1
  let e : List Nat := 2 :: List.replicate (k + 2) 0
  -- Step 0: D = (validSeed (k + 4)).expand 2 = [c0, c1, c2]
  let D : ValidArray := (validSeed (k + 4)).expand 2
  have hPathD : ExpansionPath (validSeed (k + 4)) D :=
    .single ⟨2, rfl⟩
  have hDRaw : D.raw = [c0, c1, c2] := by
    have hExp : D = SeedExpansion.diagonal_l h 2 := by
      simpa [D, h, Nat.add_assoc] using SeedExpansion.expand_l h 2
    rw [hExp, SeedExpansion.raw_l]
    have hCols :
        (List.range 3).map (fun i => List.replicate h i ++ [0]) =
          [c0 ++ [0], c1 ++ [0], c2 ++ [0]] := by
      simp [List.range_succ, c0, c1, c2]
    rw [hCols]
    have hTrim :
        trimHeight [c0 ++ [0], c1 ++ [0], c2 ++ [0]] = h := by
      unfold trimHeight
      simp only [List.foldl_cons, List.foldl_nil, supportHeight_append_zero]
      have h0 : supportHeight c0 = 0 := supportHeight_replicate_zero h
      have h1 : supportHeight c1 = h := supportHeight_replicate_one h
      have h2 : supportHeight c2 ≤ h := by
        simpa [c2] using supportHeight_le_length c2
      rw [h0, h1]
      omega
    unfold trimZeroRows
    rw [hTrim]
    simp [c0, c1, c2]
  have hDUnif : UniformHeight h D.raw := by
    intro col hMem
    rw [hDRaw] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl <;> simp [c0, c1, c2]
  -- Step I: expose r = 1, b = 1 from D = [c0, c1] ++ [c2], then expand 2 -> F = [c0, c1, Z, V]
  have hDAnc : isAncestor D.raw 1 1 ([c0, c1].length) = true := by
    rw [hDRaw]
    simp only [c0, c1, c2, h, show k + 2 = (k + 1) + 1 by omega, List.replicate_succ]
    rfl
  obtain ⟨Y1, hPathY1, y1, hY1Raw, hY1Len, hY1Take, hY1Max, hY1Par⟩ :=
    Z2BMS.Matrix.expose (A := D) (P := [c0, c1]) (x := c2) (h := h) (r := 1) (b := 1)
      (by simpa using hDRaw) hDUnif (by simp [c1]) hDAnc
  have hY1Unif : UniformHeight h Y1.raw := by
    intro col hMem
    rw [hY1Raw] at hMem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with (rfl | rfl) | rfl <;> simp [c0, c1, hY1Len]
  have hY1_0 : y1[0]? = some 2 := by
    have h0 := congrArg (fun l => l[0]?) hY1Take
    simpa [c2, h, show k + 3 = (k + 2) + 1 by omega, List.replicate_succ] using h0
  let F : ValidArray := Y1.expand 2
  have hPathF : ExpansionPath (validSeed (k + 4)) F :=
    (hPathD.trans hPathY1).trans (.single ⟨2, rfl⟩)
  have hFRaw_and_Unif : F.raw = [c0, c1, Z, V] ∧ UniformHeight h F.raw := by
    obtain ⟨_, hFEq, hFUnif⟩ := raw_expand_of_prefix
      (A := Y1) (P := [c0, c1]) (x := y1) (h := h) (m := 1) (b := 1) (n := 2)
      hY1Raw hY1Unif (by simp [c1]) hY1Max hY1Par
    have hc1 : c1 = 1 :: List.replicate (k + 2) 1 := by
      simp [c1, h, List.replicate_succ]
    have hCopy (j : Nat) :
        copyBlock Y1.raw [c1] 1 1 j y1 = [(1 + j) :: List.replicate (k + 2) 1] := by
      unfold copyBlock
      dsimp only
      simp only [List.head?_cons, Option.getD_some, List.mapIdx_singleton]
      apply congrArg (fun col => [col])
      rw [hc1]
      have h1 := mapIdx_copyCol_m1 Y1.raw 1 j 0 (1 :: List.replicate (k + 2) 1) y1
        1 1 2 (List.replicate (k + 2) 1) rfl hY1_0 (by simp)
      refine Eq.trans ?_
        (show (1 + j * (2 - 1)) :: List.replicate (k + 2) 1 =
            (1 + j) :: List.replicate (k + 2) 1 by simp)
      exact h1
    refine ⟨?_, hFUnif⟩
    rw [show F = Y1.expand 2 from rfl, hFEq]
    simp [List.range_succ, hCopy, Z, V, hc1.symm]
  rcases hFRaw_and_Unif with ⟨hFRaw, hFUnif⟩
  -- Step II: expose r = 2, b = 0 from F = [c0, c1, Z] ++ [V], expand 1, expand 0 -> G = [c0, c1, Z, t, W]
  have hFAnc : isAncestor F.raw 2 0 ([c0, c1, Z].length) = true := by
    rw [hFRaw]
    simp only [c0, c1, Z, V, h, show k + 2 = (k + 1) + 1 by omega, List.replicate_succ]
    rfl
  obtain ⟨Y2, hPathY2, y2, hY2Raw, hY2Len, hY2Take, hY2Max, hY2Par⟩ :=
    Z2BMS.Matrix.expose (A := F) (P := [c0, c1, Z]) (x := V) (h := h) (r := 2) (b := 0)
      (by simpa using hFRaw) hFUnif (by simp [c1]) hFAnc
  have hY2Unif : UniformHeight h Y2.raw := by
    intro col hMem
    rw [hY2Raw] at hMem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with (rfl | rfl | rfl) | rfl <;> simp [c0, c1, Z, h, hY2Len]
  have hY2_0 : y2[0]? = some 3 := by
    have h0 := congrArg (fun l => l[0]?) hY2Take
    simpa [V] using h0
  have hY2_1 : y2[1]? = some 1 := by
    have h1 := congrArg (fun l => l[1]?) hY2Take
    simpa [V, show k + 2 = (k + 1) + 1 by omega, List.replicate_succ] using h1
  let G1 : ValidArray := Y2.expand 1
  let G : ValidArray := G1.expand 0
  have hPathG : ExpansionPath (validSeed (k + 4)) G :=
    ((hPathF.trans hPathY2).trans (.single ⟨1, rfl⟩)).trans (.single ⟨0, rfl⟩)
  have hGRaw_and_Unif : G.raw = [c0, c1, Z, t, W] ∧ UniformHeight h G.raw := by
    obtain ⟨_, hG1Eq, hG1Unif⟩ := raw_expand_of_prefix
      (A := Y2) (P := [c0, c1, Z]) (x := y2) (h := h) (m := 2) (b := 0) (n := 1)
      hY2Raw hY2Unif (by simp [c1]) hY2Max hY2Par
    have hG1Raw : ∃ U : List Nat, G1.raw = [c0, c1, Z, t, W, U] := by
      have hCopy1 : ∃ U : List Nat,
          copyBlock Y2.raw [c0, c1, Z] 2 0 1 y2 = [t, W, U] := by
        unfold copyBlock
        dsimp only
        simp only [List.head?_cons, Option.getD_some, List.mapIdx_cons, List.mapIdx_nil]
        have hc0 : c0 = 0 :: 0 :: List.replicate (k + 1) 0 := by
          simp [c0, h, List.replicate_succ]
        have hc1 : c1 = 1 :: 1 :: List.replicate (k + 1) 1 := by
          simp [c1, h, List.replicate_succ]
        have hF0 : c0[0]? = some 0 := by rw [hc0]; rfl
        have hF1 : c0[1]? = some 0 := by rw [hc0]; rfl
        have hAnc0_1 : isAncestor Y2.raw 0 0 1 = true := by
          rw [hY2Raw]
          simp only [c0, c1, Z, h, show k + 2 = (k + 1) + 1 by omega, List.replicate_succ]
          rfl
        have hAnc1_1 : isAncestor Y2.raw 1 0 1 = true := by
          rw [hY2Raw]
          simp only [c0, c1, Z, h, show k + 2 = (k + 1) + 1 by omega, List.replicate_succ]
          rfl
        have h0eq :
            c0.mapIdx (fun row value =>
              if ascending Y2.raw 2 0 0 row then
                match c0[row]?, y2[row]? with
                | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
                | _, _ => value
              else value) = t := by
          calc
            c0.mapIdx (fun row value =>
              if ascending Y2.raw 2 0 0 row then
                match c0[row]?, y2[row]? with
                | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
                | _, _ => value
              else value)
              = (0 :: 0 :: List.replicate (k + 1) 0).mapIdx (fun row value =>
                  if ascending Y2.raw 2 0 0 row then
                    match c0[row]?, y2[row]? with
                    | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
                    | _, _ => value
                  else value) := by rw [hc0]
            _ = t := by
              simpa [t] using mapIdx_copyCol_m2 Y2.raw 0 1 0 c0 y2
                0 0 0 0 3 1 (List.replicate (k + 1) 0) hF0 hF1 hY2_0 hY2_1 (by simp) (by simp)
        have h1eq :
            c1.mapIdx (fun row value =>
              if ascending Y2.raw 2 0 1 row then
                match c0[row]?, y2[row]? with
                | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
                | _, _ => value
              else value) = W := by
          calc
            c1.mapIdx (fun row value =>
              if ascending Y2.raw 2 0 1 row then
                match c0[row]?, y2[row]? with
                | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
                | _, _ => value
              else value)
              = (1 :: 1 :: List.replicate (k + 1) 1).mapIdx (fun row value =>
                  if ascending Y2.raw 2 0 1 row then
                    match c0[row]?, y2[row]? with
                    | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
                    | _, _ => value
                  else value) := by rw [hc1]
            _ = W := by
              simpa [W] using mapIdx_copyCol_m2 Y2.raw 0 1 1 c0 y2
                1 1 0 0 3 1 (List.replicate (k + 1) 1) hF0 hF1 hY2_0 hY2_1
                (by simp [hAnc0_1]) (by simp [hAnc1_1])
        simp only [Nat.zero_add]
        exact ⟨_, congrArg (fun a => a :: _) h0eq |>.trans (congrArg (fun b => t :: b :: _) h1eq)⟩
      rcases hCopy1 with ⟨U, hU⟩
      refine ⟨U, ?_⟩
      rw [show G1 = Y2.expand 1 from rfl, hG1Eq]
      simp [List.range_succ, hU]
    rcases hG1Raw with ⟨U, hG1Eq'⟩
    have hGEq : G.raw = [c0, c1, Z, t, W] := by
      have hZ := raw_zeroIterate_of_uniform_of_mem_ones (A := G1) (n := 1) hG1Unif
        (by simp [hG1Eq', c1])
      simpa [G, zeroIterate, hG1Eq'] using hZ
    refine ⟨hGEq, ?_⟩
    intro col hMem
    rw [hGEq] at hMem
    have hSub : col ∈ G1.raw := by
      rw [hG1Eq']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
      rcases hMem with rfl | rfl | rfl | rfl | rfl <;> simp
    exact hG1Unif col hSub
  rcases hGRaw_and_Unif with ⟨hGRaw, hGUnif⟩
  -- Step III: expose r = 0, b = 2 from G = [c0, c1, Z, t] ++ [W], expand 1, expand 0 -> H = [c0, c1, Z, t, Z]
  let C : BMSArray := [c0, c1, Z, t]
  have hGAnc : isAncestor G.raw 0 2 C.length = true := by
    rw [hGRaw]
    simp only [C, c0, c1, Z, t, W, h, show k + 2 = (k + 1) + 1 by omega, List.replicate_succ]
    rfl
  obtain ⟨Y3, hPathY3, y3, hY3Raw, hY3Len, _, hY3Max, hY3Par⟩ :=
    Z2BMS.Matrix.expose (A := G) (P := C) (x := W) (h := h) (r := 0) (b := 2)
      (by simpa [C] using hGRaw) hGUnif (by simp [C, c1]) hGAnc
  have hY3Unif : UniformHeight h Y3.raw := by
    intro col hMem
    rw [hY3Raw] at hMem
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with (rfl | rfl | rfl | rfl) | rfl <;> simp [c0, c1, Z, t, h, hY3Len]
  let H1 : ValidArray := Y3.expand 1
  let H : ValidArray := H1.expand 0
  have hPathH : ExpansionPath (validSeed (k + 4)) H :=
    ((hPathG.trans hPathY3).trans (.single ⟨1, rfl⟩)).trans (.single ⟨0, rfl⟩)
  have hHRaw_and_Unif : H.raw = [c0, c1, Z, t, Z] ∧ UniformHeight h H.raw := by
    obtain ⟨_, hH1Eq, hH1Unif⟩ := raw_expand_of_prefix
      (A := Y3) (P := C) (x := y3) (h := h) (m := 0) (b := 2) (n := 1)
      hY3Raw hY3Unif (by simp [C, c1]) hY3Max hY3Par
    have hH1Raw : H1.raw = [c0, c1, Z, t, Z, t] := by
      rw [show H1 = Y3.expand 1 from rfl, hH1Eq]
      simp [C, List.range_succ, copyBlock_m0]
    have hHEq : H.raw = [c0, c1, Z, t, Z] := by
      have hZ := raw_zeroIterate_of_uniform_of_mem_ones (A := H1) (n := 1) hH1Unif
        (by simp [hH1Raw, c1])
      simpa [H, zeroIterate, hH1Raw] using hZ
    refine ⟨hHEq, ?_⟩
    intro col hMem
    rw [hHEq] at hMem
    have hSub : col ∈ H1.raw := by
      rw [hH1Raw]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
      rcases hMem with rfl | rfl | rfl | rfl | rfl <;> simp
    exact hH1Unif col hSub
  rcases hHRaw_and_Unif with ⟨hHRaw, hHUnif⟩
  -- Step IV: expose r = 1, b = 0 from H = C ++ [Z], expand 1, zeroIterate 3 -> target k
  have hHAnc : isAncestor H.raw 1 0 C.length = true := by
    rw [hHRaw]
    simp only [C, c0, c1, Z, t, h, show k + 2 = (k + 1) + 1 by omega, List.replicate_succ]
    rfl
  obtain ⟨Y4, hPathY4, y4, hY4Raw, hY4Len, hY4Take, hY4Max, hY4Par⟩ :=
    Z2BMS.Matrix.expose (A := H) (P := C) (x := Z) (h := h) (r := 1) (b := 0)
      (by simpa [C] using hHRaw) hHUnif (by simp [C, c1]) hHAnc
  have hY4Unif : UniformHeight h Y4.raw := by
    intro col hMem
    rw [hY4Raw] at hMem
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with (rfl | rfl | rfl | rfl) | rfl <;> simp [c0, c1, Z, t, h, hY4Len]
  have hY4_0 : y4[0]? = some 2 := by
    have h0 := congrArg (fun l => l[0]?) hY4Take
    simpa [Z] using h0
  let K1 : ValidArray := Y4.expand 1
  let K : ValidArray := zeroIterate 3 K1
  refine ⟨K, ((hPathH.trans hPathY4).trans (.single ⟨1, rfl⟩)).trans (expansionPath_zeroIterate 3 K1), ?_⟩
  obtain ⟨_, hK1Eq, hK1Unif⟩ := raw_expand_of_prefix
    (A := Y4) (P := C) (x := y4) (h := h) (m := 1) (b := 0) (n := 1)
    hY4Raw hY4Unif (by simp [C, c1]) hY4Max hY4Par
  have hK1Raw : ∃ u1 u2 u3 : List Nat, K1.raw = [c0, c1, Z, t, e, u1, u2, u3] := by
    have hCopy1 : ∃ u1 u2 u3 : List Nat,
        copyBlock Y4.raw C 1 0 1 y4 = [e, u1, u2, u3] := by
      unfold copyBlock
      dsimp only
      simp only [C, List.head?_cons, Option.getD_some, List.mapIdx_cons, List.mapIdx_nil]
      have hc0 : c0 = 0 :: List.replicate (k + 2) 0 := by
        simp [c0, h, List.replicate_succ]
      have hF0 : c0[0]? = some 0 := by rw [hc0]; rfl
      have h0eq :
          c0.mapIdx (fun row value =>
            if ascending Y4.raw 1 0 0 row then
              match c0[row]?, y4[row]? with
              | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
              | _, _ => value
            else value) = e := by
        calc
          c0.mapIdx (fun row value =>
            if ascending Y4.raw 1 0 0 row then
              match c0[row]?, y4[row]? with
              | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
              | _, _ => value
            else value)
            = (0 :: List.replicate (k + 2) 0).mapIdx (fun row value =>
                if ascending Y4.raw 1 0 0 row then
                  match c0[row]?, y4[row]? with
                  | some firstValue, some lastValue => value + 1 * (lastValue - firstValue)
                  | _, _ => value
                else value) := by rw [hc0]
          _ = e := by
            simpa [e] using mapIdx_copyCol_m1 Y4.raw 0 1 0 c0 y4
              0 0 2 (List.replicate (k + 2) 0) hF0 hY4_0 (by simp)
      exact ⟨_, _, _, congrArg (fun a => a :: _) h0eq⟩
    rcases hCopy1 with ⟨u1, u2, u3, hU⟩
    refine ⟨u1, u2, u3, ?_⟩
    rw [show K1 = Y4.expand 1 from rfl, hK1Eq]
    simp [C, List.range_succ, hU]
  rcases hK1Raw with ⟨u1, u2, u3, hK1Eq'⟩
  have hKEq : K.raw = [c0, c1, Z, t, e] := by
    have hZ := raw_zeroIterate_of_uniform_of_mem_ones (A := K1) (n := 3) hK1Unif
      (by simp [hK1Eq', c1])
    simpa [K, hK1Eq'] using hZ
  rw [hKEq]
  simp [target, group, c0, c1, Z, t, e, h]

theorem generated (k : Nat) : ∃ A : ValidArray, Generated A ∧ A.raw = target k := by
  obtain ⟨A, hPath, hRaw⟩ := path k
  exact ⟨A, generated_of_path (.seed (k + 4)) hPath, hRaw⟩

end TR0.Five
