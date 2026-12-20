import TR0.Upper.Frame

/-!
# Sealed keys and frame settling for TR₀ upper bounds

- `Test`: a site-and-transport predicate `Site → (Nat → Nat) → Prop`.
- `Seal`: a key `q` at row `r` is sealed at site `s` against `bad` if there is a
  stopping point `d < s.a` above `q` at row `r` such that no `Visit` to `d`
  satisfies `bad`.
- `Seal.carry`: transports a `Seal` along any full `Carry`.
- `Seal.excludes`: a live key `s.e r q s.a` with `Seal s r q bad` contradicts any
  property guaranteed across every `Jump` at `(r, q, d)`.
- `Seal.excludes_keys`: specialization of `Seal.excludes` to the persistence of a
  key list `ks` whose entries satisfy `s.e j k s.a` (with `r = j + 1`).
- `settle`: drops one block from a nonempty `Frame n` while strictly decreasing
  rank, either sealing a live key `q` (at row `r ≤ n`) against `bad` or producing
  a `bad` witness.
-/

set_option autoImplicit false

open Z2BMS.Matrix

namespace TR0.Upper

/-- A site-and-transport predicate, with `f : Nat → Nat` acting on supported parameters. -/
abbrev Test := Site → (Nat → Nat) → Prop

/-- A key `q` at row `r` is sealed at site `s` against `bad` via a stopping point
`d < s.a` that admits no `bad` visit. -/
def Seal (s : Site) (r q : Nat) (bad : Test) : Prop :=
  ∃ d, s.e r q d ∧ d < s.a ∧ ∀ t f, Visit s t d f → ¬ bad t f

/-- Transport a `Seal` along a full prefix `Carry`. -/
theorem Seal.carry {s t : Site} {r q : Nat} {bad : Test} {f : Nat → Nat}
    (h : Seal s r q bad) (hc : Carry s t s.a f) :
    Seal t r (f q) (fun u g => bad u (g ∘ f)) := by
  obtain ⟨d, hqd, hd, hno⟩ := h
  exact ⟨f d, hc.edge hd hqd, hc.room d hd, fun u g hvis =>
    hno u (g ∘ f) (hc.compVisit hvis hd)⟩

/-- A live key `s.e r q s.a` together with `Seal s r q bad` excludes any `bad`
outcome guaranteed across every `Jump s t r q d f` with `s.e r q d` and `d < s.a`. -/
theorem Seal.excludes {s : Site} {r q : Nat} {bad : Test}
    (hlive : s.e r q s.a)
    (hseal : Seal s r q bad)
    (hbad : ∀ {d t f}, s.e r q d → d < s.a → Jump s t r q d f → bad t f) :
    False := by
  obtain ⟨d, hqd, hd, hno⟩ := hseal
  obtain ⟨t, f, hj⟩ := jump hlive (le_of_lt hqd.lt) hd
  exact hno t f hj.toVisit (hbad hqd hd hj)

/-- Specialization of `Seal.excludes` to `bad t f := ∃ ks, B t f ks ∧ ∀ k ∈ ks, t.e j k (f q)`
at row `r = j + 1`. If `B s id ks` holds, every `k ∈ ks` has `s.e j k s.a`, and `B t f ks`
persists under `Carry s t s.a id` whenever `f` fixes all `x < q`, then `Seal` yields `False`. -/
theorem Seal.excludes_keys {s : Site} {j q : Nat} {ks : List Nat}
    {B : Site → (Nat → Nat) → List Nat → Prop}
    (hlive : s.e (j + 1) q s.a)
    (hseal : Seal s (j + 1) q
      (fun t f => ∃ ks' : List Nat, B t f ks' ∧ ∀ k ∈ ks', t.e j k (f q)))
    (hB : B s id ks)
    (hkeys : ∀ k ∈ ks, s.e j k s.a)
    (hkeep : ∀ {t f}, B s id ks → Carry s t s.a id → (∀ x < q, f x = x) → B t f ks) :
    False :=
  hseal.excludes hlive fun _ _ hj =>
    ⟨ks, hkeep hB hj.keep hj.fix, fun k hk => hj.feed (Nat.lt_succ_self j) (hkeys k hk)⟩

/-- From a nonempty `Frame n` and a live key `q` at row `r ≤ n`, move to a strictly
smaller frame with one fewer block that either seals `f q` against `bad` or realizes
`bad G.s f`. -/
theorem settle {n : Nat} (F : Frame n) (hpos : 0 < F.size)
    (r q : Nat) (hr : r ≤ n) (hq : F.live r q) (bad : Test) :
    ∃ (G : Frame n) (f : Nat → Nat),
      Move F G f ∧
      G.size = F.size - 1 ∧
      rank G.s.A < rank F.s.A ∧
      (Seal G.s r (f q) (fun t g => bad t (g ∘ f)) ∨ bad G.s f) := by
  obtain ⟨E, _, d, hFE, hEsize, hErank, hold_lt, _, _, _, hd_edge, hd_lt, hv_lt⟩ :=
    high_refresh F hpos 0
  have hqd : E.s.e r q d :=
    (hFE.live hr hq).trans (hd_edge.lower (Nat.lt_succ_of_le hr))
  by_cases hbad : ∃ t f, Visit E.s t d f ∧ bad t f
  · obtain ⟨t, f, hvis, hbt⟩ := hbad
    let G : Frame n :=
      E.rebase (m := E.size) (d := d) (le_refl E.size) hd_edge
        (fun hi => hv_lt _ hi) hd_lt hvis
    have hrank : rank G.s.A < rank F.s.A := lt_trans hvis.down hErank
    have hmove : Move F G f :=
      { file :=
          { mono := hvis.mono
            room := fun x hx => hvis.room x (lt_trans (hold_lt x hx) hd_edge.lt)
            edge := fun hy e =>
              hvis.edge (lt_trans (hold_lt _ hy) hd_edge.lt) (hFE.file.edge hy e)
            le := le_of_lt hrank }
        live := fun hj hx => hvis.edge hd_edge.lt (hFE.live hj hx) }
    exact ⟨G, f, hmove, hEsize, hrank, Or.inr hbt⟩
  · refine ⟨E, id, hFE, hEsize, hErank, Or.inl ?_⟩
    exact ⟨d, hqd, hd_lt, fun t g hvis hbt => hbad ⟨t, g, hvis, hbt⟩⟩

end TR0.Upper
