module

public import B0188.ProP.CongruenceMinor
public import B0183.ProP.NoetherianApproximation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Filter Topology IsLocalRing

universe u v w

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ} (s : R) (hs : ∀ a ∈ maximalIdeal R, s ∣ a)
  (hm : s ∈ maximalIdeal R) (hn : s ≠ 0)
  (hr : HasIntegralApproximation G (ResidueField R))
  (A : Mat (completedGroupAlgebra G R) a c)

include hs hm hn hr in
theorem exists_stable_congruenceLimit [IsNoetherianRing R] (m : ℕ)
    (hl : RankLimit (A.map (toLocalization G R)) m)
    (hu : QuotientRankBound (A.map (toLocalization G R)) m) :
    ∃ d : ℕ → ℕ, Monotone d ∧ (∀ᶠ h in atTop, d h = m) ∧
      ∀ h, CongruenceLimit s A h (d h) := by
  by_cases hc : Nonempty (SeparatingChain G)
  · obtain ⟨ch⟩ := hc
    choose d hd ht using fun h => exists_congruenceLimit s hs hm hn hr A ch h m hu
    have hmono : Monotone d := by
      intro i j hij
      have hi := le_of_tendsto_of_tendsto (ht i ch) (ht j ch)
        (Eventually.of_forall fun n => normalizedCongruenceRank_mono s A (ch.subgroup n) hij)
      exact_mod_cast hi
    refine ⟨d, hmono, ?_, ht⟩
    by_cases hz : m = 0
    · exact Eventually.of_forall fun h => le_antisymm (hd h) (hz ▸ Nat.zero_le _)
    have hlt : ((m - 1 : ℕ) : ℝ) < m := Nat.cast_lt.mpr (Nat.sub_one_lt hz)
    obtain ⟨n, hn'⟩ := ((tendsto_order.mp (hl ch)).1 _ hlt).exists
    obtain ⟨l, b, _, hb, hlim⟩ :=
      exists_congruenceLimit_gt s hs hm hn hr ch (ch.subgroup n) A (m - 1) hn'
    have he := tendsto_nhds_unique (hlim ch) (ht l ch)
    rw [he] at hb
    have hsmall : m - 1 < d l := Nat.cast_lt.mp hb
    filter_upwards [eventually_ge_atTop l] with h hh
    exact le_antisymm (hd h) ((show m ≤ d l by omega).trans (hmono hh))
  · exact ⟨fun _ => m, monotone_const, Eventually.of_forall fun _ => rfl,
      fun _ ch => (hc ⟨ch⟩).elim⟩

theorem freeCongruenceRanks : Statements.FreeCongruenceRanks := by
  intro p _ R _ _ _ _ _ _ s hn hm hs G _ _ _ _ _ hG X _ b a c A
  obtain ⟨hl, hu⟩ := (principalFreeApproximation p R G hG X b).1 A
  exact exists_stable_congruenceLimit s hs hm hn (free_integral_approximation hG b _)
    A (innerRank A) (fun ch => hl.comp ch.tendsto_atBot) hu

include hs hm hn hr in
theorem exists_congruenceRank_tail [IsNoetherianRing R] (m : ℕ)
    (hl : RankLimit (A.map (toLocalization G R)) m)
    (hu : QuotientRankBound (A.map (toLocalization G R)) m) :
    ∃ H, ∀ h ≥ H, ∀ ch : SeparatingChain G,
      Tendsto (fun n => integralRank A (ch.subgroup n) -
        normalizedCongruenceRank s A h (ch.subgroup n)) atTop (𝓝 0) := by
  obtain ⟨d, _, he, ht⟩ := exists_stable_congruenceLimit s hs hm hn hr A m hl hu
  obtain ⟨H, hH⟩ := eventually_atTop.1 he
  refine ⟨H, fun h hh ch => ?_⟩
  have hd := (hl ch).sub (ht h ch)
  rw [hH h hh, sub_self] at hd
  exact hd

end B0188
