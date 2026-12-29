module

public import B0183.ProP.ResidualApproximation

@[expose] public section

open B0176

noncomputable section

namespace B0183

open Filter IsLocalRing

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : ℕ} [Fact p.Prime] [T2Space G] (hG : IsProPGroup p G)
  {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  (hp : (p : R) ∈ maximalIdeal R)

include hp hG in
theorem rankLimit_of_residual_approximation
    (hr : ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k)
    {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ d : ℕ, RankLimit A d ∧ QuotientRankBound A d := by
  obtain ⟨O, _, _, _, _, _, ho, B, he⟩ := exists_principal_model hp A
  by_cases hz : (p : O) = 0
  · have : CharP O p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hz
    let k := FractionRing O
    let f := algebraMap O k
    let C := B.map (mapCoefficients G f)
    let M := C.map (toLocalization G k)
    have hM : normalizedRank M = normalizedRank A := by
      rw [← he]
      exact funext fun U => normalizedRank_mapCoefficients f (IsFractionRing.injective O k) B U
    by_cases hc : Nonempty (SeparatingChain G)
    · have hlim := hr k C
      refine ⟨innerRank C, fun ch => ?_, fun U => ?_⟩
      · rw [← hM]
        exact hlim ch
      · rw [← hM]
        obtain ⟨ch⟩ := hc
        refine ge_of_tendsto (hlim ch) ?_
        filter_upwards [ch.tendsto_atBot.eventually (eventually_le_atBot U)] with i hi
        exact normalizedRank_antitone hG M hi
    · exact ⟨innerRank A, fun ch => (hc ⟨ch⟩).elim, normalizedRank_le_innerRank A⟩
  · have hne : maximalIdeal O ≠ ⊥ := fun h => hz (Ideal.mem_bot.mp (h ▸ ho))
    have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
      rw [← map_natCast (residue O), residue_eq_zero_iff]
      exact ho)
    obtain ⟨d, hl, hb⟩ := rankLimit_of_residue (hr (ResidueField O)) hne B
    refine ⟨d, fun ch => ?_, fun U => ?_⟩
    · rw [← he]
      exact hl ch
    · rw [← he]
      exact hb U

end B0183
