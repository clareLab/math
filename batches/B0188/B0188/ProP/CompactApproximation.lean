module

public import B0188.ProP.ResidualSylvester

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Topology IsLocalRing

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [IsDomain R]
  [IsLocalRing R] [IsNoetherianRing R] (hp : (p : R) ∈ maximalIdeal R)
  (hr : ∀ (k : Type u) [Field k] [CharP k p], HasIntegralApproximation G k)
  {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c)

include hp hr in
theorem compact_rankLimit_of_residue :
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
    refine ⟨innerRank C, fun ch => ?_, fun U => ?_⟩
    · rw [← hM]
      exact hr k C ch
    rw [← hM]
    exact (normalizedRank_le_innerRank _ _).trans
      (Nat.cast_le.mpr (innerRank_map_le (toLocalization G k).toRingHom C))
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

include hp hr in
theorem compact_tendsto_of_residue (ch : SeparatingChain G) :
    ∃ d : ℕ, Tendsto (normalizedRank A) atBot (𝓝 (d : ℝ)) ∧
      (⨆ U, normalizedRank A U) = (d : ℝ) := by
  obtain ⟨d, hl, hu⟩ := compact_rankLimit_of_residue hp hr A
  refine ⟨d, (rankLimit_iff_tendsto_atBot ch _ _).mp hl, ?_⟩
  have hb : BddAbove (Set.range (normalizedRank A)) := ⟨d, Set.forall_mem_range.mpr hu⟩
  have : Nonempty (OpenNormalSubgroup G) := ⟨ch.subgroup 0⟩
  exact le_antisymm (ciSup_le hu) (le_of_tendsto (hl ch)
    (Eventually.of_forall fun i => le_ciSup hb (ch.subgroup i)))

end B0188
