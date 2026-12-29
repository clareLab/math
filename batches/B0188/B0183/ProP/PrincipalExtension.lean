module

public import B0183.ProP.CoefficientExtension
public import B0183.ProP.ProcyclicRank

@[expose] public section

open B0176

noncomputable section

namespace B0183

open Filter IsLocalRing

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X) {a c : ℕ}

include hp in
omit [Fact p.Prime] [IsAdicComplete (maximalIdeal R) R] in
theorem exists_complete_principal_extension_of_natCast :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsPrincipalIdealRing O)
      (_ : IsLocalRing O) (_ : IsAdicComplete (maximalIdeal O) O) (ι : R →+* O),
      Function.Injective ι ∧ (p : O) ∈ maximalIdeal O := by
  by_cases hz : (p : R) = 0
  · have : IsAdicComplete (maximalIdeal (FractionRing R)) (FractionRing R) := by
      rw [maximalIdeal_eq_bot]
      infer_instance
    refine ⟨FractionRing R, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, algebraMap R _, IsFractionRing.injective R _, ?_⟩
    rw [maximalIdeal_eq_bot]
    exact natCast_mem_bot_of_eq_zero hz
  obtain ⟨O, _, _, _, _, _, ι, hι, hιp⟩ := exists_complete_principal_extension hz
    ((mem_maximalIdeal _).mp hp)
  rw [map_natCast] at hιp
  exact ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, hι, hιp⟩

theorem exists_principal_series (F : Mat (Series R X) a c) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsPrincipalIdealRing O)
      (_ : IsLocalRing O) (_ : IsAdicComplete (maximalIdeal O) O)
      (hO : (p : O) ∈ maximalIdeal O) (M : Mat (Series O X) a c),
      innerRank M = innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R)))) ∧
        ∀ U, normalizedRank ((M.map (basisEvaluation (maximalIdeal O) hO hG b)).map
          (toLocalization G O)) U = normalizedRank
          ((F.map (basisEvaluation (maximalIdeal R) hp hG b)).map (toLocalization G R)) U := by
  obtain ⟨O, _, _, _, _, _, ι, hι, hO⟩ := exists_complete_principal_extension_of_natCast hp
  let M := F.map (Series.mapRingHom ι)
  refine ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hO,
    M, ?_, normalizedRank_map_series hp hO hG b ι hι F⟩
  let ιK : FractionRing R →+* FractionRing O := IsFractionRing.map hι
  rw [← Series.innerRank_map_eq (K := FractionRing O) M,
    Series.innerRank_extension ιK (F.map (Series.mapRingHom (algebraMap R (FractionRing R))))]
  congr 1
  ext i j w
  simp [M, ιK, Series.coeff_map, Series.mapRingHom_apply, IsFractionRing.map,
    IsLocalization.map_eq]

theorem rankLimit_procyclic_series (b : FreeProPBasis p G Unit) (F : Mat (Series R Unit) a c) :
    RankLimit ((F.map (basisEvaluation (maximalIdeal R) hp hG b)).map (toLocalization G R))
      (innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R))))) := by
  obtain ⟨O, _, _, _, _, _, hO, M, he, hM⟩ := exists_principal_series hp hG b F
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue O), residue_eq_zero_iff]
    exact hO)
  intro ch
  refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hε := half_pos (sub_pos.mpr hs)
    filter_upwards [ch.tendsto_atBot.eventually
      (eventually_normalizedRank_procyclic hO hG b M _ hε)] with n hn
    rw [← hM]
    rw [he] at hn
    exact lt_of_lt_of_le (by linarith) hn
  · refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ hs
    by_cases hz : (p : R) = 0
    · exact normalizedRank_le_of_charP _ hp hG b hz F _
    · exact normalizedRank_le_of_mixed hp hG b hz F _

include hG in
theorem exists_integral_rankLimit_procyclic (b : FreeProPBasis p G Unit)
    (A : Mat (LocalizedGroupAlgebra G R) a c) (hp : (p : R) ∈ maximalIdeal R) :
    ∃ d : ℕ, RankLimit A d ∧ QuotientRankBound A d := by
  obtain ⟨s, hs, M, hM⟩ := exists_smul_matrix_eq A
  obtain ⟨F, hF, hbound⟩ := quotientRankBound_of_series hp hG b M
  refine ⟨innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R)))), ?_, ?_⟩
  · rw [← rankLimit_smul_iff hs, hM, ← hF]
    exact rankLimit_procyclic_series hp hG b F
  · rw [← quotientRankBound_smul_iff hs, hM]
    exact hbound

end B0183
