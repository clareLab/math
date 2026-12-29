module

public import B0183.ProP.RankSpecialization
public import B0183.Valuation.PrincipalCompletion

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra IsLocalRing

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R]
  {O : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O]
  (hp : (p : R) ∈ maximalIdeal R) (hO : (p : O) ∈ maximalIdeal O)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X) (ι : R →+* O)

theorem map_quotientSeriesEval (U : OpenNormalSubgroup G) (f : Series R X) :
    mapRingHom _ ι (quotientSeriesEval (maximalIdeal R) hp hG b U f) =
      quotientSeriesEval (maximalIdeal O) hO hG b U (Series.map ι f) := by
  let y := quotientSeriesEval (maximalIdeal R) hp hG b U f
  let z := quotientSeriesEval (maximalIdeal O) hO hG b U (Series.map ι f)
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [coeff_mapRingHom]
  change ι (y.coeff g) = z.coeff g
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing
    (maximalIdeal O) (maximalIdeal.isMaximal O).ne_top]
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  let π := Ideal.Quotient.mk (maximalIdeal O ^ n)
  have he : π ((p : O) ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hO n)
  have he' : (π.comp ι) ((p : R) ^ n) = 0 := by
    rw [RingHom.comp_apply, map_pow, map_natCast, he]
  have h : mapRingHom _ (π.comp ι) y = mapRingHom _ π z := by
    unfold y z
    rw [mapRingHom_quotientSeriesEval_eq_eval hp hG b _ he',
      mapRingHom_quotientSeriesEval_eq_eval hO hG b _ he]
    rfl
  have hc := congrArg (fun x => x.coeff g) h
  simp only [coeff_mapRingHom, RingHom.comp_apply] at hc
  change _ ∈ maximalIdeal O ^ n
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  exact sub_eq_zero.mpr hc

variable [IsDomain R] [IsDomain O] (hι : Function.Injective ι)

include hι in
theorem normalizedRank_map_series {a c : ℕ} (F : Mat (Series R X) a c)
    (U : OpenNormalSubgroup G) :
    normalizedRank (((F.map (Series.mapRingHom ι)).map
      (basisEvaluation (maximalIdeal O) hO hG b)).map (toLocalization G O)) U =
    normalizedRank ((F.map (basisEvaluation (maximalIdeal R) hp hG b)).map
      (toLocalization G R)) U := by
  let A := (F.map (basisEvaluation (maximalIdeal R) hp hG b)).map (toLocalization G R)
  let B := ((F.map (Series.mapRingHom ι)).map
    (basisEvaluation (maximalIdeal O) hO hG b)).map (toLocalization G O)
  let ιK : FractionRing R →+* FractionRing O := IsFractionRing.map hι
  have he : quotientMatrix B U = (quotientMatrix A U).map ιK := by
    refine Matrix.ext fun i j => ?_
    simp only [quotientMatrix, Matrix.of_apply, A, B, Matrix.map_apply,
      fractionEvaluation_toLocalization, coeff_mapRingHom]
    let f := F i.1 j.1
    let g := i.2 * j.2⁻¹
    change algebraMap O (FractionRing O)
        ((quotientSeriesEval _ hO hG b U (Series.map ι f)).coeff g) =
      ιK (algebraMap R (FractionRing R) ((quotientSeriesEval _ hp hG b U f).coeff g))
    rw [← map_quotientSeriesEval hp hO hG b ι U f, coeff_mapRingHom]
    simp [ιK, IsFractionRing.map, IsLocalization.map_eq]
  let _ := Fintype.ofFinite (GroupQuotient U)
  unfold normalizedRank
  suffices quotientRank B U = quotientRank A U from
    congrArg (fun n : ℕ => (n : ℝ) / U.toSubgroup.index) this
  change (quotientMatrix B U).rank = (quotientMatrix A U).rank
  rw [he]
  have h₁ := rank_map_le_of_injective ιK (RingHom.id _) Function.injective_id (quotientMatrix A U)
  have h₂ := rank_map_le_of_injective (RingHom.id _) ιK ιK.injective (quotientMatrix A U)
  exact le_antisymm h₁ h₂

end B0183
