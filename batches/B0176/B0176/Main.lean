module

public import B0176.Series.BaseChange
public import B0176.Series.PrincipalSeries
public import B0176.Valuation.BoundedCriterion
public import B0176.Valuation.HahnCounterexample
public import B0176.Valuation.Incoherence
public import B0176.Valuation.RealCriterion
public import B0176.Valuation.SmallWitness
public import B0176.Valuation.ValuationCriterion

public section

noncomputable section

namespace B0176

universe u v w z

theorem principalIdealDomainSeries : Statements.PrincipalIdealDomainSeries.{u, v, w, z} := by
  intro B _ _ _ K _ _ _ L _ f X d
  have h := principalSeries.{u, v, w} B K X
  refine ⟨h.1, h.2.1, fun A => ?_, fun A => ?_⟩
  · have e : (A.map (Series.map (algebraMap B K))).map (Series.map f) =
        A.map (Series.map (f.comp (algebraMap B K))) := Matrix.ext fun _ _ => rfl
    rw [← e, ← (seriesBaseChange.{v, z, w} K L f X).1, Series.innerRank_map_eq]
  · have e : (A.map (Series.mapDegreewiseFinite (algebraMap B K))).map
        (Series.mapDegreewiseFinite f) =
        A.map (Series.mapDegreewiseFinite (f.comp (algebraMap B K))) :=
      Matrix.ext fun _ _ => rfl
    rw [← e, ← (seriesBaseChange.{v, z, w} K L f X).2,
      ← Series.innerRank_mapDegreewiseFinite (K := K)]

theorem valuationDomainSeries : Statements.ValuationDomainSeries.{u, v, w} := by
  refine ⟨?_, realCriterion⟩
  intro K _ Γ _ _ _ _ v hsurj P
  have h := valuationCriterion.{u, v, w} K Γ v hsurj PUnit
  exact ⟨fun X _ _ => (valuationCriterion.{u, v, w} K Γ v hsurj X).1, h.2.1, h.2.2,
    smallWitness K Γ v hsurj, fun X _ => not_properties_of_not_interpolation hsurj,
    fun hb => (boundedCriterion K Γ v hsurj hb).1⟩

theorem weakDimensionWithoutCoherence : Statements.WeakDimensionWithoutCoherence.{u, v, w} :=
  ⟨higherRankIncoherence, hahnCounterexample⟩

end B0176
