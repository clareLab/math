module

public import B0206.Statements.Auxiliary
public import B0206.Interpolation.Couple.Duality
public import B0206.Interpolation.Forest.PathVariation

@[expose] public section

namespace B0206.Interpolation

theorem wNormIsNorm : Auxiliary.WNormIsNorm := fun _ _ _ _ _ _ hA hB _ hp =>
  ⟨isNormFun_kNorm hA hB hp, fun f => kTerm_summable hA hB hp f, fun _ f ht =>
    ⟨kFun_nonneg hA hB ht.le f, kFun_le_left hA hB ht.le f, kFun_le_right hA hB ht.le f⟩⟩

theorem coupleEquivalence : Auxiliary.CoupleEquivalence := fun _ _ _ _ _ _ hA hB _ hp =>
  ⟨kNorm_sum_le hA hB hp, exists_jSum_le hA hB hp⟩

theorem kDual : Auxiliary.KDual := fun _ _ _ _ _ _ hA hB _ ht μ => kFun_dual_eq_sSup hA hB ht μ

theorem coupleDuality : Auxiliary.CoupleDuality := fun _ _ _ _ _ _ hA hB _ hp μ =>
  couple_duality hA hB hp μ

theorem ellOneEllInf : Auxiliary.EllOneEllInf := fun _ _ _ _ _ _ w hw _ hr x =>
  weighted_norm_le_kNorm w hw hr x

theorem forestCoupleNorms : Auxiliary.ForestCoupleNorms := forest_couple_norms

theorem forestNormComparison : Auxiliary.ForestNormComparison := fun T hT _ hp f =>
  ⟨normB_le_two_wNorm T hT hp f, wNorm_le_normA T hT hp f⟩

theorem pathVariationBounds : Auxiliary.PathVariationBounds := fun T hT _ hr =>
  path_variation_bounds T hT hr

theorem greedyMarking : Auxiliary.GreedyMarking := greedy_marking

end B0206.Interpolation
