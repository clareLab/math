module

public import B0183.ProP.CosetQuotient
public import B0183.ProP.QuotientRank

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] (R : Type u) [CommRing R]
  (H : Subgroup G)

def subgroupInclusion : completedGroupAlgebra H R →ₐ[R] completedGroupAlgebra G R where
  toFun x := ⟨fun U => mapDomainAlgHom R R (quotientInclusion H U)
    (quotientEvaluation R (subgroupIntersection H U) x), by
      intro U V h
      dsimp only
      rw [← quotientEvaluation_compatible R (subgroupIntersection_mono H h)]
      generalize quotientEvaluation R (subgroupIntersection H U) x = z
      rw [← sum_coeff_single z, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp only [quotientAlgebraMap, mapDomainAlgHom_apply, mapDomain_single,
        quotientInclusion_comp H h]⟩
  map_zero' := by
    refine Subtype.ext (funext fun U => ?_)
    exact (mapDomainAlgHom R R (quotientInclusion H U)).map_zero
  map_one' := by
    refine Subtype.ext (funext fun U => ?_)
    exact (mapDomainAlgHom R R (quotientInclusion H U)).map_one
  map_add' x y := by
    refine Subtype.ext (funext fun U => ?_)
    exact map_add (mapDomainAlgHom R R (quotientInclusion H U))
      (x.val (subgroupIntersection H U)) (y.val (subgroupIntersection H U))
  map_mul' x y := by
    refine Subtype.ext (funext fun U => ?_)
    exact map_mul (mapDomainAlgHom R R (quotientInclusion H U))
      (x.val (subgroupIntersection H U)) (y.val (subgroupIntersection H U))
  commutes' r := by
    refine Subtype.ext (funext fun U => ?_)
    exact (mapDomainAlgHom R R (quotientInclusion H U)).commutes r

theorem quotientEvaluation_subgroupInclusion (U : OpenNormalSubgroup G)
    (x : completedGroupAlgebra H R) :
    quotientEvaluation R U (subgroupInclusion R H x) =
      mapDomainAlgHom R R (quotientInclusion H U)
        (quotientEvaluation R (subgroupIntersection H U) x) :=
  rfl

theorem subgroupInclusion_groupElement (g : H) :
    subgroupInclusion R H (groupElement R g) = groupElement R g.val := by
  refine Subtype.ext (funext fun U => ?_)
  change mapDomainAlgHom R R (quotientInclusion H U)
    (single (QuotientGroup.mk' (subgroupIntersection H U).toSubgroup g) 1) = _
  rw [mapDomainAlgHom_apply, mapDomain_single]
  rfl

theorem groupElement_mul (g h : G) :
    groupElement R (g * h) = groupElement R g * groupElement R h := by
  refine Subtype.ext (funext fun U => ?_)
  change single (QuotientGroup.mk' U.toSubgroup (g * h)) (1 : R) =
    single (QuotientGroup.mk' U.toSubgroup g) 1 * single (QuotientGroup.mk' U.toSubgroup h) 1
  rw [single_mul_single, mul_one, map_mul]

theorem groupElement_one : groupElement R (1 : G) = 1 := by
  refine Subtype.ext (funext fun U => ?_)
  change single (QuotientGroup.mk' U.toSubgroup 1) (1 : R) = 1
  rw [map_one, ← one_def]

end B0188
