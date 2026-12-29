module

public import B0188.ProP.FoxQuotient
public import B0188.ProP.SectionPolynomial

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [Field R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R

variable {W : OpenNormalSubgroup G} (S : SectionQuotient f t W)

def sectionEvaluation (R : Type u) [Field R] :
    completedGroupAlgebra G R →ₐ[R] MonoidAlgebra R S.proj.range :=
  (mapDomainAlgHom R R S.proj.rangeRestrict).comp (quotientEvaluation R W)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace f.ker] in
theorem sectionEvaluation_groupElement (g : G) :
    sectionEvaluation S R (groupElement R g) =
      single (S.proj.rangeRestrict (QuotientGroup.mk' W.toSubgroup g)) 1 := by
  rw [sectionEvaluation, AlgHom.comp_apply, quotientEvaluation_groupElement,
    mapDomainAlgHom_apply, mapDomain_single]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace f.ker] in
theorem sectionEvaluation_section (he : Function.RightInverse t f) (j : Q) (g : S.proj.range)
    (hg : QuotientGroup.mk' W.toSubgroup (t j) = g.val) :
    sectionEvaluation S R (groupElement R (t j)) = single g 1 := by
  rw [sectionEvaluation_groupElement]
  have h : S.proj.rangeRestrict (QuotientGroup.mk' W.toSubgroup (t j)) = g :=
    Subtype.ext (show S.proj (QuotientGroup.mk' W.toSubgroup (t j)) = _ by
      rw [S.proj_mk, he _, hg])
  rw [h]

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

theorem quotientEvaluation_proj (a : A) :
    quotientEvaluation R W (D.proj a) =
      mapDomainAlgHom R R S.proj.range.subtype (sectionEvaluation S R a) := by
  have hh := linearMap_ext_groupElement
    ((quotientEvaluation R W).toLinearMap.comp D.proj)
    ((mapDomainAlgHom R R S.proj.range.subtype).toLinearMap.comp
      (sectionEvaluation S R).toLinearMap)
    (D.continuous_proj W)
    ⟨W, fun _ _ e => congrArg (mapDomainAlgHom R R S.proj.range.subtype)
      (congrArg (mapDomainAlgHom R R S.proj.rangeRestrict) e)⟩ (fun g => by
      change quotientEvaluation R W (D.proj (groupElement R g)) =
        mapDomainAlgHom R R S.proj.range.subtype (sectionEvaluation S R (groupElement R g))
      rw [D.proj_apply, quotientEvaluation_groupElement, sectionEvaluation_groupElement,
        mapDomainAlgHom_apply, mapDomain_single]
      exact congrArg (fun z => single z (1 : R)) (S.proj_mk g).symm)
  exact LinearMap.congr_fun hh a

end FoxDerivatives

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace f.ker] in
theorem sectionEvaluation_eq_zero_of_modelMap [Fintype (GroupQuotient W)]
    [Fintype S.proj.range] (he : Function.RightInverse t f)
    {a c l H : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
    (L : (Fin l → R) →ₗ[R] Fin c → R) (j : Q) (g : S.proj.range)
    (hg : QuotientGroup.mk' W.toSubgroup (t j) = g.val) (d : Fin H → Fin l → R)
    (hz : modelMap (translationRepresentation R S.proj.rangeRestrict)
      (M.map (quotientEvaluation R W)) (sectionCoefficients L S.proj.range g H d) = 0)
    (i : Fin a) :
    sectionEvaluation S R (∑ u, M i u *
      sectionPolynomial L (groupElement R (t j) - 1) d u) = 0 := by
  apply coeff_injective
  ext q
  have h := congrFun (congrFun hz i) q
  rw [modelMap_apply, Finset.sum_apply] at h
  refine Eq.trans ?_ h
  rw [map_sum, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hh : sectionEvaluation S R (sectionPolynomial L (groupElement R (t j) - 1) d u) =
      sectionPolynomial L (single g (1 : R) - 1) d u := by
    simp only [sectionPolynomial, map_sum, map_smul, map_pow, map_sub, map_one,
      sectionEvaluation_section S he j g hg]
  rw [map_mul, hh, coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  rw [Finset.sum_apply]
  exact sum_coeff_mapDomain S.proj.rangeRestrict (quotientEvaluation R W (M i u))
    (fun y => (sectionPolynomial L (single g (1 : R) - 1) d u).coeff (y⁻¹ * q))

end B0188
