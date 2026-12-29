module

public import B0188.ProP.ClosedSubgroup
public import B0188.ProP.InducedCocycle

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {Q : Type v} [Group Q]
  (f : G →* Q) (t : Q →* G) (ht : Continuous (t.comp f)) (he : Function.RightInverse t f)

def splitKernel (g : G) : f.ker :=
  ⟨(t (f g))⁻¹ * g, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he _, inv_mul_cancel]⟩

omit [TopologicalSpace G] in
theorem section_mul_splitKernel (g : G) :
    t (f g) * (splitKernel f t he g).val = g :=
  mul_inv_cancel_left _ _

omit [TopologicalSpace G] in
theorem splitKernel_mul (g : G) (h : f.ker) :
    splitKernel f t he (g * h.val) = splitKernel f t he g * h := by
  apply Subtype.ext
  simp only [splitKernel, Subgroup.coe_mul, map_mul f, MonoidHom.mem_ker.mp h.property, mul_one,
    mul_assoc]

omit [TopologicalSpace G] in
theorem cosetCorrection_eq_splitKernel (g : G) (j : Q) :
    cosetCorrection f t he g j = splitKernel f t he (g * t j) := by
  apply Subtype.ext
  simp only [cosetCorrection, splitKernel, map_mul f, he _, mul_assoc]

def invariantSubgroup (U : OpenNormalSubgroup G) : OpenNormalSubgroup G :=
  U ⊓ { toOpenSubgroup := U.toOpenSubgroup.comap (t.comp f) ht
        isNormal' := U.isNormal'.comap (t.comp f) }

theorem invariantSubgroup_le (U : OpenNormalSubgroup G) :
    invariantSubgroup f t ht U ≤ U :=
  inf_le_left

include he in
theorem section_mem_invariantSubgroup (U : OpenNormalSubgroup G) {g : G}
    (hg : g ∈ invariantSubgroup f t ht U) : t (f g) ∈ invariantSubgroup f t ht U := by
  have hm : t (f g) ∈ U := hg.2
  exact ⟨hm, show t (f (t (f g))) ∈ U by rw [he _]; exact hm⟩

theorem section_congr (U : OpenNormalSubgroup G) {g h : G}
    (e : QuotientGroup.mk' (invariantSubgroup f t ht U).toSubgroup g =
      QuotientGroup.mk' (invariantSubgroup f t ht U).toSubgroup h) :
    QuotientGroup.mk' U.toSubgroup (t (f g)) = QuotientGroup.mk' U.toSubgroup (t (f h)) := by
  have hm : g⁻¹ * h ∈ invariantSubgroup f t ht U := QuotientGroup.eq.mp e
  have hn : t (f (g⁻¹ * h)) ∈ U := hm.2
  rw [map_mul, map_inv, map_mul, map_inv] at hn
  exact QuotientGroup.eq.mpr hn

theorem splitKernel_congr (U : OpenNormalSubgroup G) {g h : G}
    (e : QuotientGroup.mk' (invariantSubgroup f t ht U).toSubgroup g =
      QuotientGroup.mk' (invariantSubgroup f t ht U).toSubgroup h) :
    QuotientGroup.mk' (subgroupIntersection f.ker U).toSubgroup (splitKernel f t he g) =
      QuotientGroup.mk' (subgroupIntersection f.ker U).toSubgroup (splitKernel f t he h) := by
  apply quotientInclusion_injective f.ker U
  have hgh : QuotientGroup.mk' U.toSubgroup g = QuotientGroup.mk' U.toSubgroup h :=
    congrArg (quotientHom (invariantSubgroup_le f t ht U)) e
  change QuotientGroup.mk' U.toSubgroup ((t (f g))⁻¹ * g) =
    QuotientGroup.mk' U.toSubgroup ((t (f h))⁻¹ * h)
  rw [map_mul, map_inv, map_mul, map_inv, section_congr f t ht U e, hgh]

end B0188
