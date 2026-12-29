module

public import B0188.ProP.LinearExtension
public import B0188.ProP.MagnusIdentity
public import B0188.ProP.SplitQuotient
public import B0188.ProP.SubgroupInclusion

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra B0176.Series B0183.Series

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  (f : G →* Q) (t : Q →* G) (ht : Continuous (t.comp f)) (he : Function.RightInverse t f)
  {R : Type u} [CommRing R]

include ht in
variable (R) in
theorem exists_sectionProjection :
    ∃ P : completedGroupAlgebra G R →ₗ[R] completedGroupAlgebra G R,
      IsQuotientContinuous P ∧ ∀ g : G, P (groupElement R g) = groupElement R (t (f g)) := by
  apply exists_completedLinearMap (fun g => groupElement R (t (f g)))
  refine fun U => ⟨invariantSubgroup f t ht U, fun g h e => ?_⟩
  rw [quotientEvaluation_groupElement, quotientEvaluation_groupElement, section_congr f t ht U e]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace f.ker]
  {p : ℕ} [Fact p.Prime] {X : Type w}
  (hp : (p : R) ∈ (⊥ : Ideal R)) (hG : IsProPGroup p G) (b : FreeProPBasis p f.ker X)

def kernelDerivative (x : X) (n : f.ker) : completedGroupAlgebra G R :=
  subgroupInclusion R f.ker (basisEvaluation ⊥ hp (IsProPGroup.subgroup f.ker hG) b
    (rightQuotient x (magnus ⊥ hp (IsProPGroup.subgroup f.ker hG) b n)))

theorem quotientEvaluation_kernelDerivative (U : OpenNormalSubgroup G) (x : X) (n : f.ker) :
    quotientEvaluation R U (kernelDerivative f hp hG b x n) =
      mapDomainAlgHom R R (quotientInclusion f.ker U)
        (magnusCocycle ⊥ hp (IsProPGroup.subgroup f.ker hG) b (subgroupIntersection f.ker U) x n) :=
  rfl

theorem kernelDerivative_mul (x : X) (m n : f.ker) :
    kernelDerivative f hp hG b x (m * n) = kernelDerivative f hp hG b x m +
      groupElement R m.val * kernelDerivative f hp hG b x n := by
  refine Subtype.ext (funext fun U => ?_)
  change quotientEvaluation R U (kernelDerivative f hp hG b x (m * n)) =
    quotientEvaluation R U (kernelDerivative f hp hG b x m +
      groupElement R m.val * kernelDerivative f hp hG b x n)
  rw [quotientEvaluation_kernelDerivative, magnusCocycle_mul, map_add, map_mul, map_add, map_mul,
    quotientEvaluation_kernelDerivative, quotientEvaluation_kernelDerivative,
    quotientEvaluation_groupElement]
  simp only [mapDomainAlgHom_apply, mapDomain_single]
  rfl

theorem kernelDerivative_generator [DecidableEq X] (x y : X) :
    kernelDerivative f hp hG b x (b.generators y) = if x = y then 1 else 0 := by
  refine Subtype.ext (funext fun U => ?_)
  change quotientEvaluation R U (kernelDerivative f hp hG b x (b.generators y)) =
    quotientEvaluation R U (if x = y then 1 else 0)
  rw [quotientEvaluation_kernelDerivative, magnusCocycle_generator]
  split <;> simp

theorem kernelDerivative_congr (U : OpenNormalSubgroup G) (x : X) :
    ∃ W : OpenNormalSubgroup G, W ≤ U ∧ ∀ m n : f.ker,
      QuotientGroup.mk' W.toSubgroup m.val = QuotientGroup.mk' W.toSubgroup n.val →
        quotientEvaluation R U (kernelDerivative f hp hG b x m) =
          quotientEvaluation R U (kernelDerivative f hp hG b x n) := by
  obtain ⟨V, _, hv⟩ := exists_magnusCocycle_quotient ⊥ hp (IsProPGroup.subgroup f.ker hG) b
    (subgroupIntersection f.ker U) x rfl
  obtain ⟨W, hw⟩ := IsProPGroup.subgroup_basis f.ker hG V (V.isOpen.mem_nhds (one_mem V))
  refine ⟨W ⊓ U, inf_le_right, fun m n e => ?_⟩
  have hm : m.val⁻¹ * n.val ∈ (W ⊓ U : OpenNormalSubgroup G) := QuotientGroup.eq.mp e
  have hn : m⁻¹ * n ∈ V.toSubgroup := hw hm.1
  rw [quotientEvaluation_kernelDerivative, quotientEvaluation_kernelDerivative,
    hv m n (QuotientGroup.eq.mpr hn)]

include ht in
theorem exists_foxDerivative (x : X) :
    ∃ D : completedGroupAlgebra G R →ₗ[R] completedGroupAlgebra G R,
      IsQuotientContinuous D ∧ ∀ g : G, D (groupElement R g) =
        groupElement R (t (f g)) * kernelDerivative f hp hG b x (splitKernel f t he g) := by
  apply exists_completedLinearMap (fun g => groupElement R (t (f g)) *
    kernelDerivative f hp hG b x (splitKernel f t he g))
  intro U
  obtain ⟨W, hw, hc⟩ := kernelDerivative_congr f hp hG b U x
  refine ⟨invariantSubgroup f t ht W, fun g h e => ?_⟩
  have ha := congrArg (quotientHom hw) (section_congr f t ht W e)
  have heq : QuotientGroup.mk' U.toSubgroup (t (f g)) =
      QuotientGroup.mk' U.toSubgroup (t (f h)) := ha
  have hb := congrArg (quotientInclusion f.ker W) (splitKernel_congr f t ht he W e)
  rw [map_mul, map_mul, quotientEvaluation_groupElement, quotientEvaluation_groupElement,
    heq, hc (splitKernel f t he g) (splitKernel f t he h) hb]

end B0188
