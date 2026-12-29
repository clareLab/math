module

public import B0188.ProP.FoxDerivative
public import B0188.ProP.QuotientContinuity

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [CommRing R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R

structure FoxDerivatives (f : G →* Q) [CompactSpace f.ker] (t : Q →* G)
    (he : Function.RightInverse t f) (hp : (p : R) ∈ (⊥ : Ideal R)) (hG : IsProPGroup p G)
    (b : FreeProPBasis p f.ker X) where
  proj : A →ₗ[R] A
  deriv : X → A →ₗ[R] A
  continuous_proj : IsQuotientContinuous proj
  continuous_deriv : ∀ x, IsQuotientContinuous (deriv x)
  proj_apply : ∀ g : G, proj (groupElement R g) = groupElement R (t (f g))
  deriv_apply : ∀ x (g : G), deriv x (groupElement R g) =
    groupElement R (t (f g)) * kernelDerivative f hp hG b x (splitKernel f t he g)

theorem nonempty_foxDerivatives (f : G →* Q) [CompactSpace f.ker] (t : Q →* G)
    (ht : Continuous (t.comp f)) (he : Function.RightInverse t f)
    (hp : (p : R) ∈ (⊥ : Ideal R)) (hG : IsProPGroup p G) (b : FreeProPBasis p f.ker X) :
    Nonempty (FoxDerivatives f t he hp hG b) := by
  obtain ⟨P, hc, hg⟩ := exists_sectionProjection f t ht R
  choose D hd ha using exists_foxDerivative f t ht he hp hG b
  exact ⟨⟨P, D, hc, hd, hg, ha⟩⟩

theorem kernelDerivative_sum (hp : (p : R) ∈ (⊥ : Ideal R)) (hG : IsProPGroup p G)
    (b : FreeProPBasis p f.ker X) (U : OpenNormalSubgroup G) (n : f.ker) (J : Finset X)
    (hj : ∀ x, (b.generators x).val ∉ U → x ∈ J) :
    quotientEvaluation R U (groupElement R n.val) =
      quotientEvaluation R U (1 + ∑ x ∈ J, kernelDerivative f hp hG b x n *
        (groupElement R (b.generators x).val - 1)) := by
  have hh := magnusCocycle_sum hp (IsProPGroup.subgroup f.ker hG) b
    (subgroupIntersection f.ker U) n J hj
  have e := congrArg (mapDomainAlgHom R R (quotientInclusion f.ker U)) hh
  simp only [map_add, map_one, map_sum, map_mul, map_sub, mapDomainAlgHom_apply,
    mapDomain_single] at e
  simp only [map_add, map_one, map_sum, map_mul, map_sub, quotientEvaluation_groupElement,
    quotientEvaluation_kernelDerivative, mapDomainAlgHom_apply]
  exact e

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

include D in
theorem expansion (U : OpenNormalSubgroup G) (J : Finset X)
    (hj : ∀ x, (b.generators x).val ∉ U → x ∈ J) (a : A) :
    quotientEvaluation R U a = quotientEvaluation R U (D.proj a +
      ∑ x ∈ J, D.deriv x a * (groupElement R (b.generators x).val - 1)) := by
  let L := fun x => (LinearMap.mulRight R (groupElement R (b.generators x).val - 1)).comp
    (D.deriv x)
  let F : A →ₗ[R] A := D.proj + ∑ x ∈ J, L x
  have hc : IsQuotientContinuous F :=
    D.continuous_proj.add (IsQuotientContinuous.sum J L fun x =>
      (IsQuotientContinuous.mulRight _).comp (D.continuous_deriv x))
  have hf (y : A) : F y = D.proj y +
      ∑ x ∈ J, D.deriv x y * (groupElement R (b.generators x).val - 1) := by
    simp only [F, L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  rw [← hf]
  suffices (quotientEvaluation R U).toLinearMap =
      (quotientEvaluation R U).toLinearMap.comp F from LinearMap.congr_fun this a
  refine linearMap_ext_groupElement _ _ ⟨U, fun _ _ e => e⟩ (hc U) fun g => ?_
  change quotientEvaluation R U (groupElement R g) = quotientEvaluation R U (F _)
  rw [hf, D.proj_apply]
  simp only [D.deriv_apply, mul_assoc, ← Finset.mul_sum]
  let n := splitKernel f t he g
  have hg : groupElement R g = groupElement R (t (f g)) * groupElement R n.val := by
    rw [← groupElement_mul, section_mul_splitKernel]
  rw [hg, map_mul, kernelDerivative_sum hp hG b U n J hj, ← map_mul, mul_add, mul_one]

end FoxDerivatives

end B0188
