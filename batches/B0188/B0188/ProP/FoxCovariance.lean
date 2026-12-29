module

public import B0188.ProP.FoxProduct
public import B0188.ProP.CocycleAction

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

theorem exists_kernelDerivative_conjugation (hp : (p : R) ∈ (⊥ : Ideal R))
    (hG : IsProPGroup p G) (b : FreeProPBasis p f.ker X) (U : OpenNormalSubgroup G)
    (J : Finset X) :
    ∃ W : OpenNormalSubgroup G, W ≤ U ∧ ∀ x ∈ J, ∀ V : OpenNormalSubgroup G,
      subgroupIntersection f.ker V = subgroupIntersection f.ker U →
      ∀ j : Q, t j ∈ W → ∀ n : f.ker,
        quotientEvaluation R V (kernelDerivative f hp hG b x (kernelConjugate f t j n)) =
          quotientEvaluation R V (kernelDerivative f hp hG b x n) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨U, le_rfl, by simp⟩
  | @insert x J _ ih =>
    obtain ⟨L, hl, hJ⟩ := ih
    obtain ⟨K, _, hk⟩ := exists_magnusCocycle_quotient ⊥ hp (IsProPGroup.subgroup f.ker hG) b
      (subgroupIntersection f.ker U) x rfl
    obtain ⟨W, hw⟩ := IsProPGroup.subgroup_basis f.ker hG K (K.isOpen.mem_nhds (one_mem K))
    refine ⟨L ⊓ W, inf_le_left.trans hl, fun y hy V hv j hj n => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · have heq : QuotientGroup.mk' W.toSubgroup (t j) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hj.2
      have hn : QuotientGroup.mk' W.toSubgroup (kernelConjugate f t j n).val =
          QuotientGroup.mk' W.toSubgroup n.val := by
        change QuotientGroup.mk' W.toSubgroup ((t j)⁻¹ * n.val * t j) = _
        rw [map_mul, map_mul, map_inv, heq, inv_one, one_mul, mul_one]
      have hmn : (kernelConjugate f t j n).val⁻¹ * n.val ∈ W.toSubgroup :=
        QuotientGroup.eq.mp hn
      have hm : (kernelConjugate f t j n)⁻¹ * n ∈ K.toSubgroup := hw hmn
      rw [quotientEvaluation_kernelDerivative, quotientEvaluation_kernelDerivative]
      apply congrArg
      rw [hv]
      exact hk _ _ (QuotientGroup.eq.mpr hm)
    · exact hJ y hy V hv j hj.1 n

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

theorem deriv_mul_section (V : OpenNormalSubgroup G) (x : X) (j : Q)
    (hc : ∀ n : f.ker,
      quotientEvaluation R V (kernelDerivative f hp hG b x (kernelConjugate f t j n)) =
        quotientEvaluation R V (kernelDerivative f hp hG b x n))
    (hd : ∀ n : f.ker, Commute (QuotientGroup.mk' V.toSubgroup n.val)
      (QuotientGroup.mk' V.toSubgroup (t j))) (a : A) :
    quotientEvaluation R V (D.deriv x (a * groupElement R (t j))) =
      quotientEvaluation R V (D.deriv x a * groupElement R (t j)) := by
  let L := LinearMap.mulRight R (groupElement R (t j))
  have hl := IsQuotientContinuous.mulRight (groupElement R (t j))
  have h := D.continuous_deriv x
  suffices (quotientEvaluation R V).toLinearMap.comp ((D.deriv x).comp L) =
      (quotientEvaluation R V).toLinearMap.comp (L.comp (D.deriv x)) from
    LinearMap.congr_fun this a
  refine linearMap_ext_groupElement _ _ ((h.comp hl) V) ((hl.comp h) V) fun g => ?_
  have heq : splitKernel f t he (g * t j) =
      kernelConjugate f t j (splitKernel f t he g) := by
    apply Subtype.ext
    simp only [splitKernel, kernelConjugate, map_mul f, he _, map_mul t, mul_inv_rev, mul_assoc]
  have hm (n : f.ker) :
      Commute (quotientEvaluation R V (groupElement R (t j)))
        (quotientEvaluation R V (kernelDerivative f hp hG b x n)) := by
    rw [quotientEvaluation_groupElement, quotientEvaluation_kernelDerivative]
    generalize magnusCocycle ⊥ hp (IsProPGroup.subgroup f.ker hG) b
      (subgroupIntersection f.ker V) x n = z
    rw [eq_sum_smul_single z, map_sum]
    apply Commute.sum_right
    intro c _
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (subgroupIntersection f.ker V).toSubgroup c
    rw [map_smul, mapDomainAlgHom_apply, mapDomain_single]
    apply Commute.smul_right
    change Commute (single (QuotientGroup.mk' V.toSubgroup (t j)) (1 : R))
      (single (QuotientGroup.mk' V.toSubgroup m.val) 1)
    exact (hd m).symm.map (MonoidAlgebra.of R (GroupQuotient V))
  change quotientEvaluation R V (D.deriv x (groupElement R g * groupElement R (t j))) =
    quotientEvaluation R V (D.deriv x (groupElement R g) * groupElement R (t j))
  rw [← groupElement_mul, D.deriv_apply, heq, map_mul f, he _, map_mul t, groupElement_mul,
    D.deriv_apply, map_mul (quotientEvaluation R V), map_mul (quotientEvaluation R V),
    hc, map_mul (quotientEvaluation R V), map_mul (quotientEvaluation R V), mul_assoc,
    (hm _).eq, mul_assoc]

end FoxDerivatives

end B0188
