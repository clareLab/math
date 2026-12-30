module

public import B0194.Lattice.InducedSubspace

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

variable {ι H K : Type*} [Group H] [Group K] {φ : H →* K}

theorem InvariantSubspace.ext_starProjection (X Y : InvariantSubspace ι K)
    (h : ∀ i, X.1.topologicalClosure.starProjection (lp.single 2 (i, (1 : K)) 1) =
      Y.1.topologicalClosure.starProjection (lp.single 2 (i, (1 : K)) 1)) : X = Y := by
  have : CompleteSpace X.1 := X.2.1.completeSpace_coe
  have : CompleteSpace Y.1 := Y.2.1.completeSpace_coe
  have hp : X.1.starProjection = Y.1.starProjection := by
    refine ContinuousLinearMap.ext fun v => lp.ext (funext fun p => ?_)
    obtain ⟨i, g⟩ := p
    have e := h i
    rw [starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq X.2.1),
      starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq Y.2.1)] at e
    have he := congrArg (rightTranslate g⁻¹) e
    rw [← starProjection_commutes _ X.2.2, ← starProjection_commutes _ Y.2.2,
      rightTranslate_single, inv_inv, one_mul] at he
    rw [← inner_single_one_left, ← inner_single_one_left,
      ← Submodule.inner_starProjection_left_eq_right, he,
      Submodule.inner_starProjection_left_eq_right]
  refine Subtype.ext (Submodule.ext fun v => ?_)
  rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff, hp]

variable (hφ : Function.Injective φ)
include hφ

theorem homExtend_rightTranslate (g : H) (x : L2 (ι × H)) :
    homExtend hφ ι (rightTranslate g x) = rightTranslate (φ g) (homExtend hφ ι x) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, k⟩ := p
  by_cases hk : k ∈ φ.range
  · obtain ⟨t, rfl⟩ := hk
    change (homExtend hφ ι (rightTranslate g x) : ι × K → ℂ) (i, φ t) =
      (homExtend hφ ι x : ι × K → ℂ) (i, φ t * φ g)
    rw [← map_mul, homExtend_apply_self, homExtend_apply_self]
    rfl
  · have hm : k * φ g ∉ φ.range := fun he => hk
      ((φ.range.mul_mem_cancel_right (show φ g ∈ φ.range from ⟨g, rfl⟩)).mp he)
    change (homExtend hφ ι (rightTranslate g x) : ι × K → ℂ) (i, k) =
      (homExtend hφ ι x : ι × K → ℂ) (i, k * φ g)
    rw [homExtend_apply_of_not_mem hφ _ _ hk, homExtend_apply_of_not_mem hφ _ _ hm]

def restrictedSpace (X : InvariantSubspace ι K) : InvariantSubspace ι H :=
  ⟨X.1.comap (homExtend hφ ι : L2 (ι × H) →ₗ[ℂ] L2 (ι × K)),
    X.2.1.preimage (homExtend hφ ι).continuous, fun g x hx => by
      change homExtend hφ ι (rightTranslate g x) ∈ X.1
      rw [homExtend_rightTranslate]
      exact X.2.2 _ _ hx⟩

theorem induced_restrictedSpace (X : InvariantSubspace ι K)
    (hs : ∀ i j k, k ∉ φ.range →
      (X.1.topologicalClosure.starProjection (lp.single 2 (i, (1 : K)) 1) : ι × K → ℂ)
        (j, k) = 0) : induced hφ (restrictedSpace hφ X) = X := by
  refine InvariantSubspace.ext_starProjection _ _ fun i => ?_
  rw [starProjection_induced_single]
  let Z := restrictedSpace hφ X
  let v : L2 (ι × K) := X.1.topologicalClosure.starProjection (lp.single 2 (i, (1 : K)) 1)
  have he : homExtend hφ ι (homRestrict hφ ι v) = v := by
    refine lp.ext (funext fun p => ?_)
    obtain ⟨j, k⟩ := p
    by_cases hk : k ∈ φ.range
    · obtain ⟨g, rfl⟩ := hk
      rw [homExtend_apply_self, homRestrict_apply]
    · rw [homExtend_apply_of_not_mem hφ _ _ hk]
      exact (hs i j k hk).symm
  have hz : Z.1.topologicalClosure.starProjection (lp.single 2 (i, (1 : H)) 1) =
      homRestrict hφ ι v := by
    have : CompleteSpace Z.1 := Z.2.1.completeSpace_coe
    rw [starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq Z.2.1)]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · change homExtend hφ ι (homRestrict hφ ι v) ∈ X.1
      rw [he]
      exact (IsClosed.submodule_topologicalClosure_eq X.2.1 ▸
        X.1.topologicalClosure.starProjection_apply_mem (lp.single 2 (i, (1 : K)) 1) :
          v ∈ X.1)
    · intro w hw
      have hw' : homExtend hφ ι w ∈ X.1.topologicalClosure :=
        Submodule.le_topologicalClosure _ hw
      have hm := X.1.topologicalClosure.starProjection_inner_eq_zero
        (lp.single 2 (i, (1 : K)) 1) _ hw'
      change ⟪lp.single 2 (i, (1 : K)) 1 - v, homExtend hφ ι w⟫_ℂ = 0 at hm
      rw [← homExtend_single hφ i, ← he, ← map_sub, inner_homExtend_left,
        homRestrict_homExtend] at hm
      exact hm
  exact (congrArg (homExtend hφ ι) hz).trans he

end B0194
