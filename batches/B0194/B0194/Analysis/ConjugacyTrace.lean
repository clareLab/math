module

public import B0194.Analysis.RankNullity

@[expose] public noncomputable section

namespace B0194

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct Classical

variable {ι κ G : Type*} [Group G]

def conjugacySum (S : Finset G) : L2 (ι × G) →L[ℂ] L2 (ι × G) :=
  ∑ s ∈ S, (rightTranslate s).toContinuousLinearEquiv.toContinuousLinearMap

theorem conjugacySum_apply (S : Finset G) (x : L2 (ι × G)) :
    conjugacySum S x = ∑ s ∈ S, rightTranslate s x := by
  rw [conjugacySum, sum_apply]
  rfl

theorem conjugacySum_commutes (S : Finset G) (hs : ∀ g, ∀ s ∈ S, g * s * g⁻¹ ∈ S) :
    CommutesWithRightTranslations (conjugacySum (ι := ι) S) := by
  intro g x
  rw [conjugacySum_apply, conjugacySum_apply, map_sum]
  symm
  refine Finset.sum_bij (fun s _ => g * s * g⁻¹) (hs g) ?_ ?_ ?_
  · intro s _ t _ he
    exact mul_left_cancel (mul_right_cancel he)
  · intro s h
    refine ⟨_, hs g⁻¹ s h, ?_⟩
    group
  · intro s _
    rw [rightTranslate_rightTranslate, rightTranslate_rightTranslate, inv_mul_cancel_right]

theorem conjugacySum_map (S : Finset G) {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (ht : CommutesWithRightTranslations T) (x : L2 (κ × G)) :
    T (conjugacySum S x) = conjugacySum S (T x) := by
  rw [conjugacySum_apply, conjugacySum_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => ht s x

variable [Fintype ι] [Fintype κ]

def classTrace (S : Finset G) (T : L2 (ι × G) →L[ℂ] L2 (ι × G)) : ℂ :=
  ∑ i, ⟪lp.single 2 (i, (1 : G)) (1 : ℂ),
    conjugacySum S (T (lp.single 2 (i, 1) 1))⟫_ℂ

theorem classTrace_comp (S : Finset G) (hs : ∀ g, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (T : L2 (κ × G) →L[ℂ] L2 (ι × G)) (Y : L2 (ι × G) →L[ℂ] L2 (κ × G))
    (ht : CommutesWithRightTranslations T) (hy : CommutesWithRightTranslations Y) :
    classTrace S (T.comp Y) = classTrace S (Y.comp T) := by
  have he := sum_inner_single_comp (inst := inferInstance) (inst' := inferInstance)
    ((conjugacySum S).comp T) Y ((conjugacySum_commutes S hs).comp ht) hy
  simp only [classTrace, ContinuousLinearMap.comp_apply, conjugacySum_map S hy] at he ⊢
  exact he

omit [Fintype ι] in
theorem tendsto_classTrace_gram (S : Finset G) (T : L2 (κ × G) →L[ℂ] L2 (ι × G)) :
    Tendsto (fun n : ℕ => classTrace S ((T†).comp (T.comp
      ((gramEquiv T (Nat.one_div_pos_of_nat (n := n))).symm :
        L2 (κ × G) →L[ℂ] L2 (κ × G))))) atTop (𝓝 (classTrace S (T.ker)ᗮ.starProjection)) := by
  unfold classTrace
  refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.inner ?_
  exact ((conjugacySum S).continuous.tendsto _).comp (tendsto_gram_gramEquiv_symm T _)

theorem classTrace_range (S : Finset G) (hs : ∀ g, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (T : L2 (κ × G) →L[ℂ] L2 (ι × G)) (ht : CommutesWithRightTranslations T) :
    classTrace S T.range.topologicalClosure.starProjection =
      classTrace S (T.ker)ᗮ.starProjection := by
  have he : T.range.topologicalClosure = ((T†).ker)ᗮ := by
    rw [orthogonal_ker, adjoint_adjoint]
  have hp : T.range.topologicalClosure.starProjection = ((T†).ker)ᗮ.starProjection :=
    ContinuousLinearMap.ext (starProjection_eq_of_eq he)
  rw [hp]
  refine tendsto_nhds_unique ((tendsto_classTrace_gram S (T†)).congr ?_)
    (tendsto_classTrace_gram S T)
  intro n
  let R : L2 (ι × G) →L[ℂ] L2 (ι × G) :=
    (gramEquiv (T†) (Nat.one_div_pos_of_nat (n := n))).symm
  have hR : CommutesWithRightTranslations R := ht.adjoint.gramEquiv_symm _
  have hc := classTrace_comp S hs T ((T†).comp R) ht (ht.adjoint.comp hR)
  have he' : R.comp T = T.comp ((gramEquiv T (Nat.one_div_pos_of_nat (n := n))).symm :
      L2 (κ × G) →L[ℂ] L2 (κ × G)) :=
    ContinuousLinearMap.ext (gramEquiv_adjoint_symm_apply T _)
  rw [ContinuousLinearMap.comp_assoc, he'] at hc
  rw [adjoint_adjoint]
  exact hc

end B0194
