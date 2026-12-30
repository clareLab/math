module

public import B0194.Rank.OrbitMatrix
public import B0194.Rank.InducedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace
open scoped Classical

universe u

variable {G : Type u} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x)
  (P : Finset (G ⧸ H)) (hp : ∀ x, x ∈ P)
  {ι κ μ : Type u}

include hp in
theorem cosetExtend_cosetRestrict (x : L2 (ι × G)) :
    cosetExtend c hc P ι (cosetRestrict c hc P ι x) = x :=
  lp.ext (funext fun p => cosetExtend_cosetRestrict_apply c hc P ι x p.1 p.2 (hp _))

theorem cosetRestrict_translate (h : H) (x : L2 (ι × G)) :
    cosetRestrict c hc P ι (rightTranslate (h : G) x) =
      rightTranslate h (cosetRestrict c hc P ι x) := by
  refine lp.ext (funext fun p => ?_)
  rw [cosetRestrict_apply, rightTranslate_apply, rightTranslate_apply, cosetRestrict_apply]
  simp only [Subgroup.coe_mul, mul_assoc]

include hp in
theorem cosetExtend_translate (h : H) (y : L2 ((P × ι) × H)) :
    cosetExtend c hc P ι (rightTranslate h y) =
      rightTranslate (h : G) (cosetExtend c hc P ι y) := by
  rw [← cosetExtend_cosetRestrict c hc P hp
    (rightTranslate (h : G) (cosetExtend c hc P ι y)), cosetRestrict_translate,
    cosetRestrict_cosetExtend]

def cosetSpace (hp : ∀ x, x ∈ P) (X : InvariantSubspace ι G) : InvariantSubspace (P × ι) H :=
  ⟨X.1.comap (cosetExtend c hc P ι).toLinearMap,
    X.2.1.preimage (cosetExtend c hc P ι).continuous, fun h y hy => by
      change cosetExtend c hc P ι (rightTranslate h y) ∈ X.1
      rw [cosetExtend_translate c hc P hp]
      exact X.2.2 _ _ hy⟩

variable [Fintype ι] [Fintype κ] [Fintype μ]

theorem dim_cosetSpace (X : InvariantSubspace ι G) :
    dim (cosetSpace c hc P hp X) = P.card * dim X := by
  have : CompleteSpace X.1 := X.2.1.completeSpace_coe
  let Y := cosetSpace c hc P hp X
  refine le_antisymm (vnDim_le_card_mul_vnDim c hc P ι X.1 X.2.1 X.2.2 Y.1 Y.2.1
    fun _ hy => hy) (card_mul_vnDim_le_vnDim c hc P ι X.1 X.2.1 X.2.2 Y.1 Y.2.1 ?_)
  intro y
  change cosetExtend c hc P ι (cosetRestrict c hc P ι
    (X.1.starProjection (cosetExtend c hc P ι y))) ∈ X.1
  rw [cosetExtend_cosetRestrict c hc P hp]
  exact X.1.starProjection_apply_mem _

theorem dimDist_cosetSpace (X Y : InvariantSubspace ι G) :
    dimDist dim (cosetSpace c hc P hp X) (cosetSpace c hc P hp Y) =
      P.card * dimDist dim X Y := by
  have he : cosetSpace c hc P hp (X ⊓ Y) = cosetSpace c hc P hp X ⊓ cosetSpace c hc P hp Y := by
    apply Subtype.ext
    rw [val_inf]
    change (X ⊓ Y).1.comap _ = _
    rw [val_inf]
    rfl
  rw [dimDist, ← he, dim_cosetSpace, dim_cosetSpace, dim_cosetSpace, dimDist]
  ring

include hp in
theorem exists_coset_matrix (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    ∃ B : Matrix (P × ι) (P × κ) (MonoidAlgebra ℂ H),
      ∀ x, convolveCLM B x = cosetRestrict c hc P ι
        (convolveCLM A (cosetExtend c hc P κ x)) := by
  let T := (cosetRestrict c hc P ι).comp ((convolveCLM A).comp (cosetExtend c hc P κ))
  have ht : CommutesWithRightTranslations T := by
    intro h y
    simp only [T, ContinuousLinearMap.comp_apply, cosetExtend_translate c hc P hp h,
      convolveCLM_commutes A (h : G), cosetRestrict_translate]
  have hf (q : P × κ) : (Function.support (T (lp.single 2 (q, 1) 1) : _ → ℂ)).Finite := by
    have hs : (Function.support (lp.single 2 (q.2, c q.1) (1 : ℂ) : κ × G → ℂ)).Finite := by
      refine (Set.finite_singleton (q.2, c q.1)).subset fun p h => ?_
      by_contra hn
      exact h (lp.single_apply_ne _ _ _ (show p ≠ (q.2, c q.1) from hn))
    unfold T
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cosetExtend_single]
    exact (finite_support_convolveCLM A _ hs).preimage (cosetEmbedding_injective c hc P ι).injOn
  obtain ⟨B, he⟩ := exists_convolution_of_finite_columns T ht hf
  exact ⟨B, fun x => DFunLike.congr_fun he.symm x⟩

theorem map_closedRange {K : Type u} [Group K] {α β : Type u} [Fintype α] [Fintype β]
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix α β (MonoidAlgebra ℂ K))
    (T : L2 (ι × G) →L[ℂ] L2 (α × K))
    (ht : ∀ x, T (convolveCLM A x) ∈ (convolveCLM B).range)
    {z : L2 (ι × G)} (hz : z ∈ (closedRange A).1) : T z ∈ (closedRange B).1 := by
  have hl : (closedRange A).1 ≤ (closedRange B).1.comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ ((closedRange B).2.1.preimage T.continuous)
    rintro _ ⟨x, rfl⟩
    exact Submodule.le_topologicalClosure _ (ht x)
  exact hl hz

theorem cosetSpace_projectedKernel (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) :
    IsPP (cosetSpace c hc P hp (projectedKernel A B)) := by
  obtain ⟨C, hC⟩ := exists_coset_matrix c hc P hp A
  obtain ⟨D, hD⟩ := exists_coset_matrix c hc P hp B
  have he : cosetSpace c hc P hp (projectedKernel A B) = projectedKernel C D := by
    apply Subtype.ext
    ext x
    change cosetExtend c hc P κ x ∈ (projectedKernel A B).1 ↔ _
    rw [mem_projectedKernel_iff, mem_projectedKernel_iff]
    constructor
    · intro hx
      rw [hC]
      refine map_closedRange B D (cosetRestrict c hc P ι)
        (fun y => ⟨cosetRestrict c hc P μ y, ?_⟩) hx
      rw [ContinuousLinearMap.coe_coe, hD, cosetExtend_cosetRestrict c hc P hp]
    · intro hx
      have hy := map_closedRange D B (cosetExtend c hc P ι)
        (fun y => ⟨cosetExtend c hc P μ y, by
          rw [ContinuousLinearMap.coe_coe, hD, cosetExtend_cosetRestrict c hc P hp]⟩) hx
      rwa [hC, cosetExtend_cosetRestrict c hc P hp] at hy
  rw [he]
  exact isPP_projectedKernel _ _

theorem PPClosure.coset {X : InvariantSubspace ι G} (hx : PPClosure X) :
    PPClosure (cosetSpace c hc P hp X) := by
  intro ε hε
  have hn : (0 : ℝ) < P.card := by
    exact_mod_cast Finset.card_pos.mpr (show P.Nonempty from ⟨((1 : G) : G ⧸ H), hp _⟩)
  obtain ⟨Y, hy, he⟩ := hx _ (div_pos hε hn)
  refine ⟨cosetSpace c hc P hp Y, ?_, ?_⟩
  · obtain ⟨_, _, _, _, A, B, rfl⟩ := hy
    exact cosetSpace_projectedKernel c hc P hp A B
  · rw [dimDist_cosetSpace, mul_comm]
    exact (lt_div_iff₀ hn).mp he

end B0194

namespace B0194

open InvariantSubspace
open scoped Classical

universe u

variable {G ι : Type u} [Group G] [Fintype ι] (H : Subgroup G) [H.FiniteIndex]

theorem PPClosure.restrict {X : InvariantSubspace ι G} (hx : PPClosure X) :
    PPClosure (restrictedSpace H.subtype_injective X) := by
  let := H.fintypeQuotientOfFiniteIndex
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ H → G, ∀ x, ((c x : G) : G ⧸ H) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  let P : Finset (G ⧸ H) := Finset.univ
  have hp (x) : x ∈ P := Finset.mem_univ _
  let T := (cosetRestrict c hc P ι).comp (homExtend H.subtype_injective ι)
  have ht : CommutesWithRightTranslations T := by
    intro h y
    unfold T
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      homExtend_rightTranslate]
    exact cosetRestrict_translate c hc P h _
  have hf (j : ι) : (Function.support (T (lp.single 2 (j, 1) 1) : _ → ℂ)).Finite := by
    have hs : (Function.support (lp.single 2 (j, (1 : G)) (1 : ℂ) : ι × G → ℂ)).Finite := by
      refine (Set.finite_singleton (j, 1)).subset fun p h => ?_
      by_contra hn
      exact h (lp.single_apply_ne _ _ _ (show p ≠ (j, (1 : G)) from hn))
    unfold T
    rw [ContinuousLinearMap.comp_apply, homExtend, l2Extend_single]
    exact hs.preimage (cosetEmbedding_injective c hc P ι).injOn
  obtain ⟨M, hM⟩ := exists_convolution_of_finite_columns T ht hf
  have he : restrictedSpace H.subtype_injective X =
      comapInv (convolveCLM M) (convolveCLM_commutes M) (cosetSpace c hc P hp X) := by
    apply Subtype.ext
    ext x
    change homExtend H.subtype_injective ι x ∈ X.1 ↔ cosetExtend c hc P ι (convolveCLM M x) ∈ X.1
    rw [← hM]
    unfold T
    rw [ContinuousLinearMap.comp_apply, cosetExtend_cosetRestrict c hc P hp]
  rw [he]
  exact (hx.coset c hc P hp).comap M

theorem ppClosure_induced_finiteIndex (X : InvariantSubspace ι H) :
    PPClosure (induced H.subtype_injective X) ↔ PPClosure X := by
  refine ⟨fun hx => ?_, fun hx => hx.induce _⟩
  have he : restrictedSpace H.subtype_injective (induced H.subtype_injective X) = X := by
    apply Subtype.ext
    ext x
    change homExtend H.subtype_injective ι x ∈ (induced H.subtype_injective X).1 ↔ x ∈ X.1
    refine ⟨fun h => ?_, homExtend_mem_induced _ X⟩
    have h' := homRestrict_mem_of_mem_induced H.subtype_injective X h
    rwa [homRestrict_homExtend] at h'
  exact he ▸ hx.restrict H

end B0194
