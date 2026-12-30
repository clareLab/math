module

public import B0194.Rank.ProjectedKernel

@[expose] public noncomputable section

namespace B0194

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

namespace CommutesWithRightTranslations

variable {G ι κ : Type*} [Group G]

theorem invariant_ker {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (ht : CommutesWithRightTranslations T) : IsRightInvariant T.ker := by
  intro g x hx
  change T (rightTranslate g x) = 0
  rw [ht, show T x = 0 from hx, map_zero]

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem ker_adjoint_of_dim_range {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (ht : CommutesWithRightTranslations T) (hr : Fintype.card ι ≤ vnDim T.range) :
    (T†).ker = ⊥ := by
  have he := vnDim_orthogonal (T†).ker
  rw [orthogonal_ker, adjoint_adjoint, vnDim_closure] at he
  exact eq_bot_of_vnDim_eq_zero _ (T†).isClosed_ker ht.adjoint.invariant_ker
    (le_antisymm (by linarith) (vnDim_nonneg _))

omit [Fintype κ] in
theorem ker_adjoint_of_ker {T : L2 (ι × G) →L[ℂ] L2 (ι × G)}
    (ht : CommutesWithRightTranslations T) (hk : T.ker = ⊥) : (T†).ker = ⊥ := by
  have hr := vnDim_range_add_vnDim_ker _ ht
  rw [hk, vnDim_bot, add_zero] at hr
  exact ht.ker_adjoint_of_dim_range hr.ge

theorem right_denominator {A : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    {S : L2 (ι × G) →L[ℂ] L2 (ι × G)}
    (ha : CommutesWithRightTranslations A) (hs : CommutesWithRightTranslations S)
    (hk : S.ker = ⊥) :
    ∃ (B : L2 (κ × G) →L[ℂ] L2 (ι × G)) (T : L2 (κ × G) →L[ℂ] L2 (κ × G)),
      CommutesWithRightTranslations B ∧ CommutesWithRightTranslations T ∧ T.ker = ⊥ ∧
        A ∘L T = S ∘L B := by
  let P := firstProjection κ ι G
  let Q := secondProjection κ ι G
  have hp : CommutesWithRightTranslations P := coordinateRestrict_commutes _ _
  have hq : CommutesWithRightTranslations Q := coordinateRestrict_commutes _ _
  let M := A ∘L P - S ∘L Q
  have hm : CommutesWithRightTranslations M := by
    intro g x
    simp only [M, sub_apply, comp_apply, hp g x, hq g x, ha g _, hs g _, map_sub]
  have hi : P.ker ⊓ M.ker = ⊥ := by
    apply bot_unique
    intro x hx
    have h1 : P x = 0 := hx.1
    have h2 : A (P x) - S (Q x) = 0 := hx.2
    rw [h1, map_zero, zero_sub, neg_eq_zero] at h2
    have h3 : Q x ∈ S.ker := h2
    rw [hk, Submodule.mem_bot] at h3
    rw [Submodule.mem_bot]
    refine lp.ext (funext fun p => ?_)
    obtain ⟨i | i, g⟩ := p
    · exact congrArg (fun y : L2 (κ × G) => (y : κ × G → ℂ) (i, g)) h1
    · exact congrArg (fun y : L2 (ι × G) => (y : ι × G → ℂ) (i, g)) h3
  have : CompleteSpace M.ker := M.isClosed_ker.completeSpace_coe
  let F := P ∘L M.ker.starProjection
  have hpr := starProjection_commutes M.ker hm.invariant_ker
  have hF : CommutesWithRightTranslations F := hp.comp hpr
  have hl : M.ker.map P.toLinearMap ≤ F.range := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ?_⟩
    change P (M.ker.starProjection x) = P x
    rw [Submodule.starProjection_eq_self_iff.mpr hx]
  have hd := vnDim_map_add_vnDim_ker_inf _ hp _ M.isClosed_ker hm.invariant_ker
  rw [hi, vnDim_bot, add_zero] at hd
  have hn := vnDim_range_add_vnDim_ker _ hm
  rw [Fintype.card_sum, Nat.cast_add] at hn
  have hb := vnDim_mono (show M.range ≤ ⊤ from le_top)
  rw [vnDim_top] at hb
  have hg : (F†).ker = ⊥ := hF.ker_adjoint_of_dim_range
    ((show (Fintype.card κ : ℝ) ≤ vnDim (M.ker.map P.toLinearMap) by linarith).trans
      (vnDim_mono hl))
  refine ⟨Q ∘L M.ker.starProjection ∘L F†, F ∘L F†, hq.comp (hpr.comp hF.adjoint),
    hF.comp hF.adjoint, ?_, ?_⟩
  · have hh := (F†).ker_adjoint_comp_self
    rwa [adjoint_adjoint, hg] at hh
  · apply ContinuousLinearMap.ext
    intro x
    exact sub_eq_zero.mp (show M (M.ker.starProjection ((F†) x)) = 0 from
      M.ker.starProjection_apply_mem _)

theorem left_denominator {A : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    {S : L2 (κ × G) →L[ℂ] L2 (κ × G)}
    (ha : CommutesWithRightTranslations A) (hs : CommutesWithRightTranslations S)
    (hk : S.ker = ⊥) :
    ∃ (B : L2 (κ × G) →L[ℂ] L2 (ι × G)) (T : L2 (ι × G) →L[ℂ] L2 (ι × G)),
      CommutesWithRightTranslations B ∧ CommutesWithRightTranslations T ∧ T.ker = ⊥ ∧
        T ∘L A = B ∘L S := by
  obtain ⟨B, T, hb, ht, hker, he⟩ :=
    ha.adjoint.right_denominator hs.adjoint (hs.ker_adjoint_of_ker hk)
  refine ⟨B†, T†, hb.adjoint, ht.adjoint, ht.ker_adjoint_of_ker hker, ?_⟩
  have hh := congrArg (fun X => ContinuousLinearMap.adjoint X) he
  simpa only [adjoint_comp, adjoint_adjoint] using hh

end CommutesWithRightTranslations

end B0194
