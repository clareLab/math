module

public import B0194.Rank.CenterSchur
public import B0194.Rank.TreeMinimum

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace Classical

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]

def centerDim (V : Submodule ℂ (L2 (ι × G))) : L2 G :=
  centerDimension V.topologicalClosure.starProjection

theorem centerDim_closure (V : Submodule ℂ (L2 (ι × G))) :
    centerDim V.topologicalClosure = centerDim V := by
  unfold centerDim
  exact congrArg centerDimension (ContinuousLinearMap.ext (starProjection_eq_of_eq
    (Submodule.isClosed_topologicalClosure V).submodule_topologicalClosure_eq))

theorem centerDim_sup {X Y : Submodule ℂ (L2 (ι × G))} (h : X ≤ Yᗮ) :
    centerDim (X ⊔ Y) = centerDim X + centerDim Y :=
  centerDimension_sup h

theorem centerDim_top :
    centerDim (⊤ : Submodule ℂ (L2 (ι × G))) =
      Fintype.card ι • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
  let T := ContinuousLinearMap.id ℂ (L2 (ι × G))
  have hr : T.range = ⊤ := eq_top_iff.mpr fun x _ => ⟨x, rfl⟩
  have hk : T.ker = ⊥ := eq_bot_iff.mpr fun _ h => h
  rw [← hr]
  exact centerDimension_injective T (fun _ _ => rfl) hk

theorem centerDim_orthogonal (V : Submodule ℂ (L2 (ι × G)))
    (hc : IsClosed (V : Set (L2 (ι × G)))) :
    centerDim Vᗮ + centerDim V =
      Fintype.card ι • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
  have : CompleteSpace V := hc.completeSpace_coe
  have ht : Vᗮ ⊔ V = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have h := Submodule.add_mem_sup (V.sub_starProjection_mem_orthogonal x)
      (V.starProjection_apply_mem x)
    rwa [sub_add_cancel] at h
  rw [← centerDim_sup le_rfl, ht, centerDim_top]

theorem centerDim_rank_nullity (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (ht : CommutesWithRightTranslations T) :
    centerDim T.range + centerDim T.ker =
      Fintype.card κ • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
  have he : centerDim T.range = centerDim T.kerᗮ := by
    unfold centerDim
    rw [centerDimension_range T ht]
    exact congrArg centerDimension (ContinuousLinearMap.ext (starProjection_eq_of_eq
      (Submodule.isClosed_orthogonal T.ker).submodule_topologicalClosure_eq.symm))
  rw [he, centerDim_orthogonal _ T.isClosed_ker]

theorem centerDim_restrict (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (ht : CommutesWithRightTranslations T) (D : Submodule ℂ (L2 (κ × G)))
    (hc : IsClosed (D : Set (L2 (κ × G)))) (hi : IsRightInvariant D) (hk : T.ker ≤ D) :
    centerDim T.range = Fintype.card κ • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) -
      centerDim D + centerDim (D.map T.toLinearMap) := by
  have : CompleteSpace D := hc.completeSpace_coe
  let S := T.comp D.starProjection
  have hs : CommutesWithRightTranslations S := ht.comp (starProjection_commutes _ hi)
  have hr : S.range = D.map T.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨D.starProjection x, D.starProjection_apply_mem x, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, congrArg T (Submodule.starProjection_eq_self_iff.mpr hx)⟩
  have he : S.ker = Dᗮ ⊔ T.ker := by
    apply le_antisymm
    · intro x hx
      have h := Submodule.add_mem_sup (D.sub_starProjection_mem_orthogonal x)
        (show D.starProjection x ∈ T.ker from hx)
      rwa [sub_add_cancel] at h
    · refine sup_le ?_ ?_
      · intro x hx
        change T (D.starProjection x) = 0
        rw [starProjection_eq_zero_of_mem_orthogonal _ hx, map_zero]
      · intro x hx
        change T (D.starProjection x) = 0
        rw [Submodule.starProjection_eq_self_iff.mpr (hk hx)]
        exact hx
  have h := centerDim_rank_nullity S hs
  rw [hr, he, centerDim_sup (Submodule.orthogonal_le hk),
    ← centerDim_rank_nullity T ht] at h
  rw [← centerDim_orthogonal D hc, add_sub_cancel_right]
  rw [← add_assoc, add_comm _ (centerDim Dᗮ)] at h
  exact (add_right_cancel h).symm

theorem centerRank_cut {ρ ε : Type*} [Fintype ρ] [Fintype ε] {T : TreeAction G}
    {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
    {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)} (h : IsIncidence T row loc edge M) :
    centerRank M = Fintype.card (κ ⊕ ε) • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) -
      centerDim (cutDomain T edge (convolveCLM M).ker) +
        centerDim (cutImage T edge (convolveCLM M)) := by
  rw [cutImage, centerDim_closure]
  exact centerDim_restrict _ (convolveCLM_commutes M) _ (isClosed_cutDomain _ _)
    (isRightInvariant_cutDomain _ h.isIncidenceOperator.invariant_ker) (le_cutDomain _ _)

end B0194
