module

public import B0194.Rank.Blocks

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct

variable {ι G : Type*} [Group G]

theorem orthogonal_invariant {Y : Submodule ℂ (L2 (ι × G))}
    (hY : ∀ (h : G) (v : L2 (ι × G)), v ∈ Y → rightTranslate h v ∈ Y) :
    ∀ (h : G) (v : L2 (ι × G)), v ∈ Yᗮ → rightTranslate h v ∈ Yᗮ := by
  intro h v hv
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [inner_eq_zero_symm, inner_rightTranslate_left, inner_eq_zero_symm]
  exact Submodule.inner_right_of_mem_orthogonal (hY h⁻¹ y hy) hv

omit [Group G] in
theorem starProjection_eq_zero_of_mem_orthogonal (X : Submodule ℂ (L2 (ι × G)))
    [X.HasOrthogonalProjection] {u : L2 (ι × G)} (hu : u ∈ Xᗮ) : X.starProjection u = 0 :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero X.zero_mem fun w hw => by
    rw [sub_zero]
    exact Submodule.inner_left_of_mem_orthogonal hw hu

theorem vnDim_sup_add_vnDim_inf [Fintype ι] (X Y : Submodule ℂ (L2 (ι × G)))
    [X.HasOrthogonalProjection] [Y.HasOrthogonalProjection]
    (hX : ∀ (h : G) (v : L2 (ι × G)), v ∈ X → rightTranslate h v ∈ X)
    (hY : ∀ (h : G) (v : L2 (ι × G)), v ∈ Y → rightTranslate h v ∈ Y) :
    vnDim (X ⊔ Y) + vnDim (X ⊓ Y) = vnDim X + vnDim Y := by
  let T : L2 (ι × G) →L[ℂ] L2 (ι × G) := Yᗮ.starProjection.comp X.starProjection
  have hT : CommutesWithRightTranslations T :=
    (starProjection_commutes Yᗮ (orthogonal_invariant hY)).comp (starProjection_commutes X hX)
  have hker : T.ker = Xᗮ ⊔ (X ⊓ Y) := by
    apply le_antisymm
    · intro u hu
      have h0 : Yᗮ.starProjection (X.starProjection u) = 0 := hu
      have h1 : X.starProjection u ∈ Y := by
        rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at h0
        exact Submodule.starProjection_eq_self_iff.1 h0.symm
      exact Submodule.mem_sup.2 ⟨u - X.starProjection u, X.sub_starProjection_mem_orthogonal u,
        X.starProjection u, ⟨X.starProjection_apply_mem u, h1⟩, sub_add_cancel _ _⟩
    · refine sup_le (fun u hu => ?_) (fun u hu => ?_)
      · show Yᗮ.starProjection (X.starProjection u) = 0
        rw [starProjection_eq_zero_of_mem_orthogonal X hu, map_zero]
      · show Yᗮ.starProjection (X.starProjection u) = 0
        rw [Submodule.starProjection_eq_self_iff.2 hu.1, Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.2 hu.2, sub_self]
  have hrange : T.range ⊔ Y = X ⊔ Y := by
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨u, rfl⟩
      show Yᗮ.starProjection (X.starProjection u) ∈ X ⊔ Y
      rw [Submodule.starProjection_orthogonal_val]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (X.starProjection_apply_mem u))
        (Submodule.mem_sup_right (Y.starProjection_apply_mem _))
    · refine sup_le (fun x hx => ?_) le_sup_right
      have hx' : T x = Yᗮ.starProjection x := by
        show Yᗮ.starProjection (X.starProjection x) = _
        rw [Submodule.starProjection_eq_self_iff.2 hx]
      have h1 := Submodule.add_mem_sup (S := T.range) (T := Y) ⟨x, hx'⟩
        (Y.starProjection_apply_mem x)
      rwa [add_comm, Y.starProjection_add_starProjection_orthogonal] at h1
  have hTY : T.range ≤ Yᗮ := by
    rintro _ ⟨u, rfl⟩
    exact Yᗮ.starProjection_apply_mem _
  have h1 : vnDim (X ⊔ Y) = vnDim T.range + vnDim Y := by
    rw [← hrange]
    exact vnDim_sup hTY
  have h2 : vnDim T.ker = vnDim Xᗮ + vnDim (X ⊓ Y) := by
    rw [hker]
    exact vnDim_sup (Submodule.orthogonal_le inf_le_left)
  have h3 := vnDim_orthogonal X
  have h4 := vnDim_range_add_vnDim_ker T hT
  linarith

end B0194
