module

public import B0189.Bounds
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0189

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem inner_map_starProjection_le_sq {U V W : Submodule ℂ E} (ho : U ⟂ V)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2)
    (h : ∀ y ∈ V, ‖y - W.starProjection y‖ ≤ b * ‖y‖)
    (h' : ∀ x ∈ U, ‖x - W.starProjection x‖ ≤ b * ‖x‖) :
    ∀ x ∈ U.map W.starProjection.toLinearMap, ∀ y ∈ V.map W.starProjection.toLinearMap,
      ‖⟪x, y⟫_ℂ‖ ≤ 4 * b ^ 2 * ‖x‖ * ‖y‖ := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change ‖⟪W.starProjection x, W.starProjection y⟫_ℂ‖ ≤
    4 * b ^ 2 * ‖W.starProjection x‖ * ‖W.starProjection y‖
  have hx' : ‖x‖ ≤ 2 * ‖W.starProjection x‖ := by
    nlinarith [norm_sub_norm_le x (W.starProjection x), h' x hx, norm_nonneg x]
  have hy' : ‖y‖ ≤ 2 * ‖W.starProjection y‖ := by
    nlinarith [norm_sub_norm_le y (W.starProjection y), h y hy, norm_nonneg y]
  have he := Submodule.starProjection_inner_eq_zero x _ (W.starProjection_apply_mem y)
  rw [inner_sub_left, sub_eq_zero] at he
  have hz : ⟪W.starProjection x, y - W.starProjection y⟫_ℂ = 0 := by
    rw [← inner_eq_zero_symm]
    exact Submodule.starProjection_inner_eq_zero y _ (W.starProjection_apply_mem x)
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (x - W.starProjection x) (y - W.starProjection y)
  rw [inner_sub_left, hz, sub_zero, inner_sub_right, ho.inner_eq hx hy, zero_sub, norm_neg, he]
    at h1
  refine h1.trans ?_
  calc
    _ ≤ b * (2 * ‖W.starProjection x‖) * (b * (2 * ‖W.starProjection y‖)) :=
      mul_le_mul ((h' x hx).trans (by gcongr)) ((h y hy).trans (by gcongr))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end B0189
