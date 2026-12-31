module

public import B0197.Kernel.AuxiliaryField
public import B0197.Kernel.Invariance

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

theorem dilation_affine (j m : ℤ) (g x y : Heis k) :
    dilation (scale j)⁻¹ ((affineHomeomorph g (zpow_ne_zero m two_ne_zero) y)⁻¹ *
      affineHomeomorph g (zpow_ne_zero m two_ne_zero) x) =
        dilation (scale (j + m))⁻¹ (y⁻¹ * x) := by
  rw [affineHomeomorph_apply, affineHomeomorph_apply, dilation_inv_mul_dilation,
    dilation_dilation, inv_scale, inv_scale, ← zpow_add₀ two_ne_zero]

theorem norm_auxiliaryTransform_pushforward_sq (hk : 0 < k) (j m : ℤ) (g : Heis k)
    {Λ : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    {μ : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂μ) :
    ‖auxiliaryTransform hk j
        (pushforward (affineHomeomorph g (zpow_ne_zero m two_ne_zero)) Λ)‖ ^ 2 =
      ‖auxiliaryTransform hk (j + m) Λ‖ ^ 2 := by
  set τ := affineHomeomorph g (zpow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0))
  rw [norm_auxiliaryTransform_sq hk j (pushforward_representation τ hrep),
    norm_auxiliaryTransform_sq hk (j + m) hrep, integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.symm_apply_apply]
  rw [dilation_affine]

theorem auxiliaryEnergy_pushforward (hk : 0 < k) (J : Finset ℤ) (m : ℤ) (g : Heis k)
    {Λ : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    {μ : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂μ) :
    auxiliaryEnergy hk J (pushforward (affineHomeomorph g (zpow_ne_zero m two_ne_zero)) Λ) =
      auxiliaryEnergy hk (J.map (addRightEmbedding m)) Λ := by
  rw [auxiliaryEnergy, auxiliaryEnergy, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => norm_auxiliaryTransform_pushforward_sq hk j m g hrep

end

end B0197
