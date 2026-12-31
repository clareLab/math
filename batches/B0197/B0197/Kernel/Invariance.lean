module

public import B0197.Kernel.Energy
public import B0197.Kernel.DyadicSum
public import Mathlib.Topology.ContinuousMap.CocompactMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

def affineHomeomorph (g : Heis k) {c : ℝ} (hc : c ≠ 0) : Heis k ≃ₜ Heis k where
  toFun x := dilation c (g * x)
  invFun y := g⁻¹ * dilation c⁻¹ y
  left_inv x := by
    simp only [dilation_dilation, inv_mul_cancel₀ hc, dilation_one_left, inv_mul_cancel_left]
  right_inv y := by
    simp only [mul_inv_cancel_left, dilation_dilation, mul_inv_cancel₀ hc, dilation_one_left]
  continuous_toFun := (continuous_dilation c).comp (continuous_mul_left_heis g)
  continuous_invFun := (continuous_mul_left_heis g⁻¹).comp (continuous_dilation c⁻¹)

theorem affineHomeomorph_apply (g : Heis k) {c : ℝ} (hc : c ≠ 0) (x : Heis k) :
    affineHomeomorph g hc x = dilation c (g * x) := rfl

theorem norm_zeroAtInfty_apply_le (G : HorizontalFields k) (x : Heis k) : ‖G x‖ ≤ ‖G‖ :=
  (G.toBCF.norm_coe_le_norm x).trans_eq ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

def pullback (τ : Heis k ≃ₜ Heis k) : HorizontalFields k →L[ℝ] HorizontalFields k :=
  LinearMap.mkContinuous
    { toFun := fun G => G.comp τ.toCocompactMap
      map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl } 1 fun G => by
    rw [one_mul]
    exact norm_zeroAtInfty_le (norm_nonneg G) fun x => norm_zeroAtInfty_apply_le G (τ x)

theorem pullback_apply (τ : Heis k ≃ₜ Heis k) (G : HorizontalFields k) (x : Heis k) :
    pullback τ G x = G (τ x) := rfl

def pushforward (τ : Heis k ≃ₜ Heis k) (Λ : StrongDual ℝ (HorizontalFields k)) :
    StrongDual ℝ (HorizontalFields k) :=
  Λ.comp (pullback τ)

theorem pushforward_apply (τ : Heis k ≃ₜ Heis k) (Λ : StrongDual ℝ (HorizontalFields k))
    (G : HorizontalFields k) : pushforward τ Λ G = Λ (pullback τ G) := rfl

theorem norm_pushforward_le (τ : Heis k ≃ₜ Heis k) (Λ : StrongDual ℝ (HorizontalFields k)) :
    ‖pushforward τ Λ‖ ≤ ‖Λ‖ := by
  refine (Λ.opNorm_comp_le _).trans ?_
  have h : ‖pullback τ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  nlinarith [norm_nonneg Λ, norm_nonneg (pullback τ)]

theorem pushforward_representation (τ : Heis k ≃ₜ Heis k) {Λ : StrongDual ℝ (HorizontalFields k)}
    {σ : Heis k → HorizontalSpace k} {m : Measure (Heis k)}
    (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m)
    (G : HorizontalFields k) : pushforward τ Λ G =
      ∫ y, inner ℝ (σ (τ.symm y)) (G y) ∂(Measure.map τ.toMeasurableEquiv m) := by
  rw [pushforward_apply, hrep, integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.symm_apply_apply, pullback_apply]

theorem dilation_inv_mul_dilation (g x y : Heis k) (c : ℝ) :
    (dilation c (g * y))⁻¹ * dilation c (g * x) = dilation c (y⁻¹ * x) := by
  rw [← dilation_inv, ← dilation_mul]
  congr 1
  group

theorem layerKernel_affine (j m : ℤ) (g x y : Heis k) (e e' : HorizontalSpace k) :
    layerKernel j (affineHomeomorph g (zpow_ne_zero m two_ne_zero) y)
      (affineHomeomorph g (zpow_ne_zero m two_ne_zero) x) e e' = layerKernel (j + m) y x e e' := by
  rw [layerKernel, layerKernel, affineHomeomorph_apply, affineHomeomorph_apply,
    dilation_inv_mul_dilation, dilation_dilation, inv_scale, inv_scale, ← zpow_add₀ two_ne_zero]

theorem norm_layerTransform_pushforward_sq (hk : 0 < k) (j m : ℤ) (g : Heis k)
    {Λ : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    {μ : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂μ) :
    ‖layerTransform hk j (pushforward (affineHomeomorph g (zpow_ne_zero m two_ne_zero)) Λ)‖ ^ 2 =
      ‖layerTransform hk (j + m) Λ‖ ^ 2 := by
  set τ := affineHomeomorph g (zpow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0))
  rw [norm_layerTransform_sq hk j _ (pushforward_representation τ hrep),
    norm_layerTransform_sq hk (j + m) Λ hrep, integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.symm_apply_apply]
  exact layerKernel_affine j m g x y (σ y) (σ x)

theorem layerEnergy_pushforward (hk : 0 < k) (J : Finset ℤ) (m : ℤ) (g : Heis k)
    {Λ : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    {μ : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂μ) :
    layerEnergy hk J (pushforward (affineHomeomorph g (zpow_ne_zero m two_ne_zero)) Λ) =
      layerEnergy hk (J.map (addRightEmbedding m)) Λ := by
  rw [layerEnergy, layerEnergy, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ => norm_layerTransform_pushforward_sq hk j m g hrep

end

end B0197
