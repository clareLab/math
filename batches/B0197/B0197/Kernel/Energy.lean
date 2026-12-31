module

public import B0197.Kernel.DerivativeKernel

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

def layerKernel (j : ℤ) (x y : Heis k) (e e' : HorizontalSpace k) : ℝ :=
  derivKernel (dilation (scale j)⁻¹ (x⁻¹ * y)) ((horizontalEquiv k).symm e)
    ((horizontalEquiv k).symm e')

theorem inner_layerVector_eq_layerKernel (j : ℤ) (x y : Heis k) (e e' : HorizontalSpace k) :
    inner ℝ (layerVector j x e) (layerVector j y e') = layerKernel j x y e e' :=
  inner_layerVector j x y e e'

theorem inner_layerVector_layerTransform (hk : 0 < k) (j : ℤ)
    (Λ : StrongDual ℝ (HorizontalFields k)) {σ : Heis k → HorizontalSpace k}
    {m : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m)
    (x : Heis k) (e : HorizontalSpace k) :
    inner ℝ (layerVector j x e) (layerTransform hk j Λ) =
      ∫ y, layerKernel j y x (σ y) e ∂m := by
  rw [real_inner_comm, inner_layerTransform, hrep]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show inner ℝ (σ y) (layerField hk j (layerVector j x e) y) = _
  rw [real_inner_comm, inner_layerField, inner_layerVector_eq_layerKernel]

theorem norm_layerTransform_sq (hk : 0 < k) (j : ℤ) (Λ : StrongDual ℝ (HorizontalFields k))
    {σ : Heis k → HorizontalSpace k} {m : Measure (Heis k)}
    (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m) :
    ‖layerTransform hk j Λ‖ ^ 2 = ∫ x, ∫ y, layerKernel j y x (σ y) (σ x) ∂m ∂m := by
  rw [← real_inner_self_eq_norm_sq, inner_layerTransform, hrep]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show inner ℝ (σ x) (layerField hk j (layerTransform hk j Λ) x) = _
  rw [real_inner_comm, inner_layerField, inner_layerVector_layerTransform hk j Λ hrep]

theorem layerKernel_eq_zero (hk : 0 < k) {j : ℤ} {x y : Heis k}
    (h : scale j / 4 ≤ heisDist x y) (e e' : HorizontalSpace k) : layerKernel j x y e e' = 0 := by
  have hr := scale_pos j
  refine derivKernel_eq_zero hk ?_ _ _
  rw [← dilation_one (scale j)⁻¹, heisDist_dilation hk (inv_pos.2 hr), ← heisDist_eq_one_left,
    le_inv_mul_iff₀ hr]
  linarith

theorem layerKernel_self (j : ℤ) (x : Heis k) (e e' : HorizontalSpace k) :
    layerKernel j x x e e' = derivKernel 1 ((horizontalEquiv k).symm e)
      ((horizontalEquiv k).symm e') := by
  rw [layerKernel, inv_mul_cancel, dilation_one]

end

end B0197
