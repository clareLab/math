module

public import B0108.Cocycle.Ergodic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

open MeasureTheory Filter

namespace B0108

open B0039

variable {Γ Λ Ω : Type*} [Group Γ] [Group Λ] [MeasurableSpace Ω] {μ : Measure Ω}
  [MulAction Γ Ω] {α : Γ → Ω → Λ}

theorem cocycle_one_ae (hc : ∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) :
    ∀ᵐ x ∂μ, α 1 x = 1 := by
  filter_upwards [hc 1 1] with x hx
  rw [mul_one, one_smul] at hx
  exact mul_left_cancel (hx.symm.trans (mul_one _).symm)

theorem cocycle_inv_ae (hc : ∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x)
    (g : Γ) : ∀ᵐ x ∂μ, α g⁻¹ (g • x) = (α g x)⁻¹ := by
  filter_upwards [hc g⁻¹ g, cocycle_one_ae hc] with x hx h1
  rw [inv_mul_cancel, h1] at hx
  exact eq_inv_of_mul_eq_one_left hx.symm

variable [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ]

theorem integrable_cocycle_of_closure [IsFiniteMeasure μ] [MeasurableSpace Λ]
    [DiscreteMeasurableSpace Λ] (hα : ∀ g, Measurable (α g))
    (hc : ∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x) {ℓ : Λ → ℝ}
    (hℓ0 : ∀ u, 0 ≤ ℓ u) (hinv : ∀ u, ℓ u⁻¹ = ℓ u) (hmul : ∀ u v, ℓ (u * v) ≤ 2 * ℓ u + 2 * ℓ v)
    {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    (hint : ∀ s ∈ S, Integrable (fun x => ℓ (α s x)) μ) (g : Γ) :
    Integrable (fun x => ℓ (α g x)) μ := by
  have hm : ∀ g, AEStronglyMeasurable (fun x => ℓ (α g x)) μ := fun g =>
    ((Measurable.of_discrete (f := ℓ)).comp (hα g)).aestronglyMeasurable
  have hmem : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hmem using Subgroup.closure_induction with
  | mem s hs => exact hint s hs
  | one =>
    exact (integrable_const (ℓ 1)).congr ((cocycle_one_ae hc).mono fun x hx => by simp [hx])
  | mul g h _ _ ihg ihh =>
    have h1 : Integrable (fun x => ℓ (α g (h • x))) μ :=
      (measurePreserving_smul h μ).integrable_comp_of_integrable ihg
    refine Integrable.mono' ((h1.const_mul 2).add (ihh.const_mul 2)) (hm _) ?_
    filter_upwards [hc g h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hℓ0 _), hx]
    exact hmul _ _
  | inv g _ ihg =>
    have h1 : Integrable (fun x => ℓ (α g (g⁻¹ • x))) μ :=
      (measurePreserving_smul g⁻¹ μ).integrable_comp_of_integrable ihg
    refine h1.congr ?_
    filter_upwards [ae_comp_smul g⁻¹ (cocycle_inv_ae hc g)] with x hx
    rw [smul_inv_smul] at hx
    rw [hx, hinv]

end B0108
