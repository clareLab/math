module

public import B0197.Limits.GramSpace
public import B0197.Measure.Domination
public import B0197.Heis.MetricSpace

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped ZeroAtInfty CompactlySupported

noncomputable section

variable {l : ℕ} [Fact (0 < l)]

theorem volume_closedBall_ne_top (x : Heis l) (R : ℝ) : volume (closedBall x R) ≠ ⊤ :=
  (isCompact_closedBall x R).measure_lt_top.ne

omit [Fact (0 < l)] in
theorem setIntegral_abs_le_mul_norm (B : Set (Heis l)) (hB : volume B ≠ ⊤)
    (φ : C₀(Heis l, ℝ)) : ∫ g in B, |φ g| ≤ volume.real B * ‖φ‖ := by
  have := isFiniteMeasure_restrict.2 hB
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_const ‖φ‖) (Eventually.of_forall fun g => abs_apply_le_norm_zeroAtInfty φ g)).trans
    (le_of_eq ?_)
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]

theorem ae_abs_le_of_abs_integral_le {B : Set (Heis l)} (hB : volume B ≠ ⊤) {f : Heis l → ℝ}
    (hf : StronglyMeasurable f) {A : ℝ} (hA : ∀ g, |f g| ≤ A) {C : ℝ} (hC : 0 < C)
    (h : ∀ φ : C₀(Heis l, ℝ), |∫ g in B, f g * φ g| ≤ C * ∫ g in B, |φ g|) :
    ∀ᵐ g ∂(volume.restrict B), |f g| ≤ C := by
  have := isFiniteMeasure_restrict.2 hB
  have hmem : MemLp (fun g => C⁻¹ * f g) 2 (volume.restrict B) :=
    MemLp.of_bound (hf.const_mul C⁻¹).aestronglyMeasurable (C⁻¹ * A)
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hC)]
        exact mul_le_mul_of_nonneg_left (hA g) (inv_pos.2 hC).le)
  have hae := ae_norm_le_one_of_abs_integral_le (volume.restrict B) (hmem.toLp _) fun G => by
    have e : ∫ x, inner ℝ ((hmem.toLp _ : Lp ℝ 2 (volume.restrict B)) x) (G x)
        ∂(volume.restrict B) = C⁻¹ * ∫ g in B, f g * zeroAtInftyOfCompact G g := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply', conj_trivial, zeroAtInftyOfCompact_apply, mul_assoc]
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hC)]
    calc C⁻¹ * |∫ g in B, f g * zeroAtInftyOfCompact G g| ≤
          C⁻¹ * (C * ∫ g in B, |zeroAtInftyOfCompact G g|) :=
          mul_le_mul_of_nonneg_left (h _) (inv_pos.2 hC).le
      _ = ∫ x, ‖G x‖ ∂(volume.restrict B) := by
          rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
          rfl
  filter_upwards [hae, hmem.coeFn_toLp] with g hg hx
  rw [hx, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hC)] at hg
  have := mul_le_mul_of_nonneg_left hg hC.le
  rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul, mul_one] at this

omit [Fact (0 < l)] in
theorem norm_gramEmbedding_le (Γ : GramData l) {B : Set (Heis l)} {M : ℝ} (hM : 0 ≤ M)
    (hΓ : ∀ φ ψ : C₀(Heis l, ℝ), |Γ.form (tensorProduct φ ψ)| ≤
      M ^ 2 * ((∫ g in B, |φ g|) * ∫ g in B, |ψ g|)) (φ : C₀(Heis l, ℝ)) :
    ‖gramEmbedding Γ φ‖ ≤ M * ∫ g in B, |φ g| := by
  have h1 : ‖gramEmbedding Γ φ‖ ^ 2 ≤ (M * ∫ g in B, |φ g|) ^ 2 := by
    rw [norm_gramEmbedding_sq, mul_pow, sq (∫ g in B, |φ g|)]
    exact (le_abs_self _).trans (hΓ φ φ)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hM (integral_nonneg fun _ => abs_nonneg _)) two_ne_zero).1 h1

theorem exists_density_gram (Γ : GramData l) {R M : ℝ} (hM : 0 < M)
    (hΓ : ∀ φ ψ : C₀(Heis l, ℝ), |Γ.form (tensorProduct φ ψ)| ≤
      M ^ 2 * ((∫ g in closedBall 1 R, |φ g|) * ∫ g in closedBall 1 R, |ψ g|))
    (e : GramCompletion Γ) (he : 0 < ‖e‖) :
    ∃ ρ : Heis l → ℝ, StronglyMeasurable ρ ∧ (∀ g, |ρ g| ≤ M * ‖e‖) ∧
      ∀ φ : C₀(Heis l, ℝ), inner ℝ e (gramEmbedding Γ φ) = ∫ g in closedBall 1 R, ρ g * φ g := by
  set B := closedBall (1 : Heis l) R
  have hB := volume_closedBall_ne_top (1 : Heis l) R
  have := isFiniteMeasure_restrict.2 hB
  have hbd : ∀ φ : C₀(Heis l, ℝ), ‖((innerSL ℝ e).toLinearMap.comp (gramEmbedding Γ)) φ‖ ≤
      (M * ‖e‖) * ∫ g in B, |φ g| := fun φ => by
    show ‖inner ℝ e (gramEmbedding Γ φ)‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm M, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_gramEmbedding_le Γ hM.le hΓ φ) (norm_nonneg _)
  set Λ : StrongDual ℝ C₀(Heis l, ℝ) := LinearMap.mkContinuous
    ((innerSL ℝ e).toLinearMap.comp (gramEmbedding Γ)) ((M * ‖e‖) * volume.real B) fun φ =>
      (hbd φ).trans (by
        exact (mul_le_mul_of_nonneg_left (setIntegral_abs_le_mul_norm B hB φ)
          (mul_nonneg hM.le (norm_nonneg e))).trans_eq (by ring))
  obtain ⟨ρ, hρs, hρ1, hρ⟩ := exists_density_of_le_mul (volume.restrict B) Λ
    (mul_pos hM he) fun φ => by
      rw [← Real.norm_eq_abs]
      refine (hbd φ).trans (le_of_eq ?_)
      rfl
  refine ⟨ρ, hρs, fun g => (Real.norm_eq_abs (ρ g)).symm.trans_le (hρ1 g), fun φ => ?_⟩
  have h := hρ φ
  refine h.trans (integral_congr_ae (Eventually.of_forall fun g => ?_))
  show inner ℝ (ρ g) (φ g) = ρ g * φ g
  rw [RCLike.inner_apply', conj_trivial]

end

end B0197
