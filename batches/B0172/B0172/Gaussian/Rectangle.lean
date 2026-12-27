module

public import B0172.Gaussian.SmallBall

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem volume_rectangle (a₀ b₀ a₁ b₁ : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal (b₁ - a₁) := by
  have hS : {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} =
      WithLp.ofLp ⁻¹' (Set.pi univ fun i : Fin 2 ↦ Icc (![a₀, a₁] i) (![b₀, b₁] i)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hS, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi,
    Fin.prod_univ_two]
  simp [Real.volume_Icc]

theorem measurableSet_rectangle (a₀ b₀ a₁ b₁ : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} := by
  have h0 : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 := by fun_prop
  have h1 : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 := by fun_prop
  exact (h0 measurableSet_Icc).inter (h1 measurableSet_Icc)

theorem measureReal_rectangle_ge {a₀ b₀ a₁ b₁ M : ℝ} (h₀ : a₀ ≤ b₀) (_h₁ : a₁ ≤ b₁)
    (hM : ∀ y : EuclideanSpace ℝ (Fin 2), y 0 ∈ Icc a₀ b₀ → y 1 ∈ Icc a₁ b₁ → ‖y‖ ^ 2 ≤ M) :
    (2 * π)⁻¹ * exp (-M / 2) * ((b₀ - a₀) * (b₁ - a₁)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        {y | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} := by
  have hSm := measurableSet_rectangle a₀ b₀ a₁ b₁
  have h2 : (√(2 * π)) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hd : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁},
      (2 * π)⁻¹ * exp (-M / 2) ≤ gaussianDensity 2 y := by
    intro y hy
    have := hM y hy.1 hy.2
    unfold gaussianDensity
    rw [h2]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by positivity)
  have hle : ENNReal.ofReal ((2 * π)⁻¹ * exp (-M / 2)) *
      volume {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} ≤
        stdGaussian (EuclideanSpace ℝ (Fin 2)) {y | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ hSm, ← setLIntegral_const]
    exact setLIntegral_mono continuous_gaussianDensity.measurable.ennreal_ofReal
      fun y hy ↦ ENNReal.ofReal_le_ofReal (hd y hy)
  rw [volume_rectangle, ← ENNReal.ofReal_mul (sub_nonneg.2 h₀),
    ← ENNReal.ofReal_mul (by positivity)] at hle
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hle

theorem measureReal_orthonormal_rectangle_ge {e f : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) {a₀ b₀ a₁ b₁ M : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (hM : ∀ y₀ y₁ : ℝ, y₀ ∈ Icc a₀ b₀ → y₁ ∈ Icc a₁ b₁ → y₀ ^ 2 + y₁ ^ 2 ≤ M) :
    (2 * π)⁻¹ * exp (-M / 2) * ((b₀ - a₀) * (b₁ - a₁)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {g | ⟪e, g⟫ ∈ Icc a₀ b₀ ∧ ⟪f, g⟫ ∈ Icc a₁ b₁} := by
  set P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![e, f] i))
  have hP0 : ∀ x, P x 0 = ⟪e, x⟫ := fun x ↦ rfl
  have hP1 : ∀ x, P x 1 = ⟪f, x⟫ := fun x ↦ rfl
  have hset : {g : EuclideanSpace ℝ (Fin n) | ⟪e, g⟫ ∈ Icc a₀ b₀ ∧ ⟪f, g⟫ ∈ Icc a₁ b₁} =
      P ⁻¹' {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, hP0, hP1]
  have hmap := map_stdGaussian_orthonormal_two he hf hef
  rw [hset, measureReal_def, ← Measure.map_apply P.continuous.measurable
    (measurableSet_rectangle a₀ b₀ a₁ b₁), hmap, ← measureReal_def]
  refine measureReal_rectangle_ge h₀ h₁ fun y hy0 hy1 ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact hM _ _ hy0 hy1

end B0172
