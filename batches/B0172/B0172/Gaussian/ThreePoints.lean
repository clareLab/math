module

public import B0172.Gaussian.Partition

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem max_sub_min_three (a b c : ℝ) :
    max (max a b) c - min (min a b) c = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, min_def, abs_eq_max_neg]
  split_ifs <;> linarith

theorem abs_max_zero_le (a : ℝ) : |max a 0| ≤ |a| := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha]
  · rw [max_eq_right ha, abs_zero]
    exact abs_nonneg a

theorem abs_eq_max_add_max (a : ℝ) : |a| = max a 0 + max (-a) 0 := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, max_eq_left ha, max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos ha, max_eq_right ha, max_eq_left (by linarith)]
    ring

theorem integrable_max_inner_zero (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ max ⟪v, x⟫ 0) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  (integrable_inner_stdGaussian v).abs.mono' (by fun_prop)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_max_zero_le _)

theorem integral_max_inner_zero (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, max ⟪v, x⟫ 0 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = phi 0 * ‖v‖ := by
  rw [integral_comp_inner v (ψ := fun t ↦ max t 0)
    (continuous_id.max continuous_const).measurable.stronglyMeasurable, integral_gaussianReal_eq]
  calc ∫ t, phi t • max (‖v‖ * t) 0 = ∫ t, ‖v‖ * (max (t - 0) 0 * phi t) := by
        congr 1
        ext t
        have h : max (‖v‖ * t) 0 = ‖v‖ * max t 0 := by
          rw [mul_max_of_nonneg _ _ (norm_nonneg v), mul_zero]
        rw [smul_eq_mul, h, sub_zero]
        ring
    _ = phi 0 * ‖v‖ := by
        rw [integral_const_mul, integral_posPart_mul_phi]
        ring

theorem integral_abs_inner (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, |⟪v, x⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 2 * phi 0 * ‖v‖ := by
  have h : (fun x ↦ |⟪v, x⟫|) = fun x ↦ max ⟪v, x⟫ 0 + max ⟪-v, x⟫ 0 := by
    ext x
    rw [inner_neg_left, abs_eq_max_add_max]
  rw [h, integral_add (integrable_max_inner_zero v) (integrable_max_inner_zero (-v)),
    integral_max_inner_zero, integral_max_inner_zero, norm_neg]
  ring

theorem integral_comp_neg_stdGaussian {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    ∫ x, f (-x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  conv_rhs => rw [← stdGaussian_map_neg]
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem maxInner_three (w : Fin 3 → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    maxInner w x = max (max ⟪w 0, x⟫ ⟪w 1, x⟫) ⟪w 2, x⟫ := by
  refine le_antisymm (maxInner_le fun i ↦ ?_) ?_
  · fin_cases i <;> simp [le_max_iff]
  · exact max_le (max_le (inner_le_maxInner w x 0) (inner_le_maxInner w x 1))
      (inner_le_maxInner w x 2)

theorem maxInner_neg {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : maxInner w (-x) = maxInner (fun i ↦ -w i) x := by
  simp only [maxInner, inner_neg_right, inner_neg_left]

theorem maxInner_add_maxInner_neg (w : Fin 3 → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    maxInner w x + maxInner w (-x) =
      (|⟪w 0 - w 1, x⟫| + |⟪w 1 - w 2, x⟫| + |⟪w 2 - w 0, x⟫|) / 2 := by
  rw [maxInner_three, maxInner_three]
  simp only [inner_neg_right, inner_sub_left]
  rw [max_neg_neg, max_neg_neg]
  linarith [max_sub_min_three ⟪w 0, x⟫ ⟪w 1, x⟫ ⟪w 2, x⟫]

theorem integral_maxInner_three (w : Fin 3 → EuclideanSpace ℝ (Fin n)) :
    ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      phi 0 / 2 * (‖w 0 - w 1‖ + ‖w 1 - w 2‖ + ‖w 2 - w 0‖) := by
  have hneg := integral_comp_neg_stdGaussian (continuous_maxInner w)
  have hi1 := integrable_maxInner w
  have hi2 : Integrable (fun x ↦ maxInner w (-x)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simp_rw [maxInner_neg]
    exact integrable_maxInner _
  have hsum : ∫ x, (maxInner w x + maxInner w (-x)) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      phi 0 * (‖w 0 - w 1‖ + ‖w 1 - w 2‖ + ‖w 2 - w 0‖) := by
    simp_rw [maxInner_add_maxInner_neg]
    have ha : ∀ v : EuclideanSpace ℝ (Fin n),
        Integrable (fun x ↦ |⟪v, x⟫|) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      fun v ↦ (integrable_inner_stdGaussian v).abs
    rw [integral_div, integral_add ?_ (ha _), integral_add (ha _) (ha _),
      integral_abs_inner, integral_abs_inner, integral_abs_inner]
    · ring
    · exact (ha _).add (ha _)
  rw [integral_add hi1 hi2, hneg] at hsum
  linarith

end B0172
