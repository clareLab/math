module

public import B0197.Product.LayerSquare
public import B0197.Kernel.DyadicSum

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem layerComponent_zero (hk : 0 < k) (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ)) (x : Heis k) :
    layerComponent i p 0 x = 0 := by
  rw [← inner_layerField_eq_layerComponent hk, map_zero, zero_apply,
    inner_zero_left]

theorem layerComponent_add (hk : 0 < k) (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (b b' : Lp ℝ 2 (volume : Measure (Heis k))) (x : Heis k) :
    layerComponent i p (b + b') x = layerComponent i p b x + layerComponent i p b' x := by
  rw [← inner_layerField_eq_layerComponent hk, ← inner_layerField_eq_layerComponent hk,
    ← inner_layerField_eq_layerComponent hk, map_add, add_apply,
    inner_add_left]

theorem inner_gradientField_eq_sum (hk : 0 < k) (a : Test k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (x : Heis k) :
    inner ℝ (gradientField hk a x) (horizontalEquiv k p) =
      ∑ i ∈ a.support, layerComponent i p (a i) x := by
  show _ = a.sum fun i b => layerComponent i p b x
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [gradientField_zero, zero_apply, inner_zero_left,
      Finsupp.sum_zero_index]
  | add a b ha hb =>
    rw [show gradientField hk (a + b) = gradientField hk a + gradientField hk b from
      (gradientFieldLinear hk).map_add a b, add_apply, inner_add_left,
      ha, hb, Finsupp.sum_add_index' (fun i => layerComponent_zero hk i p x)
        (fun i b₁ b₂ => layerComponent_add hk i p b₁ b₂ x)]
  | single i b =>
    rw [Finsupp.sum_single_index (layerComponent_zero hk i p x)]
    exact inner_layerField_eq_layerComponent hk i b x p

def partialComponent (a : Test k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (j : ℤ) (x : Heis k) : ℝ :=
  ∑ i ∈ a.support with i ≤ j, layerComponent i p (a i) x

theorem contDiff_layerComponent_rescaled (hk : 0 < k) (i : ℤ) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (b : Lp ℝ 2 (volume : Measure (Heis k))) (r : ℝ) (ζ : Heis k) :
    ContDiff ℝ ∞ fun w => layerComponent i p b (rescaledPoint r ζ w) := by
  have h := contDiff_layerComponent_comp hk i p b (contDiff_rescaledCoord r ζ)
  simp only [rescaledCoord, Equiv.symm_apply_apply] at h
  exact h

theorem contDiff_partialComponent (hk : 0 < k) (a : Test k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (j : ℤ) (r : ℝ) (ζ : Heis k) :
    ContDiff ℝ ∞ fun w => partialComponent a p j (rescaledPoint r ζ w) :=
  ContDiff.sum fun i _ => contDiff_layerComponent_rescaled hk i p (a i) r ζ

theorem sqrt_pow_mul (r V : ℝ) (hr : 0 ≤ r) :
    √(r ^ (2 * k + 2) * V) = r ^ (k + 1) * √V := by
  rw [Real.sqrt_mul (pow_nonneg hr _), show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul',
    Real.sqrt_sq (pow_nonneg hr _)]

theorem norm_iteratedFDeriv_layer_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ℤ) (r : ℝ) (ζ : Heis k) (b : Lp ℝ 2 (volume : Measure (Heis k)))
      (w : CoordinateSpace k), 0 < r → r ≤ scale i → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun w => layerComponent i p b (rescaledPoint r ζ w)) w‖ ≤
        ((scale i)⁻¹ * r) ^ m * M * ‖b‖ := by
  obtain ⟨M, hM0, hM⟩ := norm_iteratedFDeriv_layerComponent_le hk p m
  have : Fact (0 < k) := ⟨hk⟩
  have hL := measurableSet_layerSupport hk
  have hLf : volume (layerSupport k) ≠ ⊤ := (isCompact_layerSupport hk).measure_lt_top.ne
  set V := volume.real (layerSupport k)
  refine ⟨M * √V, by positivity, fun i r ζ b w hr hri hw => (hM i r ζ b w hr hri hw).trans ?_⟩
  have hs := scale_pos i
  have h1 := integral_indicator_chart_mul_abs_le hs ζ hL hLf b
  rw [sqrt_pow_mul _ _ hs.le] at h1
  have h2 : (scale i)⁻¹ ^ (k + 1) *
      ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * |b z| ≤
      √V * ‖b‖ := by
    calc (scale i)⁻¹ ^ (k + 1) *
          ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * |b z| ≤
          (scale i)⁻¹ ^ (k + 1) * (scale i ^ (k + 1) * √V * ‖b‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = √V * ‖b‖ := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, one_mul]
  calc ((scale i)⁻¹ * r) ^ m * M * ((scale i)⁻¹ ^ (k + 1) *
        ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * |b z|) ≤
        ((scale i)⁻¹ * r) ^ m * M * (√V * ‖b‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((scale i)⁻¹ * r) ^ m * (M * √V) * ‖b‖ := by ring

theorem sum_scale_ratio_le (J : Finset ℤ) (j j' : ℤ) (hjj : j ≤ j') :
    ∑ i ∈ J with i ≤ j, (scale i)⁻¹ * scale j' ≤ 4 := by
  have hs := scale_pos j'
  have h1 : ∑ i ∈ J with i ≤ j, (scale i)⁻¹ ≤ ∑ i ∈ J with scale j' / 2 < scale i, (scale i)⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ?_
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have h2 : scale j' ≤ scale i := by
        rw [scale, scale]
        exact zpow_le_zpow_right₀ one_le_two (by linarith [hi.2])
      linarith
    · exact (inv_pos.2 (scale_pos i)).le
  have h3 := sum_inv_scale_le J (half_pos hs)
  rw [← Finset.sum_mul]
  calc (∑ i ∈ J with i ≤ j, (scale i)⁻¹) * scale j' ≤ 2 / (scale j' / 2) * scale j' :=
        mul_le_mul_of_nonneg_right (h1.trans h3) hs.le
    _ = 4 := by rw [div_div_eq_mul_div, div_mul_cancel₀ _ hs.ne']; norm_num

theorem norm_iteratedFDeriv_partialComponent_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Test k), (∀ i, ‖a i‖ ≤ 1) →
      ∀ (j j' : ℤ) (ζ : Heis k) (w : CoordinateSpace k), j ≤ j' → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun w => partialComponent a p j (rescaledPoint (scale j') ζ w)) w‖ ≤
        C := by
  obtain ⟨M, hM0, hM⟩ := norm_iteratedFDeriv_layer_le hk p m
  refine ⟨4 * M, by positivity, fun a ha j j' ζ w hjj hw => ?_⟩
  have hs := scale_pos j'
  simp only [partialComponent]
  rw [iteratedFDeriv_fun_sum_apply fun i _ =>
    ((contDiff_layerComponent_rescaled hk i p (a i) (scale j') ζ).contDiffAt
      ).of_le (natCast_le_infinity m)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ a.support with i ≤ j, ‖iteratedFDeriv ℝ m
        (fun w => layerComponent i p (a i) (rescaledPoint (scale j') ζ w)) w‖ ≤
        ∑ i ∈ a.support with i ≤ j, (scale i)⁻¹ * scale j' * M := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j' := (Finset.mem_filter.1 hi).2.trans hjj
        have hle : scale j' ≤ scale i := by
          rw [scale, scale]
          exact zpow_le_zpow_right₀ one_le_two (by linarith)
        have hc0 : 0 ≤ (scale i)⁻¹ * scale j' := by
          have := scale_pos i
          positivity
        have hc1 : (scale i)⁻¹ * scale j' ≤ 1 := by
          rw [inv_mul_le_iff₀ (scale_pos i), mul_one]
          exact hle
        refine (hM i (scale j') ζ (a i) w hs hle hw).trans ?_
        calc ((scale i)⁻¹ * scale j') ^ m * M * ‖a i‖ ≤ ((scale i)⁻¹ * scale j') * M * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_of_le_one hc0 hc1 (by omega)) hM0)
                (ha i) (norm_nonneg _) (mul_nonneg hc0 hM0)
          _ = (scale i)⁻¹ * scale j' * M := mul_one _
    _ = (∑ i ∈ a.support with i ≤ j, (scale i)⁻¹ * scale j') * M := by rw [Finset.sum_mul]
    _ ≤ 4 * M := mul_le_mul_of_nonneg_right (sum_scale_ratio_le _ j j' hjj) hM0

end

end B0197
