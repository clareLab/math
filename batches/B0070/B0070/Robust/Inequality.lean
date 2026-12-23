module

public import B0070.Robust.SmallCorrelation
public import B0070.Interpolation.Comparison

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal symmDiff

variable {n : ℕ}

theorem noiseStability_sub_ge_of_small {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hAx : ∫ x in A, x ∂γ[n] = t • u) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : (γ[n]).real (halfSpace u b) =
      (γ[n]).real A) {r : ℝ} (hr : 0 < r)
    (hrs : r ≤ (2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) :
    (∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x
        ∂γ[n]) / 2 ≤
        noiseStability r (halfSpace u b) - noiseStability r A ∧
      127 / 256 * r * phi b * ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| *
          min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] ≤
        noiseStability r (halfSpace u b) - noiseStability r A := by
  have hr1 : r < 1 := by
    have : (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹ ≤ (2 ^ 12)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by nlinarith)) (by positivity)
    linarith
  have hsub := noiseStability_sub_noiseStability hA (measurableSet_halfSpace u b)
    (ρ := r) ⟨by linarith, hr1.le⟩
  have hsmall := integral_mul_ornsteinUhlenbeck_le_of_small hA hu ht hAx hb0 hb hr hrs
  have hη := integral_abs_mul_abs_normalCdf_ge
    ((linearGrowth_indicator (measurableSet_halfSpace u b)).sub (linearGrowth_indicator hA)).1
    (abs_indicator_sub_indicator_le A (halfSpace u b)) u hb0 hr hrs
  rw [← integral_indicator_sub_mul_ornsteinUhlenbeck hA hu hb hr.le hr1] at hη
  constructor <;> linarith

theorem robust_borell_of_le_half {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hA0 : 0 < (γ[n]).real A)
    (hAh : (γ[n]).real A ≤ 1 / 2)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hAx : ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) =
      (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 20)⁻¹ * min ((γ[n]).real A)
        (1 - (γ[n]).real A) * (1 + |b|)⁻¹ * (1 - ρ) *
        ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x
          ∂γ[n] ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A ∧
      noiseStability ρ (halfSpace u b) - noiseStability ρ A ≤
        2 * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x
          ∂γ[n] ∧
      (2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + |b|) ^ 2)⁻¹ *
          (γ[n]).real (A ∆ halfSpace u b) ^ 2 ≤
        noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  have hH := measurableSet_halfSpace u b
  have hp : 1 - normalCdf b = (γ[n]).real A := by
    rw [← hb, stdGaussian_real_halfSpace hu]
  have hb0 : 0 ≤ b := by
    by_contra h
    push Not at h
    have := strictMono_normalCdf h
    rw [normalCdf_zero] at this
    linarith
  rw [abs_of_nonneg hb0, min_eq_left (by linarith)]
  have lf := (linearGrowth_indicator hH).sub (linearGrowth_indicator hA)
  have hf1 := abs_indicator_sub_indicator_le A (halfSpace u b)
  have hsub := noiseStability_sub_noiseStability hA hH (ρ := ρ) ⟨by linarith, hρ1.le⟩
  have hχ := integral_mul_ornsteinUhlenbeck_nonneg lf ⟨hρ0.le, hρ1.le⟩
  have hηe := integral_indicator_sub_mul_ornsteinUhlenbeck hA hu hb hρ0.le hρ1
  have hηle := integral_abs_mul_abs_normalCdf_le lf.1 hf1 u hb0 hρ0.le hρ1
  rw [← hηe] at hηle
  have hη0 : 0 ≤ ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x
      ∂γ[n] := by
    rw [hηe]
    exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hd : ∫ x, |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| ∂γ[n] =
      (γ[n]).real (A ∆ halfSpace u b) := by
    simp_rw [abs_indicator_sub_indicator]
    exact integral_indicator_one (hA.symmDiff hH)
  have hφ := phi_pos b
  have hmills := normalCdf_neg_le_mills b hb0
  have hs : 0 < 1 + b := by linarith
  have hd2 : (γ[n]).real (A ∆ halfSpace u b) ≤
      4 * phi b / (1 + b) := by
    have hsd : A ∆ halfSpace u b ⊆ A ∪ halfSpace u b := symmDiff_subset_union
    have h1 := (measureReal_mono hsd
      (measure_ne_top (γ[n]) _)).trans
      (measureReal_union_le A (halfSpace u b))
    rw [hb, ← hp] at h1
    have : 4 * phi b / (1 + b) = 2 * (2 * phi b / (1 + b)) := by ring
    linarith
  rw [← hd] at hd2
  have hd22 := sq_integral_abs_le lf.1 hf1 hu hb0 hd2
  rw [hd] at hd22
  generalize hDd : ∫ x, |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| * min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] = D at hd22 hηle
  have hD0 : 0 ≤ D := by
    rw [← hDd]
    exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by linarith))
  generalize hηd : ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
      ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] = η at hsub hη0 hηle ⊢
  generalize hΔd : noiseStability ρ (halfSpace u b) - noiseStability ρ A = Δ at hsub ⊢
  generalize (γ[n]).real (A ∆ halfSpace u b) = d at hd22 ⊢
  generalize (γ[n]).real A = p at hp hA0 hAh ⊢
  have hΔ2 : Δ ≤ 2 * η := by linarith
  suffices h : (2 ^ 20)⁻¹ * p * (1 + b)⁻¹ * (1 - ρ) * η ≤ Δ ∧
      (2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2 ≤ Δ from ⟨h.1, hΔ2, h.2⟩
  have hφD : 0 ≤ phi b * D := mul_nonneg hφ.le hD0
  rcases le_or_gt ρ ((2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) with hsm | hlg
  · have hS := noiseStability_sub_ge_of_small hA hu ht hAx hb0 hb hρ0 hsm
    rw [hηd, hΔd, hDd] at hS
    constructor
    · have h1 : (1 + b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ (1 + b)⁻¹ := inv_nonneg.2 hs.le
      have e1 : p * (1 + b)⁻¹ ≤ 1 := by
        calc p * (1 + b)⁻¹ ≤ 1 * 1 := mul_le_mul (by linarith) h1 h2 zero_le_one
          _ = 1 := by ring
      have e2 : p * (1 + b)⁻¹ * (1 - ρ) ≤ 1 := by
        calc p * (1 + b)⁻¹ * (1 - ρ) ≤ 1 * 1 :=
            mul_le_mul e1 (by linarith) (by linarith) zero_le_one
          _ = 1 := by ring
      have e3 : 0 ≤ p * (1 + b)⁻¹ * (1 - ρ) :=
        mul_nonneg (mul_nonneg hA0.le h2) (by linarith)
      have e4 := mul_le_mul_of_nonneg_right e2 hη0
      have e5 := mul_nonneg e3 hη0
      have e6 : (2 ^ 20)⁻¹ * p * (1 + b)⁻¹ * (1 - ρ) * η =
          (2 ^ 20)⁻¹ * (p * (1 + b)⁻¹ * (1 - ρ) * η) := by ring
      rw [e6]
      linarith [hS.1]
    · have hq1 : √(1 - ρ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have hq0 : 0 ≤ √(1 - ρ) := Real.sqrt_nonneg _
      have hm0 : 0 ≤ min ρ ((1 + b) ^ 2)⁻¹ := le_min hρ0.le (by positivity)
      have e3 : √(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ ≤ ρ := by
        calc √(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ ≤ 1 * ρ :=
            mul_le_mul hq1 (min_le_left _ _) hm0 zero_le_one
          _ = ρ := one_mul ρ
      have e4 := mul_le_mul_of_nonneg_right e3 (sq_nonneg d)
      have e5 := mul_le_mul_of_nonneg_left hd22 hρ0.le
      have e6 : (2 ^ 20)⁻¹ * √(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2 =
          (2 ^ 20)⁻¹ * (√(1 - ρ) * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2) := by ring
      rw [e6]
      have e7 : 0 ≤ ρ * (phi b * D) := mul_nonneg hρ0.le hφD
      nlinarith [hS.2]
  · have hr₀ : 0 < (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹ := by positivity
    have hS := noiseStability_sub_ge_of_small hA hu ht hAx hb0 hb hr₀ le_rfl
    rw [hDd] at hS
    have hcmp := noiseStability_deficit_le hA hu hb hr₀.le hlg.le hρ1
    rw [hΔd] at hcmp
    have hΔ0 : 0 ≤ Δ := by
      have := borell_noise_stability hA hu hb ⟨hρ0.le, hρ1⟩
      linarith
    have hsq2 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsqr : √(1 - (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹) ≤ 1 := Real.sqrt_le_one.2 (by
      have : 0 ≤ (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹ := hr₀.le
      linarith)
    have hc1 : √2 * √(1 - (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹) ≤ 3 / 2 := by
      calc √2 * √(1 - (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹) ≤ 3 / 2 * 1 :=
          mul_le_mul hsq2 hsqr (Real.sqrt_nonneg _) (by norm_num)
        _ = 3 / 2 := by ring
    have hc2 := mul_le_mul_of_nonneg_right hc1 hΔ0
    have hq0 : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
    have hq2 : √(1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
    generalize √(1 - ρ) = q at hcmp hq0 hq2 hηle ⊢
    have hA1 := mul_le_mul_of_nonneg_left hS.2 hq0.le
    have hs2 : 0 ≤ ((1 + b) ^ 2)⁻¹ := by positivity
    have hZ : 0 ≤ q * ((1 + b) ^ 2)⁻¹ * (phi b * D) := mul_nonneg (mul_nonneg hq0.le hs2) hφD
    have hΔZ : 2 / 3 * (127 / 256) * (2 ^ 12)⁻¹ * (q * ((1 + b) ^ 2)⁻¹ * (phi b * D)) ≤ Δ := by
      have e : q * (127 / 256 * ((2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) * phi b * D) =
          127 / 256 * (2 ^ 12)⁻¹ * (q * ((1 + b) ^ 2)⁻¹ * (phi b * D)) := by ring
      rw [e] at hA1
      linarith
    constructor
    · have hqη : q * η ≤ D := by
        have := (le_div_iff₀ hq0).1 hηle
        linarith
      have hps : p * (1 + b)⁻¹ ≤ 2 * phi b * ((1 + b) ^ 2)⁻¹ := by
        rw [← hp]
        have h1 := mul_le_mul_of_nonneg_right hmills (inv_nonneg.2 hs.le)
        have h2 : 2 * phi b / (1 + b) * (1 + b)⁻¹ = 2 * phi b * ((1 + b) ^ 2)⁻¹ := by
          field_simp
        linarith
      have hqqη : 0 ≤ q * (q * η) := mul_nonneg hq0.le (mul_nonneg hq0.le hη0)
      have m1 := mul_le_mul_of_nonneg_right hps hqqη
      have m2 : 2 * phi b * ((1 + b) ^ 2)⁻¹ * (q * (q * η)) ≤
          2 * phi b * ((1 + b) ^ 2)⁻¹ * (q * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqη hq0.le)
          (mul_nonneg (mul_nonneg zero_le_two hφ.le) hs2)
      have e : (2 ^ 20)⁻¹ * p * (1 + b)⁻¹ * (1 - ρ) * η =
          (2 ^ 20)⁻¹ * (p * (1 + b)⁻¹ * (q * (q * η))) := by
        rw [← hq2]
        ring
      have e2 : 2 * phi b * ((1 + b) ^ 2)⁻¹ * (q * D) =
          2 * (q * ((1 + b) ^ 2)⁻¹ * (phi b * D)) := by ring
      rw [e]
      linarith
    · have hm : min ρ ((1 + b) ^ 2)⁻¹ ≤ ((1 + b) ^ 2)⁻¹ := min_le_right _ _
      have hm0 : 0 ≤ min ρ ((1 + b) ^ 2)⁻¹ := le_min hρ0.le hs2
      have m1 : q * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2 ≤ q * ((1 + b) ^ 2)⁻¹ * d ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hq0.le) (sq_nonneg d)
      have m2 : q * ((1 + b) ^ 2)⁻¹ * d ^ 2 ≤ q * ((1 + b) ^ 2)⁻¹ * (22 * phi b * D) :=
        mul_le_mul_of_nonneg_left hd22 (mul_nonneg hq0.le hs2)
      have e : (2 ^ 20)⁻¹ * q * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2 =
          (2 ^ 20)⁻¹ * (q * min ρ ((1 + b) ^ 2)⁻¹ * d ^ 2) := by ring
      have e2 : q * ((1 + b) ^ 2)⁻¹ * (22 * phi b * D) =
          22 * (q * ((1 + b) ^ 2)⁻¹ * (phi b * D)) := by ring
      rw [e]
      linarith

end B0070
