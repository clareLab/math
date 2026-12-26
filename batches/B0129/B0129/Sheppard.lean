module

public import B0070.Interpolation.Borell
public import B0070.Robust.Complement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace
open B0070

variable {n : ℕ}

theorem eq_zero_of_stdGaussian_real_halfSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {b : ℝ} (h : (γ[n]).real (halfSpace u b) = 1 / 2) : b = 0 := by
  rw [stdGaussian_real_halfSpace hu] at h
  have : normalCdf b = normalCdf 0 := by rw [normalCdf_zero]; linarith
  exact strictMono_normalCdf.injective this

theorem noiseStability_one {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    noiseStability 1 A = (γ[n]).real A := by
  unfold noiseStability
  rw [ornsteinUhlenbeck_one]
  have : (fun x ↦ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * A.indicator 1 x) =
      A.indicator 1 := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [this, integral_indicator_one hA]

theorem ornsteinUhlenbeck_neg (τ : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck (-τ) g x = ornsteinUhlenbeck τ g (-x) := by
  unfold ornsteinUhlenbeck
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [neg_sq, neg_smul, smul_neg]

theorem integral_comp_neg_stdGaussian (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, F (-x) ∂γ[n] = ∫ x, F x ∂γ[n] := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) (γ[n]) (γ[n]) :=
    ⟨measurable_neg, stdGaussian_map_neg⟩
  exact hmp.integral_comp (MeasurableEquiv.neg _).measurableEmbedding F

theorem integral_bivariateNormalDensity_zero {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..a, bivariateNormalDensity r 0 = arcsin a / (2 * π) := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun r ↦ arcsin r / (2 * π)) (bivariateNormalDensity r 0) r := by
    intro r hr
    rw [uIcc_of_le ha.1] at hr
    have h1 : r ≠ -1 := by linarith [hr.1]
    have h2 : r ≠ 1 := by linarith [hr.2, ha.2]
    convert (hasDerivAt_arcsin h1 h2).div_const (2 * π) using 1
    simp only [bivariateNormalDensity]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_bivariateNormalDensity ⟨by linarith [ha.1], ha.2⟩ 0)]
  simp

theorem noiseStability_halfSpace_zero_of_nonneg {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    noiseStability σ (halfSpace u 0) = 1 / 4 + arcsin σ / (2 * π) := by
  rcases eq_or_lt_of_le hσ.2 with h1 | h1
  · rw [h1, noiseStability_one (measurableSet_halfSpace u 0), stdGaussian_real_halfSpace hu,
      normalCdf_zero, arcsin_one]
    field_simp
    ring
  have hq : normalQuantile (1 - 1 / 2) = 0 := by
    rw [show (1 - 1 / 2 : ℝ) = normalCdf 0 by rw [normalCdf_zero]; norm_num,
      normalQuantile_normalCdf]
  rw [noiseStability_halfSpace hu 0 ⟨hσ.1, h1⟩, normalCdf_zero,
    halfSpaceNoiseStability_of_mem (by norm_num : (1 - 1 / 2 : ℝ) ∈ Ioo 0 1), hq,
    bivariateNormalCdf, normalCdf_zero, integral_bivariateNormalDensity_zero ⟨hσ.1, h1⟩]
  norm_num

theorem noiseStability_neg_halfSpace_zero {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    noiseStability (-τ) (halfSpace u 0) =
      (γ[n]).real (halfSpace u 0) - noiseStability τ (halfSpace u 0) := by
  set H := halfSpace u 0
  have hH := measurableSet_halfSpace u 0
  have hg : LinearGrowth (ornsteinUhlenbeck τ (H.indicator 1)) :=
    linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hH)
      (abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩)
  have h1 : noiseStability (-τ) H =
      ∫ x, (halfSpace (-u) (-0)).indicator 1 x * ornsteinUhlenbeck τ (H.indicator 1) x ∂γ[n] := by
    unfold noiseStability
    simp_rw [ornsteinUhlenbeck_neg]
    rw [← integral_comp_neg_stdGaussian]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [neg_neg]
    congr 1
    by_cases hx : -x ∈ H
    · have : x ∈ halfSpace (-u) (-0) := by
        simpa [H, halfSpace, inner_neg_right, inner_neg_left] using hx
      rw [indicator_of_mem hx, indicator_of_mem this]
      rfl
    · have : x ∉ halfSpace (-u) (-0) := by
        simpa [H, halfSpace, inner_neg_right, inner_neg_left] using hx
      rw [indicator_of_notMem hx, indicator_of_notMem this]
  have h2 : (fun x ↦ (halfSpace (-u) (-0)).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
      ornsteinUhlenbeck τ (H.indicator 1) x) =ᵐ[γ[n]]
      fun x ↦ ornsteinUhlenbeck τ (H.indicator 1) x -
        H.indicator 1 x * ornsteinUhlenbeck τ (H.indicator 1) x := by
    filter_upwards [indicator_ae_eq_of_ae_eq_set (f := (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (halfSpace_neg_ae_eq_compl hu 0)] with x hx
    rw [hx, indicator_compl_eq_one_sub]
    ring
  rw [h1, integral_congr_ae h2, integral_sub hg.integrable
    ((linearGrowth_indicator hH).integrable_mul hg),
    integral_ornsteinUhlenbeck (linearGrowth_indicator hH) ⟨by linarith [hτ.1], hτ.2⟩,
    integral_indicator_one hH]
  rfl

theorem noiseStability_halfSpace_zero {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    noiseStability σ (halfSpace u 0) = 1 / 4 + arcsin σ / (2 * π) := by
  rcases lt_or_ge σ 0 with h | h
  · have hτ : -σ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hσ.1]⟩
    have := noiseStability_neg_halfSpace_zero hu hτ
    rw [neg_neg] at this
    rw [this, noiseStability_halfSpace_zero_of_nonneg hu hτ, stdGaussian_real_halfSpace hu,
      normalCdf_zero, arcsin_neg]
    ring
  · exact noiseStability_halfSpace_zero_of_nonneg hu ⟨h, hσ.2⟩

theorem half_sub_noiseStability_cos {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {θ : ℝ}
    (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    1 / 2 - noiseStability (cos θ) (halfSpace u 0) = θ / (2 * π) := by
  rw [noiseStability_halfSpace_zero hu ⟨neg_one_le_cos θ, cos_le_one θ⟩,
    arcsin_eq_pi_div_two_sub_arccos, arccos_cos h0 hπ]
  field_simp
  ring

end B0129
