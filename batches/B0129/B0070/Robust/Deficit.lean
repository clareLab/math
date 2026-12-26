module

public import B0070.Interpolation.Borell
public import B0070.OrnsteinUhlenbeck.Bilinear
public import B0070.Normal.Increments

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal symmDiff

variable {n : ℕ}

theorem linearGrowth_of_abs_le {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) {C : ℝ}
    (h : ∀ x, |g x| ≤ C) : LinearGrowth g := by
  refine ⟨hg, C, fun x ↦ ?_⟩
  have h0 : 0 ≤ C := (abs_nonneg _).trans (h 0)
  have := norm_nonneg x
  nlinarith [h x]

theorem linearGrowth_abs_inner_sub (u : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    LinearGrowth (fun x ↦ |⟪u, x⟫ - b|) := by
  refine ⟨by fun_prop, ‖u‖ + |b|, fun x ↦ ?_⟩
  rw [abs_abs]
  have h1 := abs_sub (⟪u, x⟫) b
  have h2 := abs_real_inner_le_norm u x
  have := norm_nonneg u
  have := norm_nonneg x
  have := abs_nonneg b
  nlinarith

theorem noiseStability_le_halfSpaceNoiseStability {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    noiseStability σ B ≤
      halfSpaceNoiseStability σ ((γ[n]).real B) := by
  have hσI : σ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], hσ.2.le⟩
  have hle := noiseStability_le_measureReal hB hσI
  rcases (measureReal_nonneg : 0 ≤ (γ[n]).real B).lt_or_eq
    with h0 | h0
  · rcases (measureReal_le_one : (γ[n]).real B ≤ 1).lt_or_eq
      with h1 | h1
    · exact noiseStability_le_of_measure_mem_Ioo hB h0 h1 hσ
    · rw [h1, halfSpaceNoiseStability_of_one_le le_rfl]
      linarith
  · rw [← h0, halfSpaceNoiseStability_of_nonpos le_rfl]
    linarith

theorem integral_inner_mul_indicator {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪v, x⟫ * B.indicator 1 x ∂γ[n] =
      ⟪v, ∫ x in B, x ∂γ[n]⟫ := by
  rw [← integral_inner (𝕜 := ℝ) (f := fun x ↦ x) IsGaussian.integrable_id.integrableOn,
    ← integral_indicator hB]
  congr 1
  ext x
  by_cases hx : x ∈ B <;> simp [indicator, hx]

theorem indicator_sub_mul_sub_eq_abs (A : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) (b : ℝ) {g : ℝ → ℝ} (hg : Monotone g)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((halfSpace u b).indicator 1 x - A.indicator 1 x) * (g ⟪u, x⟫ - g b) =
      |(halfSpace u b).indicator 1 x - A.indicator 1 x| * |g ⟪u, x⟫ - g b| := by
  by_cases hH : b ≤ ⟪u, x⟫
  · have h1 : 0 ≤ g ⟪u, x⟫ - g b := sub_nonneg.2 (hg hH)
    have hx : x ∈ halfSpace u b := hH
    by_cases hA : x ∈ A <;> simp [hx, hA, abs_of_nonneg h1]
  · push Not at hH
    have h1 : g ⟪u, x⟫ - g b ≤ 0 := sub_nonpos.2 (hg hH.le)
    have hx : x ∉ halfSpace u b := fun h ↦ (not_le.2 hH) h
    by_cases hA : x ∈ A <;> simp [hx, hA, abs_of_nonpos h1]

theorem abs_indicator_sub_indicator (B C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    |C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - B.indicator 1 x| =
      (B ∆ C).indicator 1 x := by
  by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;>
    simp [hB, hC, Set.mem_symmDiff]

theorem abs_indicator_sub_indicator_le (B C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    |C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - B.indicator 1 x| ≤ 1 := by
  rw [abs_indicator_sub_indicator]
  by_cases h : x ∈ B ∆ C <;> simp [h]

theorem stdGaussian_real_inner_mem_Icc_le {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hbw : b * w ≤ 1) :
    (γ[n]).real {x | ⟪u, x⟫ ∈ Icc (b - w) (b + w)} ≤
      2 * exp 1 * w * phi b := by
  have h1 := stdGaussian_inner_preimage (E := EuclideanSpace ℝ (Fin n)) u
    (measurableSet_Icc (a := b - w) (b := b + w))
  simp only [hu, one_mul, ofPred_mem_eq] at h1
  rw [measureReal_def, h1, ← measureReal_def, gaussianReal_real_eq_setIntegral measurableSet_Icc]
  have hC : ∀ x ∈ Icc (b - w) (b + w), ‖phi x‖ ≤ exp 1 * phi b := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_pos (phi_pos x), phi_eq_mul_exp b x, mul_comm]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (phi_pos b).le
    have e : b ^ 2 - x ^ 2 = 2 * b * (b - x) - (b - x) ^ 2 := by ring
    have h2 : 2 * b * (b - x) ≤ 2 * b * w :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)
    nlinarith [sq_nonneg (b - x)]
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hC
  rw [Real.volume_real_Icc_of_le (by linarith), Real.norm_eq_abs] at h3
  have h4 := le_abs_self (∫ x in Icc (b - w) (b + w), phi x)
  nlinarith

theorem sq_integral_abs_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ} (hb : 0 ≤ b)
    (hd : ∫ x, |f x| ∂γ[n] ≤ 4 * phi b / (1 + b)) :
    (∫ x, |f x| ∂γ[n]) ^ 2 ≤
      22 * phi b * ∫ x, |f x| * min |⟪u, x⟫ - b| (8 * (1 + b))
        ∂γ[n] := by
  set d := ∫ x, |f x| ∂γ[n] with hd_def
  have hφ := phi_pos b
  have hd0 : 0 ≤ d := integral_nonneg fun _ ↦ abs_nonneg _
  set w := d / (11 * phi b) with hw_def
  have hw0 : 0 ≤ w := by positivity
  have hwd : 11 * phi b * w = d := by
    rw [hw_def]
    field_simp
  have hw1 : w * (1 + b) ≤ 4 / 11 := by
    have h1 : d * (1 + b) ≤ 4 * phi b := (le_div_iff₀ (by positivity)).1 hd
    have h2 : 11 * phi b * (w * (1 + b)) ≤ 11 * phi b * (4 / 11) := by
      rw [← mul_assoc, hwd]
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hwW : w ≤ 8 * (1 + b) := by nlinarith
  have hbw : b * w ≤ 1 := by nlinarith
  set S := {x : EuclideanSpace ℝ (Fin n) | ⟪u, x⟫ ∈ Icc (b - w) (b + w)} with hSdef
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by fun_prop)
  have hSγ := stdGaussian_real_inner_mem_Icc_le hu hb hw0 hbw
  rw [← hSdef] at hSγ
  have hpt : ∀ x, w * |f x| - w * S.indicator 1 x ≤
      |f x| * min |⟪u, x⟫ - b| (8 * (1 + b)) := by
    intro x
    have hm : 0 ≤ |f x| * min |⟪u, x⟫ - b| (8 * (1 + b)) :=
      mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by linarith))
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Pi.one_apply]
      have := hf1 x
      nlinarith
    · rw [indicator_of_notMem hx, mul_zero, sub_zero]
      have hx' : w < |⟪u, x⟫ - b| := by
        by_contra hc
        push Not at hc
        rw [abs_le] at hc
        exact hx ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have : w ≤ min |⟪u, x⟫ - b| (8 * (1 + b)) := le_min hx'.le hwW
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hfl : LinearGrowth (fun x ↦ |f x|) :=
    linearGrowth_of_abs_le (continuous_abs.measurable.comp hf)
      (fun x ↦ by rw [abs_abs]; exact hf1 x)
  have hml : LinearGrowth (fun x ↦ min |⟪u, x⟫ - b| (8 * (1 + b))) := by
    refine linearGrowth_of_abs_le (by fun_prop) (C := 8 * (1 + b)) fun x ↦ ?_
    rw [abs_of_nonneg (le_min (abs_nonneg _) (by linarith))]
    exact min_le_right _ _
  have i1 := (hfl.const_mul w).integrable
  have i2 := ((linearGrowth_indicator hS).const_mul w).integrable
  have i3 : Integrable (fun x ↦ w * |f x| - w * S.indicator 1 x)
      (γ[n]) := i1.sub i2
  have hI := integral_mono i3 (hfl.integrable_mul hml) hpt
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_indicator_one hS,
    ← hd_def] at hI
  have he : exp 1 ≤ 11 / 4 := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hS2 : (γ[n]).real S ≤ d / 2 := by
    have : 2 * exp 1 * w * phi b ≤ 2 * (11 / 4) * w * phi b := by
      have := mul_nonneg hw0 hφ.le
      nlinarith
    nlinarith
  have hwS : w * (γ[n]).real S ≤ w * (d / 2) :=
    mul_le_mul_of_nonneg_left hS2 hw0
  have h5 : w * d / 2 ≤ ∫ x, |f x| * min |⟪u, x⟫ - b| (8 * (1 + b))
      ∂γ[n] := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 22 * phi b)
  have h7 : 22 * phi b * (w * d / 2) = d ^ 2 := by
    rw [show 22 * phi b * (w * d / 2) = 11 * phi b * w * d by ring, hwd, sq]
  linarith

end B0070
