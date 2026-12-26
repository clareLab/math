module

public import B0129.GaussianPlane
public import B0129.DeficitUpperBound
public import B0070.Robust.Complement
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace
open B0070

theorem noiseStability_le_of_subset {n : ℕ} {B C : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B ⊆ C) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    noiseStability ρ B ≤ noiseStability ρ C := by
  unfold noiseStability
  have hle : ∀ y, B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y ≤ C.indicator 1 y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, indicator_of_mem (hBC hy)]
    · rw [indicator_of_notMem hy]
      by_cases hy' : y ∈ C <;> simp [hy']
  have lB := linearGrowth_indicator hB
  have lC := linearGrowth_indicator hC
  refine integral_mono (lB.integrable_mul (linearGrowth_ornsteinUhlenbeck lB hρ))
    (lC.integrable_mul (linearGrowth_ornsteinUhlenbeck lC hρ)) fun x ↦ ?_
  have h1 := (ornsteinUhlenbeck_indicator_mem_Icc hB ρ x).1
  have h2 := ornsteinUhlenbeck_mono lB lC hle ρ x
  have h3 : (0 : ℝ) ≤ C.indicator 1 x := by by_cases hx : x ∈ C <;> simp [hx]
  exact mul_le_mul (hle x) h2 h1 h3

theorem halfSpaceNoiseStability_sub_le {ρ q₁ q₂ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (h0 : 0 < q₁)
    (h12 : q₁ < q₂) (h1 : q₂ < 1) :
    halfSpaceNoiseStability ρ q₂ - halfSpaceNoiseStability ρ q₁ ≤
      (q₂ - q₁) * (2 * normalCdf (√(1 - ρ ^ 2) / (1 + ρ) * normalQuantile q₂)) := by
  have hd : ∀ q ∈ Icc q₁ q₂, HasDerivAt (halfSpaceNoiseStability ρ)
      (2 * normalCdf (√(1 - ρ ^ 2) / (1 + ρ) * normalQuantile q)) q := fun q hq ↦
    hasDerivAt_halfSpaceNoiseStability_right hρ ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (halfSpaceNoiseStability ρ)
    (fun q ↦ 2 * normalCdf (√(1 - ρ ^ 2) / (1 + ρ) * normalQuantile q)) h12
    (fun q hq ↦ (hd q hq).continuousAt.continuousWithinAt)
    (fun q hq ↦ hd q (Ioo_subset_Icc_self hq))
  have hc : 0 ≤ √(1 - ρ ^ 2) / (1 + ρ) := div_nonneg (Real.sqrt_nonneg _) (by linarith [hρ.1])
  have hmono : normalQuantile ξ ≤ normalQuantile q₂ :=
    (strictMonoOn_normalQuantile ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨by linarith, h1⟩
      hξ.2).le
  have hle : 2 * normalCdf (√(1 - ρ ^ 2) / (1 + ρ) * normalQuantile ξ) ≤
      2 * normalCdf (√(1 - ρ ^ 2) / (1 + ρ) * normalQuantile q₂) := by
    have := strictMono_normalCdf.monotone (mul_le_mul_of_nonneg_left hmono hc)
    linarith
  rw [eq_div_iff (by linarith : q₂ - q₁ ≠ 0)] at hξeq
  have := mul_le_mul_of_nonneg_left hle (sub_nonneg.2 h12.le)
  linarith

theorem exp_five_quarters_le : exp (5 / 4) ≤ 3.54 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := exp_quarter_le
  have e : exp (5 / 4) = exp 1 * exp (1 / 4) := by rw [← exp_add]; norm_num
  rw [e]
  have h3 : 0 < exp (1 / 4) := exp_pos _
  nlinarith

theorem phi_two_ge : 1 / (2.51 * 7.39) ≤ phi 2 := by
  have h1 := Real.exp_one_lt_d9
  have hp := Real.pi_lt_d2
  have he : exp 2 ≤ 7.39 := by
    have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [e]
    have := exp_pos 1
    nlinarith
  have hs : √(2 * π) ≤ 2.51 := by
    rw [show (2.51 : ℝ) = √(2.51 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs0 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have he0 : 0 < exp 2 := exp_pos _
  have e2 : phi 2 = 1 / (√(2 * π) * exp 2) := by
    unfold phi
    rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, exp_neg]
    field_simp
  rw [e2]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hs he he0.le (by norm_num))

theorem nine_halves_le : 9 / 2 ≤ 1024 * exp (-5 / 8) ^ 2 * (1 - normalCdf 2) := by
  have hm := phi_le_mills 2 (by norm_num)
  have hφ := phi_two_ge
  have hE : exp (-5 / 8) ^ 2 = 1 / exp (5 / 4) := by
    rw [sq, ← exp_add, show (-5 / 8 : ℝ) + -5 / 8 = -(5 / 4) by norm_num, exp_neg, one_div]
  have hE2 : 1 / 3.54 ≤ 1 / exp (5 / 4) :=
    one_div_le_one_div_of_le (exp_pos _) exp_five_quarters_le
  rw [hE]
  have hF : 1 / (2.51 * 7.39) / 3 ≤ 1 - normalCdf 2 := by linarith
  have h0 : (0 : ℝ) ≤ 1 / (2.51 * 7.39) / 3 := by norm_num
  calc (9 / 2 : ℝ) ≤ 1024 * (1 / 3.54) * (1 / (2.51 * 7.39) / 3) := by norm_num
    _ ≤ 1024 * (1 / exp (5 / 4)) * (1 - normalCdf 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hE2 (by norm_num)) hF h0
        have := exp_pos (5 / 4 : ℝ)
        positivity

theorem phi_ge_mul_exp {x y : ℝ} (h : -5 / 8 ≤ (x ^ 2 - y ^ 2) / 2) :
    phi x * exp (-5 / 8) ≤ phi y := by
  rw [phi_eq_mul_exp x y]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h) (phi_pos x).le

theorem half_le_exp_neg_half : 1 / 2 ≤ exp (-1 / 2) := by
  have h1 := Real.exp_one_lt_d9
  have e : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
  have h2 : exp (1 / 2) ≤ 2 := by nlinarith [exp_pos (1 / 2 : ℝ)]
  have h3 : exp (-1 / 2) = (exp (1 / 2))⁻¹ := by
    rw [← exp_neg]
    norm_num
  rw [h3]
  calc (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    _ ≤ (exp (1 / 2))⁻¹ := inv_anti₀ (exp_pos _) h2

theorem integral_ge_of_slab {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    {b ρ b₁ b₂ δ : ℝ} (hmeas : (γ[2]).real (halfSpace u b) = (γ[2]).real A) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hb12 : b₁ ≤ b₂) (hδ : 0 < δ)
    (hR : ∀ x : EuclideanSpace ℝ (Fin 2), b₁ ≤ x 0 → x 0 < b₂ → x 1 < -2 →
      x ∈ A ∧ ⟪u, x⟫ ≤ b - δ) :
    (normalCdf ((ρ * b - b) / √(1 - ρ ^ 2)) - normalCdf ((ρ * (b - δ) - b) / √(1 - ρ ^ 2))) *
        ((normalCdf b₂ - normalCdf b₁) * normalCdf (-2)) ≤
      ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[2] := by
  rw [integral_indicator_sub_mul_ornsteinUhlenbeck hA hu hmeas hρ0.le hρ1]
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set s := √(1 - ρ ^ 2)
  set D := normalCdf ((ρ * b - b) / s) - normalCdf ((ρ * (b - δ) - b) / s) with hD_def
  have hmono : ∀ y, y ≤ b - δ → normalCdf ((ρ * y - b) / s) ≤ normalCdf ((ρ * (b - δ) - b) / s) :=
    fun y hy ↦ strictMono_normalCdf.monotone
      (div_le_div_of_nonneg_right (by nlinarith) hs.le)
  have hD0 : 0 ≤ D := by
    rw [hD_def]
    have h := strictMono_normalCdf.monotone
      (div_le_div_of_nonneg_right (show ρ * (b - δ) - b ≤ ρ * b - b by nlinarith) hs.le)
    linarith
  have mI := measurable_indicator_Ici
  set g : ℝ → ℝ := fun t ↦ (Ici b₁).indicator 1 t - (Ici b₂).indicator 1 t with hg_def
  set k : ℝ → ℝ := fun t ↦ 1 - (Ici (-2 : ℝ)).indicator 1 t with hk_def
  have hgm : Measurable g := (mI b₁).sub (mI b₂)
  have hkm : Measurable k := measurable_const.sub (mI (-2))
  have hg01 : ∀ t, g t = if b₁ ≤ t ∧ t < b₂ then 1 else 0 := by
    intro t
    simp only [hg_def, Set.indicator_apply, mem_Ici, Pi.one_apply]
    by_cases h1 : b₁ ≤ t
    · by_cases h2 : b₂ ≤ t <;> simp [h1, h2]
    · have h2 : ¬ b₂ ≤ t := fun h ↦ h1 (hb12.trans h)
      simp [h1, h2]
  have hk01 : ∀ t, k t = if t < -2 then 1 else 0 := by
    intro t
    simp only [hk_def, Set.indicator_apply, mem_Ici, Pi.one_apply]
    by_cases h1 : -2 ≤ t <;> simp [h1]
  have hlow : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ D * (g (x 0) * k (x 1)) := by
    intro x
    rw [hg01, hk01]
    refine mul_nonneg hD0 (mul_nonneg ?_ ?_) <;> split_ifs <;> norm_num
  have hhigh := (linearGrowth_abs_indicator_sub A (halfSpace u b) hA
    (measurableSet_halfSpace u b)).integrable_mul
    (linearGrowth_abs_normalCdf_affine_sub u ρ b s)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2), D * (g (x 0) * k (x 1)) ≤
      |(halfSpace u b).indicator 1 x - A.indicator 1 x| *
        |normalCdf ((ρ * ⟪u, x⟫ - b) / s) - normalCdf ((ρ * b - b) / s)| := by
    intro x
    rw [hg01, hk01]
    by_cases h : b₁ ≤ x 0 ∧ x 0 < b₂
    · by_cases h' : x 1 < -2
      · rw [ite_eq_left h, ite_eq_left h', mul_one, mul_one]
        obtain ⟨hxA, hxu⟩ := hR x h.1 h.2 h'
        have hxH : x ∉ halfSpace u b := fun hx ↦ by
          have : b ≤ ⟪u, x⟫ := hx
          linarith
        rw [indicator_of_notMem hxH, indicator_of_mem hxA, Pi.one_apply, zero_sub, abs_neg,
          abs_one, one_mul, abs_sub_comm]
        have := hmono _ hxu
        rw [hD_def]
        exact le_trans (by linarith) (le_abs_self _)
      · rw [ite_eq_right h', mul_zero, mul_zero]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    · rw [ite_eq_right h, zero_mul, mul_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine le_trans (le_of_eq ?_) (integral_mono_of_nonneg (ae_of_all _ hlow) hhigh
    (ae_of_all _ hpt))
  rw [integral_const_mul, integral_mul_coord_two hgm hkm, hg_def, hk_def]
  have i1 := integrable_indicator_Ici_gaussianReal b₁
  have i2 := integrable_indicator_Ici_gaussianReal b₂
  have i3 := integrable_indicator_Ici_gaussianReal (-2)
  rw [integral_sub i1 i2, integral_sub (integrable_const 1) i3,
    integral_indicator_Ici_gaussianReal, integral_indicator_Ici_gaussianReal,
    integral_indicator_Ici_gaussianReal, show ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 by simp]
  ring

theorem exists_two_halfSpace_offsets {b : ℝ} (hb8 : 8 ≤ b) :
    ∃ b' t : ℝ, b < b' ∧ b' ≤ b + 1 / (4 * b) ∧ b ≤ t ∧
      1 - normalCdf b' = (1 - normalCdf b) - (1 - normalCdf b) / b ∧
      1 - normalCdf b' * normalCdf t = 1 - normalCdf b ∧
      phi b' * normalCdf t ≤ (1 + b) * (1 - normalCdf b) ∧
      1 - normalCdf b ≤ normalCdf b' * phi t := by
  have hb0 : 0 < b := by linarith
  obtain ⟨a, ha_def⟩ : ∃ a, a = 1 - normalCdf b := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; linarith [normalCdf_lt_one b]
  have ha1 : a < 1 := by rw [ha_def]; linarith [normalCdf_pos b]
  have hMb : a ≤ phi b / b := by rw [ha_def]; exact one_sub_normalCdf_le_phi_div hb0
  have hφb := phi_pos b
  have ha8 : a * 8 ≤ phi b := by
    have := (le_div_iff₀ hb0).1 hMb
    nlinarith
  obtain ⟨ε, hε_def⟩ : ∃ ε, ε = a / b := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε_def]; positivity
  have hεa : ε * b = a := by rw [hε_def]; field_simp
  have hεlt : 2 * ε ≤ a := by nlinarith
  have hq1 : normalCdf b + ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [normalCdf_pos b], by rw [ha_def] at hεlt; linarith⟩
  obtain ⟨b', hb'_def⟩ : ∃ b', b' = normalQuantile (normalCdf b + ε) := ⟨_, rfl⟩
  have hb' : normalCdf b' = normalCdf b + ε := by
    rw [hb'_def]
    exact normalCdf_normalQuantile hq1
  have hbb' : b < b' := strictMono_normalCdf.lt_iff_lt.1 (by rw [hb']; linarith)
  have hk : (0 : ℝ) < 1 / (4 * b) := by positivity
  have hb'1 : b' ≤ b + 1 / (4 * b) := by
    by_contra hcon
    have hlt : normalCdf (b + 1 / (4 * b)) < normalCdf b' :=
      strictMono_normalCdf (not_le.1 hcon)
    have hmvt := phi_mul_sub_le_normalCdf_sub (R := b + 1 / (4 * b)) (x := b)
      (y := b + 1 / (4 * b)) (by linarith) (by linarith) le_rfl
    rw [show b + 1 / (4 * b) - b = 1 / (4 * b) by ring] at hmvt
    have hφ : phi b * (1 / 2) ≤ phi (b + 1 / (4 * b)) := by
      rw [phi_eq_mul_exp b (b + 1 / (4 * b))]
      refine mul_le_mul_of_nonneg_left (half_le_exp_neg_half.trans (exp_le_exp.2 ?_)) hφb.le
      have e : (b + 1 / (4 * b)) ^ 2 = b ^ 2 + 1 / 2 + 1 / (16 * b ^ 2) := by
        field_simp
        ring
      have : 1 / (16 * b ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rw [e]
      linarith
    have h3 : phi (b + 1 / (4 * b)) * (1 / (4 * b)) < ε := by linarith
    have h4 := mul_lt_mul_of_pos_right h3 hb0
    have h5 : phi (b + 1 / (4 * b)) * (1 / (4 * b)) * b = phi (b + 1 / (4 * b)) / 4 := by
      field_simp
    rw [h5, hεa] at h4
    linarith
  have hΦb' : 1 / 2 ≤ normalCdf b' := by
    rw [← normalCdf_zero]
    exact strictMono_normalCdf.monotone (by linarith)
  have h2ε : ε / normalCdf b' ≤ 2 * ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hq2 : 1 - ε / normalCdf b' ∈ Ioo (0 : ℝ) 1 := by
    have h1 : 0 < ε / normalCdf b' := div_pos hε0 (by linarith)
    constructor <;> linarith
  obtain ⟨t, ht_def⟩ : ∃ t, t = normalQuantile (1 - ε / normalCdf b') := ⟨_, rfl⟩
  have ht : normalCdf t = 1 - ε / normalCdf b' := by
    rw [ht_def]
    exact normalCdf_normalQuantile hq2
  have hbt : b ≤ t := by
    refine strictMono_normalCdf.le_iff_le.1 ?_
    rw [ht]
    rw [ha_def] at hεlt
    linarith
  have ht0 : 0 < t := by linarith
  refine ⟨b', t, hbb', hb'1, hbt, ?_, ?_, ?_, ?_⟩
  · rw [hb', hε_def, ha_def]
    ring
  · have hne : normalCdf b' ≠ 0 := by linarith
    have e : normalCdf b' * (1 - ε / normalCdf b') = normalCdf b' - ε := by
      field_simp
    rw [ht, e, hb']
    ring
  · have h1 : phi b' ≤ phi b := phi_le_phi hb0.le hbb'.le
    have h2 := phi_le_mills b hb0.le
    have h3 : phi b' * normalCdf t ≤ phi b' :=
      mul_le_of_le_one_right (phi_pos _).le (normalCdf_le_one _)
    linarith
  · have h1 := one_sub_normalCdf_le_phi_div ht0
    rw [ht, sub_sub_cancel, le_div_iff₀ ht0] at h1
    have h2 : normalCdf b' * (ε / normalCdf b' * t) = ε * t := by
      have : normalCdf b' ≠ 0 := by linarith
      field_simp
    have h3 : normalCdf b' * (ε / normalCdf b' * t) ≤ normalCdf b' * phi t :=
      mul_le_mul_of_nonneg_left h1 (normalCdf_pos _).le
    rw [← ha_def]
    nlinarith [mul_le_mul_of_nonneg_left hbt hε0.le]

theorem exists_unit_direction_two {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ (u : EuclideanSpace ℝ (Fin 2)) (N : ℝ), ‖u‖ = 1 ∧ 0 < N ∧ m₁ ≤ N ∧
      N • u = m₁ • EuclideanSpace.single 0 (1 : ℝ) + m₂ • EuclideanSpace.single 1 (1 : ℝ) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), N * ⟪u, x⟫ = m₁ * x 0 + m₂ * x 1 := by
  set v : EuclideanSpace ℝ (Fin 2) :=
    m₁ • EuclideanSpace.single 0 (1 : ℝ) + m₂ • EuclideanSpace.single 1 (1 : ℝ) with hv_def
  have hN2 : ‖v‖ ^ 2 = m₁ ^ 2 + m₂ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv_def]
    simp
  obtain ⟨N, hN_def⟩ : ∃ N, N = ‖v‖ := ⟨_, rfl⟩
  rw [← hN_def] at hN2
  have hN0' : 0 ≤ N := by rw [hN_def]; exact norm_nonneg _
  have hN0 : 0 < N := by
    by_contra h
    have : N = 0 := le_antisymm (not_lt.1 h) hN0'
    rw [this] at hN2
    nlinarith
  have hNm₁ : m₁ ≤ N := by nlinarith
  refine ⟨N⁻¹ • v, N, ?_, hN0, hNm₁, ?_, fun x ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN0, ← hN_def,
      inv_mul_cancel₀ hN0.ne']
  · rw [smul_smul, mul_inv_cancel₀ hN0.ne', one_smul]
  · rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul, hv_def,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_single_one,
      inner_single_one]

theorem slab_lower_bound {ρ b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb8 : 8 ≤ b)
    (hbs : 2 ≤ b * √(1 - ρ ^ 2)) :
    ρ / (b * √(1 - ρ ^ 2)) * (phi (b * (√(1 - ρ ^ 2) / (1 + ρ))) * exp (-5 / 8)) *
        (phi b * exp (-5 / 8) * (1 / (4 * b))) * (1 - normalCdf 2) ≤
      (normalCdf ((ρ * b - b) / √(1 - ρ ^ 2)) -
          normalCdf ((ρ * (b - 1 / b) - b) / √(1 - ρ ^ 2))) *
        ((normalCdf (b + 1 / (2 * b)) - normalCdf (b + 1 / (4 * b))) * normalCdf (-2)) := by
  have hb0 : 0 < b := by linarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  obtain ⟨s, hs_def⟩ : ∃ s, s = √(1 - ρ ^ 2) := ⟨_, rfl⟩
  rw [← hs_def] at hbs ⊢
  have hs : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.2 h1ρ
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := by rw [hs_def]; exact Real.sq_sqrt h1ρ.le
  obtain ⟨c, hc_def⟩ : ∃ c, c = s / (1 + ρ) := ⟨_, rfl⟩
  rw [← hc_def]
  have hc : 0 < c := by rw [hc_def]; exact div_pos hs (by linarith)
  have hc2 : c = (1 - ρ) / s := by
    rw [hc_def, div_eq_div_iff (by linarith) hs.ne']
    linear_combination hs2
  have hz : (ρ * b - b) / s = -(b * c) := by
    rw [hc2]
    ring
  obtain ⟨w, hw_def⟩ : ∃ w, w = ρ / (b * s) := ⟨_, rfl⟩
  rw [← hw_def]
  have hw0 : 0 < w := by rw [hw_def]; positivity
  have hzw : (ρ * (b - 1 / b) - b) / s = -(b * c) - w := by
    rw [← hz, hw_def]
    ring
  rw [hz, hzw, normalCdf_neg 2]
  have hbcw : b * c * w = ρ / (1 + ρ) := by
    rw [hc_def, hw_def]
    field_simp
  have hw2 : w ≤ 1 / 2 := by
    rw [hw_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hk : (0 : ℝ) < 1 / (4 * b) := by positivity
  have hD1 := phi_mul_sub_le_normalCdf_sub (R := b * c + w) (x := -(b * c) - w)
    (y := -(b * c)) (by linarith) (by linarith) (by nlinarith)
  rw [show -(b * c) - (-(b * c) - w) = w by ring] at hD1
  have hD2 : phi (b * c) * exp (-5 / 8) ≤ phi (b * c + w) := by
    refine phi_ge_mul_exp ?_
    have : ρ / (1 + ρ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  have hk2 : 0 < 1 / (2 * b) := by positivity
  have e4 : 1 / (4 * b) = 1 / (2 * b) / 2 := by ring
  have hS1 := phi_mul_sub_le_normalCdf_sub (R := b + 1 / (2 * b)) (x := b + 1 / (4 * b))
    (y := b + 1 / (2 * b)) (by linarith) (by linarith) le_rfl
  rw [show b + 1 / (2 * b) - (b + 1 / (4 * b)) = 1 / (4 * b) by ring] at hS1
  have hS2 : phi b * exp (-5 / 8) ≤ phi (b + 1 / (2 * b)) := by
    refine phi_ge_mul_exp ?_
    have e : (b + 1 / (2 * b)) ^ 2 = b ^ 2 + 1 + 1 / (4 * b ^ 2) := by
      field_simp
      ring
    have : 1 / (4 * b ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [e]
    linarith
  have hF0 : 0 < 1 - normalCdf 2 := by linarith [normalCdf_lt_one 2]
  have hE0 := exp_pos (-5 / 8 : ℝ)
  have h1 : w * (phi (b * c) * exp (-5 / 8)) ≤
      normalCdf (-(b * c)) - normalCdf (-(b * c) - w) := by
    have := mul_le_mul_of_nonneg_left hD2 hw0.le
    linarith
  have h2 : phi b * exp (-5 / 8) * (1 / (4 * b)) ≤
      normalCdf (b + 1 / (2 * b)) - normalCdf (b + 1 / (4 * b)) := by
    have := mul_le_mul_of_nonneg_right hS2 hk.le
    linarith
  have h1' : 0 ≤ w * (phi (b * c) * exp (-5 / 8)) := by have := phi_pos (b * c); positivity
  have h2' : 0 ≤ phi b * exp (-5 / 8) * (1 / (4 * b)) := by have := phi_pos b; positivity
  rw [← mul_assoc (normalCdf (-(b * c)) - normalCdf (-(b * c) - w))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h2' (h1'.trans h1)) hF0.le

theorem deficit_le_of_subset_halfSpace {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) {b b' ρ : ℝ} (hb8 : 8 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsub : halfSpace (EuclideanSpace.single 0 (1 : ℝ)) b' ⊆ A)
    (hb' : 1 - normalCdf b' = (1 - normalCdf b) - (1 - normalCdf b) / b) :
    noiseStability ρ (halfSpace u b) - noiseStability ρ A ≤
      (1 - normalCdf b) / b *
        (2 * (phi (b * (√(1 - ρ ^ 2) / (1 + ρ))) / (b * (√(1 - ρ ^ 2) / (1 + ρ))))) := by
  have hb0 : 0 < b := by linarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 h1ρ
  obtain ⟨a, ha_def⟩ : ∃ a, a = 1 - normalCdf b := ⟨_, rfl⟩
  rw [← ha_def] at hb' ⊢
  have ha0 : 0 < a := by rw [ha_def]; linarith [normalCdf_lt_one b]
  have ha1 : a < 1 := by rw [ha_def]; linarith [normalCdf_pos b]
  have hεa : a / b < a := div_lt_self ha0 (by linarith)
  have hε0 : 0 < a / b := div_pos ha0 hb0
  have he₀ : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hSH := noiseStability_halfSpace hu b (ρ := ρ) ⟨hρ0.le, hρ1⟩
  have hSH₀ := noiseStability_halfSpace he₀ b' (ρ := ρ) ⟨hρ0.le, hρ1⟩
  have hmono := noiseStability_le_of_subset (measurableSet_halfSpace _ b') hA hsub (ρ := ρ)
    (by rw [abs_le]; constructor <;> linarith)
  rw [hb'] at hSH₀
  rw [← ha_def] at hSH
  have hJ := halfSpaceNoiseStability_sub_le (ρ := ρ) ⟨by linarith, hρ1⟩ (q₁ := a - a / b)
    (q₂ := a) (by linarith) (by linarith) ha1
  rw [ha_def, normalQuantile_one_sub ⟨normalCdf_pos b, normalCdf_lt_one b⟩,
    normalQuantile_normalCdf, ← ha_def, show √(1 - ρ ^ 2) / (1 + ρ) * -b =
      -(b * (√(1 - ρ ^ 2) / (1 + ρ))) by ring, normalCdf_neg,
    show a - (a - a / b) = a / b by ring] at hJ
  have hM := one_sub_normalCdf_le_phi_div (x := b * (√(1 - ρ ^ 2) / (1 + ρ)))
    (by have : 0 < 1 + ρ := (by linarith); positivity)
  have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 2 * (a / b))
  linarith

theorem mul_deficit_le_of_bounds {ρ b c w E F P Q Δ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb8 : 8 ≤ b)
    (hc : 0 < c) (hP : 0 < P) (hQ : 0 < Q)
    (hw : w = ρ / (b * (c * (1 + ρ)))) (hK : 9 / 2 ≤ 1024 * E ^ 2 * F)
    (hΔ : Δ ≤ (1 - normalCdf b) / b * (2 * (Q / (b * c))))
    (hεP : (1 - normalCdf b) / b ≤ P / b ^ 2)
    (hη : w * (Q * E) * (P * E * (1 / (4 * b))) * F ≤ η) :
    ρ * (1 + b) * Δ ≤ 2 ^ 12 * η := by
  have hb0 : 0 < b := by linarith
  have key : 2 * (1 + b) * (1 + ρ) ≤ 1024 * E ^ 2 * F * b := by
    nlinarith [mul_le_mul_of_nonneg_right hK hb0.le,
      mul_nonneg (sub_nonneg.2 hρ1.le) (by linarith : (0 : ℝ) ≤ 1 + b)]
  obtain ⟨Y, hY_def⟩ : ∃ Y, Y = ρ * P * Q / (b ^ 3 * c * (1 + ρ)) := ⟨_, rfl⟩
  have hY : 0 ≤ Y := by
    rw [hY_def]
    have : 0 < 1 + ρ := by linarith
    positivity
  have hL1 : ρ * (1 + b) * (P / b ^ 2 * (2 * (Q / (b * c)))) = Y * (2 * (1 + b) * (1 + ρ)) := by
    rw [hY_def]
    have : 0 < 1 + ρ := by linarith
    field_simp
  have hR1 : 2 ^ 12 * (w * (Q * E) * (P * E * (1 / (4 * b))) * F) =
      Y * (1024 * E ^ 2 * F * b) := by
    rw [hY_def, hw]
    have : 0 < 1 + ρ := by linarith
    field_simp
    ring
  have hΔ_le : ρ * (1 + b) * Δ ≤ ρ * (1 + b) * (P / b ^ 2 * (2 * (Q / (b * c)))) := by
    refine mul_le_mul_of_nonneg_left (hΔ.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right hεP (by positivity)
  calc ρ * (1 + b) * Δ ≤ Y * (2 * (1 + b) * (1 + ρ)) := hΔ_le.trans (le_of_eq hL1)
    _ ≤ Y * (1024 * E ^ 2 * F * b) := mul_le_mul_of_nonneg_left key hY
    _ = 2 ^ 12 * (w * (Q * E) * (P * E * (1 / (4 * b))) * F) := hR1.symm
    _ ≤ 2 ^ 12 * η := mul_le_mul_of_nonneg_left hη (by norm_num)

theorem exists_deficit_le_of_eight_le {ρ b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb8 : 8 ≤ b)
    (hbs : 2 / √(1 - ρ ^ 2) ≤ b) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)),
      MeasurableSet A ∧ ‖u‖ = 1 ∧ (∃ t : ℝ, 0 ≤ t ∧ ∫ x in A, x ∂γ[2] = t • u) ∧
      (γ[2]).real (halfSpace u b) = (γ[2]).real A ∧
      let H := halfSpace u b
      let η := ∫ x, (H.indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ[2]
      0 < η ∧ ρ * (1 + b) * (noiseStability ρ H - noiseStability ρ A) ≤ 2 ^ 12 * η := by
  have hb0 : 0 < b := by linarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 h1ρ
  have hbs2 : 2 ≤ b * √(1 - ρ ^ 2) := by
    rw [div_le_iff₀ hs] at hbs
    linarith
  obtain ⟨b', t, hbb', hb'1, hbt, hb', hmeas, hm₁le, hm₂ge⟩ := exists_two_halfSpace_offsets hb8
  have hm₁ : 0 < phi b' * normalCdf t := mul_pos (phi_pos _) (normalCdf_pos _)
  have hm₂ : 0 < normalCdf b' * phi t := mul_pos (normalCdf_pos _) (phi_pos _)
  obtain ⟨u, N, hu, hN0, hNm₁, hNu, hinner⟩ := exists_unit_direction_two hm₁ hm₂
  set A := halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) b' ∪
    halfSpace (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t with hA_def
  have hA : MeasurableSet A := measurableSet_union_halfSpace_single b' t
  have hmeasA : (γ[2]).real A = 1 - normalCdf b := by
    rw [hA_def, stdGaussian_real_union_halfSpace_single, hmeas]
  have hbary : ∫ x in A, x ∂γ[2] = N • u := by
    rw [hNu, hA_def, setIntegral_union_halfSpace_single]
  have hH : (γ[2]).real (halfSpace u b) = (γ[2]).real A := by
    rw [stdGaussian_real_halfSpace hu, hmeasA]
  refine ⟨A, u, hA, hu, ⟨N, hN0.le, hbary⟩, hH, ?_⟩
  intro H η
  have ha0 : 0 < 1 - normalCdf b := by linarith [normalCdf_lt_one b]
  have h3m : 3 * (phi b' * normalCdf t) ≤ 4 * b * (normalCdf b' * phi t) := by
    nlinarith [mul_le_mul_of_nonneg_left hm₂ge (by linarith : (0 : ℝ) ≤ 1 + b)]
  have hR : ∀ x : EuclideanSpace ℝ (Fin 2), b + 1 / (4 * b) ≤ x 0 → x 0 < b + 1 / (2 * b) →
      x 1 < -2 → x ∈ A ∧ ⟪u, x⟫ ≤ b - 1 / b := by
    intro x h1 h2 h3
    refine ⟨Or.inl (show b' ≤ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫ by
      rw [inner_single_one]; linarith), ?_⟩
    have hx0 : 0 < x 0 := by
      have : 0 < 1 / (4 * b) := by positivity
      linarith
    have k1 : phi b' * normalCdf t * x 0 + normalCdf b' * phi t * x 1 ≤
        phi b' * normalCdf t * (b + 1 / (2 * b)) - 2 * (normalCdf b' * phi t) := by
      nlinarith
    have k2 : phi b' * normalCdf t * (b + 1 / (2 * b)) - 2 * (normalCdf b' * phi t) ≤
        phi b' * normalCdf t * (b - 1 / b) := by
      have e : phi b' * normalCdf t * (b + 1 / (2 * b)) - phi b' * normalCdf t * (b - 1 / b) =
          3 * (phi b' * normalCdf t) * (1 / b) / 2 := by
        field_simp
        ring
      have : 3 * (phi b' * normalCdf t) * (1 / b) ≤ 4 * (normalCdf b' * phi t) := by
        have h := mul_le_mul_of_nonneg_right h3m (by positivity : (0 : ℝ) ≤ 1 / b)
        have e2 : 4 * b * (normalCdf b' * phi t) * (1 / b) = 4 * (normalCdf b' * phi t) := by
          field_simp
        linarith
      linarith
    have hib : 1 / b ≤ b := by
      rw [div_le_iff₀ hb0]
      nlinarith
    have k3 : phi b' * normalCdf t * (b - 1 / b) ≤ N * (b - 1 / b) :=
      mul_le_mul_of_nonneg_right hNm₁ (by linarith)
    have := hinner x
    exact le_of_mul_le_mul_left (by linarith) hN0
  have hk2 : 0 < 1 / (2 * b) := by positivity
  have e4 : 1 / (4 * b) = 1 / (2 * b) / 2 := by ring
  have hη := integral_ge_of_slab hu hA hH hρ0 hρ1
    (by linarith : b + 1 / (4 * b) ≤ b + 1 / (2 * b))
    (by positivity : (0 : ℝ) < 1 / b) hR
  have hL := (slab_lower_bound hρ0 hρ1 hb8 hbs2).trans hη
  have hΔ := deficit_le_of_subset_halfSpace hu hA hb8 hρ0 hρ1
    (subset_union_left : halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) b' ⊆ A) hb'
  have hεP : (1 - normalCdf b) / b ≤ phi b / b ^ 2 := by
    rw [div_le_div_iff₀ hb0 (by positivity)]
    have := (le_div_iff₀ hb0).1 (one_sub_normalCdf_le_phi_div hb0)
    nlinarith
  have hK := nine_halves_le
  have hc : 0 < √(1 - ρ ^ 2) / (1 + ρ) := div_pos hs (by linarith)
  refine ⟨lt_of_lt_of_le ?_ hL, mul_deficit_le_of_bounds hρ0 hρ1 hb8 hc (phi_pos b) (phi_pos _) ?_
    hK hΔ hεP hL⟩
  · have := phi_pos (b * (√(1 - ρ ^ 2) / (1 + ρ)))
    have := phi_pos b
    have := exp_pos (-5 / 8 : ℝ)
    have : 0 < 1 - normalCdf 2 := by linarith [normalCdf_lt_one 2]
    positivity
  · have : 0 < 1 + ρ := by linarith
    field_simp

theorem deficit_compl_halfSpace_neg {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b ρ : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    noiseStability ρ (halfSpace (-u) (-b)) - noiseStability ρ Aᶜ =
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
  rw [noiseStability_congr_ae (halfSpace_neg_ae_eq_compl hu b) hρ,
    noiseStability_compl (measurableSet_halfSpace u b) hρ', noiseStability_compl hA hρ', hb]
  ring

theorem integral_compl_halfSpace_neg_mul {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b ρ : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ∫ x, ((halfSpace (-u) (-b)).indicator 1 x - Aᶜ.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace (-u) (-b)).indicator 1) x ∂γ[n] =
      ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] := by
  have lH := linearGrowth_indicator (measurableSet_halfSpace u b)
  have lA := linearGrowth_indicator hA
  have hTH := linearGrowth_ornsteinUhlenbeck lH (abs_le.2 ⟨hρ.1.le, hρ.2.le⟩)
  calc _ = ∫ x, (((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x -
        ((halfSpace u b).indicator 1 x - A.indicator 1 x)) ∂γ[n] := by
        refine integral_congr_ae ?_
        filter_upwards [indicator_ae_eq_of_ae_eq_set (f := (1 : EuclideanSpace ℝ (Fin n) → ℝ))
          (halfSpace_neg_ae_eq_compl hu b)] with x hx
        rw [ornsteinUhlenbeck_indicator_halfSpace_neg hu b hρ, hx]
        simp only [indicator_compl_eq_one_sub]
        ring
    _ = _ := by
        rw [integral_sub ((lH.sub lA).integrable_mul hTH) (lH.sub lA).integrable,
          integral_indicator_sub_halfSpace hA u hb, sub_zero]

theorem deficit_lower_factor_bound : Statements.DeficitLowerFactorBound := by
  intro ρ b hρ0 hρ1 hb8 hbs γ
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb] at hb8 hbs ⊢
    exact exists_deficit_le_of_eight_le hρ0 hρ1 hb8 hbs
  rw [abs_of_nonpos hb] at hb8 hbs ⊢
  obtain ⟨A, u, hA, hu, ⟨t, ht, hAx⟩, hH, h⟩ := exists_deficit_le_of_eight_le hρ0 hρ1 hb8 hbs
  have hρ : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have h1 := deficit_compl_halfSpace_neg hA hu hH hρ
  have h2 := integral_compl_halfSpace_neg_mul hA hu hH hρ
  rw [neg_neg] at h1 h2
  refine ⟨Aᶜ, -u, hA.compl, hu', ⟨t, ht, ?_⟩, ?_, ?_⟩
  · have h := integral_add_compl (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x) hA
      (IsGaussian.integrable_id (μ := γ[2]))
    rw [integral_id_stdGaussian, hAx] at h
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_right h
  · rw [stdGaussian_real_halfSpace hu', probReal_compl_eq_one_sub hA, ← hH,
      stdGaussian_real_halfSpace hu, normalCdf_neg]
    ring
  · dsimp only at h ⊢
    rw [h1, h2]
    exact h

end B0129
