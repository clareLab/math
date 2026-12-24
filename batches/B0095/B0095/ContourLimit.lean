module

public import B0095.Contour

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072

theorem log_sq_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have h := Real.log_le_rpow_div (x := y) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  have h0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hs : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs0 : 0 ≤ y ^ (1 / 2 : ℝ) := by positivity
  have h2 : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by linarith
  nlinarith [mul_le_mul h2 h2 h0 (by positivity)]

theorem exists_good_height_strip : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X → ∃ T ∈ Icc X (X + 1),
    ∀ s : ℂ, -(3 / 4) ≤ s.re → s.re ≤ 5 / 4 → |s.im| = T →
      riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ C * (X + 4) := by
  obtain ⟨C₀, hC₀, hgood⟩ := Selberg.ShortPrimes.exists_good_height Theorems.riemannHypothesis
  obtain ⟨Cd, hCd, hdisc⟩ := Selberg.ShortPrimes.zeta_disc_bound Theorems.riemannHypothesis
  have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hψ : 0 ≤ digammaStripConstant := by
    unfold digammaStripConstant
    have := digammaConstant_nonneg
    positivity
  refine ⟨4 * C₀ + 4 * Cd + 1 + Real.log Real.pi + 2 * digammaStripConstant, by positivity,
    fun X hX => ?_⟩
  obtain ⟨T, hT, hTg⟩ := hgood X hX
  refine ⟨T, hT, fun s h1 h2 hs => ?_⟩
  have hT4 : 4 ≤ T := le_trans hX hT.1
  have him0 : s.im ≠ 0 := by
    intro h
    rw [h, abs_zero] at hs
    linarith
  have hX4 : 1 ≤ X + 4 := by linarith
  have hlogT : Real.log T ≤ X + 4 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith [hT.2])
  have hdisc' : ∀ w : ℂ, 3 / 4 ≤ w.re → w.re ≤ 2 → |w.im| = T →
      ‖logDeriv riemannZeta w‖ ≤ 4 * Cd * (X + 4) := by
    intro w hw1 hw2 hwim
    have hsep : ∀ ρ : ℂ, ρ.re = 1 / 2 → riemannZeta ρ = 0 → (1 / 4 : ℝ) ≤ ‖w - ρ‖ :=
      fun ρ hρ _ => by
        have := Complex.abs_re_le_norm (w - ρ)
        rw [Complex.sub_re, hρ, abs_of_nonneg (by linarith)] at this
        linarith
    have hb := hdisc w (1 / 4) (by linarith) hw2 (by rw [hwim]; linarith) (by norm_num)
      (by norm_num) hsep
    rw [logDeriv_apply]
    calc ‖deriv riemannZeta w / riemannZeta w‖ ≤ Cd * Real.log |w.im| / (1 / 4) := hb
      _ = 4 * Cd * Real.log T := by rw [hwim]; ring
      _ ≤ 4 * Cd * (X + 4) := by gcongr
  rcases lt_or_ge s.re (1 / 4) with hlt | hge
  · have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_im_ne_zero him0 (by linarith)
    refine ⟨hne, ?_⟩
    have hz0 : s ≠ 0 := fun h => him0 (by rw [h, zero_im])
    have hz1 : s ≠ 1 := fun h => him0 (by rw [h, one_im])
    have hg1 : ∀ n : ℕ, s / 2 ≠ -n := fun n h => by
      have := congrArg Complex.im h
      simp at this
      exact him0 this
    have hg2 : ∀ n : ℕ, (1 - s) / 2 ≠ -n := fun n h => by
      have := congrArg Complex.im h
      simp at this
      exact him0 this
    have h1s : riemannZeta (1 - s) ≠ 0 :=
      riemannZeta_ne_zero_of_im_ne_zero (by simpa using him0) (by simp; linarith)
    have he := neg_logDeriv_riemannZeta_eq hz0 hz1 hg1 hg2 hne h1s
    have hb1 := hdisc' (1 - s) (by simp; linarith) (by simp; linarith) (by simpa using hs)
    have hsim : |(1 - s).im| = T := by simpa using hs
    have hn1 : 1 / 2 ≤ ‖1 - s‖ := by linarith [abs_im_le_norm (1 - s)]
    have hn0 : 1 / 2 ≤ ‖s‖ := by linarith [abs_im_le_norm s]
    have hb2 := norm_digammaPair_le (z := s) (by linarith) (by linarith) hn0 hn1
    have hl := log_one_add_sq_div_le_abs s.im
    rw [hs] at hl
    have hpin : ‖(Real.log Real.pi : ℂ)‖ = Real.log Real.pi := by
      rw [Complex.norm_real, Real.norm_of_nonneg hpi]
    rw [← norm_neg, he]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    rw [hpin]
    have hTX : T ≤ X + 4 := by linarith [hT.2]
    nlinarith
  rcases le_or_gt s.re (3 / 4) with hle | hgt
  · obtain ⟨hne, hb⟩ := hTg s hge hle hs
    refine ⟨hne, ?_⟩
    rw [logDeriv_apply]
    have hlog : Real.log (X + 4) ^ 2 ≤ 4 * (X + 4) := log_sq_le hX4
    calc ‖deriv riemannZeta s / riemannZeta s‖ ≤ C₀ * Real.log (X + 4) ^ 2 := hb
      _ ≤ C₀ * (4 * (X + 4)) := by gcongr
      _ ≤ _ := by nlinarith
  · have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_im_ne_zero him0 (by linarith)
    refine ⟨hne, (hdisc' s hgt.le (by linarith) hs).trans ?_⟩
    nlinarith

theorem norm_explicitFactor {x t : ℝ} (hx : 0 < x) (z : ℂ) :
    ‖explicitFactor x t z‖ = x ^ z.re * ‖mellinKernel (z - t * I)‖ := by
  rw [explicitFactor, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem norm_HIntegral_le {x t C X T y₀ : ℝ} (hx : 1 ≤ x) (htT : |t| < T)
    (hb : ∀ s : ℂ, -(3 / 4) ≤ s.re → s.re ≤ 5 / 4 → |s.im| = T →
      ‖logDeriv riemannZeta s‖ ≤ C * (X + 4)) (hC : 0 ≤ C) (hX : 0 ≤ X + 4) (hy : |y₀| = T) :
    ‖HIntegral (explicitIntegrand x t) (-(3 / 4)) (5 / 4) y₀‖ ≤
      2 * (C * (X + 4) * x ^ (5 / 4 : ℝ) * (1 / (T - |t|) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < T - |t| := by linarith
  have hyt : T - |t| ≤ |y₀ - t| := by
    have := abs_sub_abs_le_abs_sub y₀ t
    linarith
  have hyt0 : y₀ - t ≠ 0 := fun h => by rw [h, abs_zero] at hyt; linarith
  unfold HIntegral
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(3 / 4)) (b := 5 / 4)
    (f := fun σ : ℝ => explicitIntegrand x t (σ + y₀ * I))
    (C := C * (X + 4) * x ^ (5 / 4 : ℝ) * (1 / (T - |t|) ^ 2)) ?_
  · refine h.trans (le_of_eq ?_)
    norm_num
    ring
  · intro σ hσ
    rw [uIoc_of_le (by norm_num)] at hσ
    have hre : (↑σ + ↑y₀ * I).re = σ := by simp
    have him : (↑σ + ↑y₀ * I).im = y₀ := by simp
    rw [explicitIntegrand, norm_mul, norm_neg, norm_explicitFactor hx0, hre]
    have h1 := hb (↑σ + ↑y₀ * I) (by rw [hre]; linarith [hσ.1]) (by rw [hre]; exact hσ.2)
      (by rw [him]; exact hy)
    have h2 : x ^ σ ≤ x ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hσ.2
    have hkim : (↑σ + ↑y₀ * I - ↑t * I).im = y₀ - t := by simp
    have h3 := norm_mellinKernel_le_inv_sq (w := ↑σ + ↑y₀ * I - ↑t * I) (by rw [hkim]; exact hyt0)
    rw [hkim] at h3
    have h4 : 1 / (y₀ - t) ^ 2 ≤ 1 / (T - |t|) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [← sq_abs (y₀ - t)]
      exact pow_le_pow_left₀ hd.le hyt 2
    have hp1 : 0 ≤ x ^ σ := by positivity
    have hp2 : 0 ≤ ‖mellinKernel (↑σ + ↑y₀ * I - ↑t * I)‖ := norm_nonneg _
    calc ‖logDeriv riemannZeta (↑σ + ↑y₀ * I)‖ * (x ^ σ * ‖mellinKernel (↑σ + ↑y₀ * I - ↑t * I)‖)
        ≤ (C * (X + 4)) * (x ^ (5 / 4 : ℝ) * (1 / (T - |t|) ^ 2)) := by
          apply mul_le_mul h1 (mul_le_mul h2 (h3.trans h4) hp2 (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring

theorem contour_limit {x t : ℝ} (hx : 1 ≤ x)
    (hR : Integrable fun y : ℝ => explicitIntegrand x t ((5 / 4 : ℝ) + y * I))
    (hL : Integrable fun y : ℝ => explicitIntegrand x t ((-(3 / 4) : ℝ) + y * I)) :
    I * ((∫ y : ℝ, explicitIntegrand x t ((5 / 4 : ℝ) + y * I)) -
        ∫ y : ℝ, explicitIntegrand x t ((-(3 / 4) : ℝ) + y * I)) =
      2 * Real.pi * I * (explicitFactor x t 1 +
        -logDeriv riemannZeta (leftPole t) * (x : ℂ) ^ (-(1 / 2) : ℂ) / 2 -
        (x : ℂ) ^ ((1 / 2 : ℂ) - t * I) * zeroSum x t) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨C, hC, hgood⟩ := exists_good_height_strip
  have hX : ∀ n : ℕ, 4 ≤ (n : ℝ) + |t| + 4 := fun n => by
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), abs_nonneg t]
  choose T hT hTg using fun n : ℕ => hgood ((n : ℝ) + |t| + 4) (hX n)
  set h := explicitIntegrand x t with hh
  set c : ℂ := explicitFactor x t 1 +
    -logDeriv riemannZeta (leftPole t) * (x : ℂ) ^ (-(1 / 2) : ℂ) / 2 with hc
  set w : ℂ := (x : ℂ) ^ ((1 / 2 : ℂ) - t * I) with hw
  have hTt : ∀ n : ℕ, (n : ℝ) + 4 ≤ T n - |t| := fun n => by linarith [(hT n).1]
  have hTpos : ∀ n : ℕ, 0 ≤ T n := fun n => by
    linarith [hTt n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n), abs_nonneg t]
  have hid : ∀ n : ℕ, HIntegral h (-(3 / 4)) (5 / 4) (-T n) - HIntegral h (-(3 / 4)) (5 / 4) (T n) +
      I * (∫ y in -T n..T n, h ((5 / 4 : ℝ) + y * I)) -
      I * (∫ y in -T n..T n, h ((-(3 / 4) : ℝ) + y * I)) =
      2 * Real.pi * I * (c - w * ∑ ρ ∈ rectZeros (T n), zeroTerm x t ρ) := by
    intro n
    have hTn : |t| + 1 < T n := by linarith [hTt n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := rectangle_identity hx0 hTn (fun s h1 h2 hs => (hTg n s h1 h2 hs).1)
    rw [RectangleIntegral, VIntegral, VIntegral, rectLow_re, rectLow_im, rectHigh_re,
      rectHigh_im, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hTtop : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    linarith [hTt n, abs_nonneg t]
  have h1 := intervalIntegral_tendsto_integral hR (tendsto_neg_atTop_atBot.comp hTtop) hTtop
  have h2 := intervalIntegral_tendsto_integral hL (tendsto_neg_atTop_atBot.comp hTtop) hTtop
  have hdec : Tendsto (fun n : ℕ => 2 * (C * (|t| + 8) * x ^ (5 / 4 : ℝ)) / ((n : ℝ) + 4))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hHbound : ∀ n : ℕ, ∀ y₀ : ℝ, |y₀| = T n →
      ‖HIntegral h (-(3 / 4)) (5 / 4) y₀‖ ≤
        2 * (C * (|t| + 8) * x ^ (5 / 4 : ℝ)) / ((n : ℝ) + 4) := by
    intro n y₀ hy
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hb := norm_HIntegral_le (t := t) (T := T n) (y₀ := y₀) (X := (n : ℝ) + |t| + 4) hx
      (by linarith [hTt n]) (fun s h1 h2 hs => (hTg n s h1 h2 hs).2) hC.le
      (by linarith [abs_nonneg t]) hy
    refine hb.trans ?_
    have hd : (n : ℝ) + 4 ≤ T n - |t| := hTt n
    have hxp : 0 < x ^ (5 / 4 : ℝ) := by positivity
    have hq : 1 / (T n - |t|) ^ 2 ≤ 1 / ((n : ℝ) + 4) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hd 2)
    have hk : ((n : ℝ) + |t| + 4 + 4) * (1 / ((n : ℝ) + 4) ^ 2) ≤ (|t| + 8) / ((n : ℝ) + 4) := by
      have hn4 : (0 : ℝ) < n + 4 := by positivity
      have h1 : (n : ℝ) + |t| + 4 + 4 ≤ (|t| + 8) * ((n : ℝ) + 4) := by
        nlinarith [abs_nonneg t]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hn4]
      nlinarith [mul_le_mul_of_nonneg_right h1 hn4.le]
    calc 2 * (C * ((n : ℝ) + |t| + 4 + 4) * x ^ (5 / 4 : ℝ) * (1 / (T n - |t|) ^ 2))
        ≤ 2 * (C * ((n : ℝ) + |t| + 4 + 4) * x ^ (5 / 4 : ℝ) * (1 / ((n : ℝ) + 4) ^ 2)) := by
          gcongr
      _ = 2 * (C * x ^ (5 / 4 : ℝ)) * (((n : ℝ) + |t| + 4 + 4) * (1 / ((n : ℝ) + 4) ^ 2)) := by
          ring
      _ ≤ 2 * (C * x ^ (5 / 4 : ℝ)) * ((|t| + 8) / ((n : ℝ) + 4)) := by gcongr
      _ = _ := by ring
  have h3 : Tendsto (fun n => HIntegral h (-(3 / 4)) (5 / 4) (T n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hHbound n (T n) (abs_of_nonneg (hTpos n))) hdec
  have h4 : Tendsto (fun n => HIntegral h (-(3 / 4)) (5 / 4) (-T n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hHbound n (-T n) (by rw [abs_neg, abs_of_nonneg (hTpos n)])) hdec
  have hsum : Tendsto (fun n => ∑ ρ ∈ rectZeros (T n), zeroTerm x t ρ) atTop
      (𝓝 (zeroSum x t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdec2 : Tendsto (fun n : ℕ => zeroTailConstant * Real.log (|t| + 6) *
        ((n : ℝ) + 5) ^ (-(3 / 4) : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (5 : ℝ))))
      simpa using this.const_mul (zeroTailConstant * Real.log (|t| + 6))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hdec2
    have hT0 : 0 ≤ T n := by linarith [hTt n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n), abs_nonneg t]
    have hu : 0 ≤ T n - |t| := by linarith [hTt n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [norm_sub_rev]
    refine (norm_zeroSum_sub_sum_le hx0 t (T n - |t|) hu (rectZeros (T n)) ?_).trans ?_
    · intro ρ hw hρ
      have hre := re_eq_half_of_zeroWeight_ne_zero hw
      have h0 := (zeroWeight_ne_zero hw).1
      have hlt : T n < |ρ.im| := by
        by_contra hle
        push Not at hle
        apply hρ
        rw [mem_rectZeros hT0]
        refine ⟨⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_, ?_⟩, h0⟩
        · linarith [neg_abs_le ρ.im]
        · linarith [le_abs_self ρ.im]
      have := abs_sub_abs_le_abs_sub ρ.im t
      linarith
    · have hC0 := zeroTailConstant_nonneg
      have hl : 0 ≤ Real.log (|t| + 6) := Real.log_nonneg (by linarith [abs_nonneg t])
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
      linarith [hTt n]
  have hlim1 : Tendsto (fun n : ℕ => HIntegral h (-(3 / 4)) (5 / 4) (-T n) -
      HIntegral h (-(3 / 4)) (5 / 4) (T n) + I * (∫ y in -T n..T n, h ((5 / 4 : ℝ) + y * I)) -
      I * (∫ y in -T n..T n, h ((-(3 / 4) : ℝ) + y * I))) atTop
      (𝓝 (0 - 0 + I * (∫ y : ℝ, h ((5 / 4 : ℝ) + y * I)) -
        I * ∫ y : ℝ, h ((-(3 / 4) : ℝ) + y * I))) :=
    ((h4.sub h3).add (h1.const_mul I)).sub (h2.const_mul I)
  have hlim2 : Tendsto (fun n : ℕ => 2 * Real.pi * I *
      (c - w * ∑ ρ ∈ rectZeros (T n), zeroTerm x t ρ)) atTop
      (𝓝 (2 * Real.pi * I * (c - w * zeroSum x t))) :=
    ((hsum.const_mul w).const_sub c).const_mul _
  have heq := tendsto_nhds_unique (hlim1.congr hid) hlim2
  rw [← heq]
  ring

end B0095
