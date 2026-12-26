module

public import B0139.Polarization.Tower

@[expose] public section

namespace B0139

open Finset B0061 Filter Topology

section Threshold

variable {b : ℝ → ℝ}

theorem integral_mul_one_sub_ge_of_le (hb : Continuous b) (hanti : AntitoneOn b (Set.Icc 0 1))
    (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b u) (h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, b u ≤ 1)
    {s ε : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hbs : b s ≤ 1 - ε) :
    ε * ((∫ u in (0 : ℝ)..1, b u) - s) ≤ ∫ u in (0 : ℝ)..1, b u * (1 - b u) := by
  have hc : Continuous fun u => b u * (1 - b u) := hb.mul (continuous_const.sub hb)
  have hbi : ∀ x y : ℝ, IntervalIntegrable b MeasureTheory.volume x y :=
    fun x y => hb.intervalIntegrable x y
  have hci : ∀ x y : ℝ, IntervalIntegrable (fun u => b u * (1 - b u)) MeasureTheory.volume x y :=
    fun x y => hc.intervalIntegrable x y
  have hcε : Continuous fun u => ε * b u := continuous_const.mul hb
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hbi 0 s) (hbi s 1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hci 0 s) (hci s 1)
  have hlow : ∫ u in (0 : ℝ)..s, b u ≤ s := by
    have h := intervalIntegral.integral_mono_on hs0 (hbi 0 s)
      (continuous_const.intervalIntegrable 0 s)
      fun u hu => h1 u ⟨hu.1, hu.2.trans hs1⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
    exact h
  have hfirst : 0 ≤ ∫ u in (0 : ℝ)..s, b u * (1 - b u) :=
    intervalIntegral.integral_nonneg hs0 fun u hu =>
      mul_nonneg (h0 u ⟨hu.1, hu.2.trans hs1⟩) (sub_nonneg.mpr (h1 u ⟨hu.1, hu.2.trans hs1⟩))
  have hsecond : ∫ u in s..1, ε * b u ≤ ∫ u in s..1, b u * (1 - b u) :=
    intervalIntegral.integral_mono_on hs1 (hcε.intervalIntegrable s 1)
      (hci s 1) fun u hu => by
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans hu.1, hu.2⟩
        have hbu : b u ≤ b s := hanti ⟨hs0, hs1⟩ hu' hu.1
        have := h0 u hu'
        nlinarith
  rw [intervalIntegral.integral_const_mul] at hsecond
  nlinarith [mul_le_mul_of_nonneg_left hlow hε]

theorem integral_mul_one_sub_ge_of_ge (hb : Continuous b)
    (h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b u) (h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, b u ≤ 1)
    (hanti : AntitoneOn b (Set.Icc 0 1)) {s ε : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hbs : ε ≤ b s) :
    ε * (s - ∫ u in (0 : ℝ)..1, b u) ≤ ∫ u in (0 : ℝ)..1, b u * (1 - b u) := by
  have hc : Continuous fun u => b u * (1 - b u) := hb.mul (continuous_const.sub hb)
  have hbi : ∀ x y : ℝ, IntervalIntegrable b MeasureTheory.volume x y :=
    fun x y => hb.intervalIntegrable x y
  have hci : ∀ x y : ℝ, IntervalIntegrable (fun u => b u * (1 - b u)) MeasureTheory.volume x y :=
    fun x y => hc.intervalIntegrable x y
  have hc1 : Continuous fun u => ε * (1 - b u) := continuous_const.mul (continuous_const.sub hb)
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hbi 0 s) (hbi s 1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hci 0 s) (hci s 1)
  have hrest : 0 ≤ ∫ u in s..1, b u :=
    intervalIntegral.integral_nonneg hs1 fun u hu => h0 u ⟨hs0.trans hu.1, hu.2⟩
  have hsecond : 0 ≤ ∫ u in s..1, b u * (1 - b u) :=
    intervalIntegral.integral_nonneg hs1 fun u hu =>
      mul_nonneg (h0 u ⟨hs0.trans hu.1, hu.2⟩) (sub_nonneg.mpr (h1 u ⟨hs0.trans hu.1, hu.2⟩))
  have hfirst : ∫ u in (0 : ℝ)..s, ε * (1 - b u) ≤ ∫ u in (0 : ℝ)..s, b u * (1 - b u) :=
    intervalIntegral.integral_mono_on hs0 (hc1.intervalIntegrable 0 s)
      (hci 0 s) fun u hu => by
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs1⟩
        have hbu : b s ≤ b u := hanti hu' ⟨hs0, hs1⟩ hu.2
        have := h1 u hu'
        nlinarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable 0 s) (hbi 0 s),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hfirst
  nlinarith

end Threshold

section Family

variable {d : ℕ} {F : (k : ℕ) → Finset (Fin k → Fin d) → ℝ} {H c : ℝ}

theorem IsKroneckerFamily.abs_meanValue_sub_min_le (hF : IsKroneckerFamily d F H c)
    (hd : 0 < d) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |meanValue (F k) s - min s H| ≤
      4 * ∫ u in (0 : ℝ)..1, meanGradient (F k) u * (1 - meanGradient (F k) u) := by
  have := nonempty_words hd k
  have hf := hF.polymatroid k
  have h := abs_integral_sub_min_le (b := meanGradient (F k))
    (continuous_meanGradient (F k)).continuousOn (meanGradient_antitoneOn hf)
    (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).1)
    (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).2) hs0 hs1
  rw [integral_meanGradient hf, ← meanValue_eq_integral hf] at h
  exact h

theorem IsKroneckerFamily.uniform_meanValue (hF : IsKroneckerFamily d F H c) (hd : 0 < d)
    (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |meanValue (F k) s - min s H| ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hF.tendsto_integral_mul_one_sub hd hc).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)))
  refine ⟨k₀, fun k hk s hs0 hs1 => (hF.abs_meanValue_sub_min_le hd k hs0 hs1).trans ?_⟩
  linarith [hk₀ k hk]

theorem IsKroneckerFamily.tendsto_meanGradient_of_lt (hF : IsKroneckerFamily d F H c)
    (hd : 0 < d) (hc : 0 < c) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < H) :
    Tendsto (fun k => meanGradient (F k) s) atTop (𝓝 1) := by
  have := nonempty_words hd 0
  have hH1 : H ≤ 1 := (H_mem_Icc (f := F 0) (hF.polymatroid 0)).2
  have hs1 : s ≤ 1 := hs.le.trans hH1
  have hΛ := hF.tendsto_integral_mul_one_sub hd hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 hΛ (ε' / 2 * (H - s)) (by
    have : 0 < H - s := by linarith
    positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  have := nonempty_words hd k
  have hf := hF.polymatroid k
  have hmem := meanGradient_mem_Icc hf hs0 hs1
  have hlt := hk₀ k hk
  rw [Real.dist_eq, sub_zero] at hlt
  have hbig : 1 - ε' / 2 < meanGradient (F k) s := by
    by_contra hcon
    push Not at hcon
    have h := integral_mul_one_sub_ge_of_le (continuous_meanGradient (F k))
      (meanGradient_antitoneOn hf) (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).1)
      (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).2) hs0 hs1 (by linarith) hcon
    rw [integral_meanGradient hf] at h
    have := le_abs_self (∫ u in (0 : ℝ)..1, meanGradient (F k) u * (1 - meanGradient (F k) u))
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left ε 1, hmem.2]

theorem IsKroneckerFamily.tendsto_meanGradient_of_gt (hF : IsKroneckerFamily d F H c)
    (hd : 0 < d) (hc : 0 < c) {s : ℝ} (hs : H < s) (hs1 : s ≤ 1) :
    Tendsto (fun k => meanGradient (F k) s) atTop (𝓝 0) := by
  have := nonempty_words hd 0
  have hH0 : 0 ≤ H := (H_mem_Icc (f := F 0) (hF.polymatroid 0)).1
  have hs0 : 0 ≤ s := hH0.trans hs.le
  have hΛ := hF.tendsto_integral_mul_one_sub hd hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 hΛ (ε / 2 * (s - H)) (by
    have : 0 < s - H := by linarith
    positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  have := nonempty_words hd k
  have hf := hF.polymatroid k
  have hmem := meanGradient_mem_Icc hf hs0 hs1
  have hlt := hk₀ k hk
  rw [Real.dist_eq, sub_zero] at hlt
  have hsmall : meanGradient (F k) s < ε / 2 := by
    by_contra hcon
    push Not at hcon
    have h := integral_mul_one_sub_ge_of_ge (continuous_meanGradient (F k))
      (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).1)
      (fun u hu => (meanGradient_mem_Icc hf hu.1 hu.2).2) (meanGradient_antitoneOn hf) hs0 hs1
      (by linarith) hcon
    rw [integral_meanGradient hf] at h
    have := le_abs_self (∫ u in (0 : ℝ)..1, meanGradient (F k) u * (1 - meanGradient (F k) u))
    linarith
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [hmem.1]

end Family

end B0139
