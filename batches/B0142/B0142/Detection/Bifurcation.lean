module

public import B0142.Detection.Critical
public import B0142.Detection.Minimiser
public import B0142.OneDim.Hyperbolic
public import B0142.OneDim.SymmetricQuotient

@[expose] public section

namespace B0142

open Real Set

theorem root_sum_zero_equations {a h : ℝ} (ha : 0 < a) (hh : h ∈ Ioo 0 a)
    (hσ : positiveRoot a h + negativeRoot a h = 0) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ τ < 1 ∧ h = a * τ ∧
      a ^ 2 * (1 + τ) ^ 2 / 2 = log (sinh (2 * c)) - log 2 - log (sinh ((1 - τ) * c)) ∧
      a ^ 2 * (1 - τ) ^ 2 / 2 = log (sinh (2 * c)) - log 2 - log (sinh ((1 + τ) * c)) := by
  have hh' : |h| < a := by rw [abs_of_pos hh.1]; exact hh.2
  obtain ⟨hs, hs1⟩ := positiveRoot_spec ha hh'
  obtain ⟨-, hr1⟩ := negativeRoot_spec ha hh'
  have hr : negativeRoot a h = -positiveRoot a h := by linarith
  rw [hr] at hr1
  obtain ⟨k1, k2⟩ := critical_point_mixture ha hs hs1 hr1
  set s := positiveRoot a h
  have hu : 0 < (a + h) * s := mul_pos (by linarith [hh.1]) hs
  have hv : 0 < (a - h) * s := mul_pos (by linarith [hh.2]) hs
  have hw : 0 < 2 * a * s := by positivity
  have l1 := congrArg log k1
  have l2 := congrArg log k2
  rw [log_exp, log_div (by positivity [sinh_pos_iff.2 hv]) (sinh_pos_iff.2 hw).ne',
    log_mul two_ne_zero (sinh_pos_iff.2 hv).ne'] at l1
  rw [log_exp, log_div (by positivity [sinh_pos_iff.2 hu]) (sinh_pos_iff.2 hw).ne',
    log_mul two_ne_zero (sinh_pos_iff.2 hu).ne'] at l2
  refine ⟨a * s, h / a, mul_pos ha hs, div_pos hh.1 ha, (div_lt_one ha).2 hh.2,
    by field_simp, ?_, ?_⟩
  · rw [show (1 - h / a) * (a * s) = (a - h) * s by field_simp,
      show 2 * (a * s) = 2 * a * s by ring,
      show a ^ 2 * (1 + h / a) ^ 2 = (a + h) ^ 2 by field_simp]
    linarith
  · rw [show (1 + h / a) * (a * s) = (a + h) * s by field_simp,
      show 2 * (a * s) = 2 * a * s by ring,
      show a ^ 2 * (1 - h / a) ^ 2 = (a - h) ^ 2 by field_simp]
    linarith

theorem root_sum_zero_critical {a h : ℝ} (ha : 0 < a) (hh : h ∈ Ioo 0 a)
    (hσ : positiveRoot a h + negativeRoot a h = 0) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ τ < 1 ∧ h = a * τ ∧
      (1 + τ) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 + τ) * c))) -
        (1 - τ) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 - τ) * c))) = 0 ∧
      a ^ 2 = (log (sinh ((1 + τ) * c)) - log (sinh ((1 - τ) * c))) / (2 * τ) := by
  obtain ⟨c, τ, hc, hτ, hτ1, hhτ, e1, e2⟩ := root_sum_zero_equations ha hh hσ
  refine ⟨c, τ, hc, hτ, hτ1, hhτ, by linear_combination (1 - τ) ^ 2 * e1 - (1 + τ) ^ 2 * e2, ?_⟩
  rw [eq_div_iff (by positivity)]
  linear_combination e1 - e2

theorem logSinh_symmetric_quotient (c : ℝ) :
    StrictMonoOn (fun t ↦ (log (sinh (c + t)) - log (sinh (c - t))) / t) (Ioo 0 c) ∧
      ∀ t ∈ Ioo 0 c, 2 * (cosh c / sinh c) < (log (sinh (c + t)) - log (sinh (c - t))) / t :=
  symmetric_quotient (f := fun y ↦ log (sinh y)) (f' := fun y ↦ cosh y / sinh y)
    (fun y hy ↦ hasDerivAt_log_sinh (by linarith [hy.1]))
    (strictConvexOn_coth.subset (fun y hy ↦ mem_Ioi.2 (by linarith [hy.1])) (convex_Ioo _ _))

theorem sq_mul_logSinh_symmetric_quotient (c : ℝ) :
    StrictMonoOn (fun t ↦ ((c + t) ^ 2 * log (sinh (c + t)) - (c - t) ^ 2 * log (sinh (c - t))) / t)
      (Ioo 0 c) ∧
      ∀ t ∈ Ioo 0 c, 2 * (2 * c * log (sinh c) + c ^ 2 * (cosh c / sinh c)) <
        ((c + t) ^ 2 * log (sinh (c + t)) - (c - t) ^ 2 * log (sinh (c - t))) / t :=
  symmetric_quotient (f := fun y ↦ y ^ 2 * log (sinh y))
    (f' := fun y ↦ 2 * y * log (sinh y) + y ^ 2 * (cosh y / sinh y))
    (fun y hy ↦ hasDerivAt_sq_mul_log_sinh (by linarith [hy.1]))
    (strictConvexOn_deriv_sq_mul_log_sinh.subset (fun y hy ↦ mem_Ioi.2 (by linarith [hy.1]))
      (convex_Ioo _ _))

theorem critical_function_div_lt {c τ₁ τ₂ : ℝ} (hc : 0 < c) (h1 : 0 < τ₁) (h12 : τ₁ < τ₂)
    (h2 : τ₂ < 1) :
    ((1 + τ₂) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 + τ₂) * c))) -
        (1 - τ₂) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 - τ₂) * c)))) / τ₂ <
      ((1 + τ₁) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 + τ₁) * c))) -
        (1 - τ₁) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 - τ₁) * c)))) / τ₁ := by
  have key : ∀ τ : ℝ, 0 < τ →
      ((1 + τ) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 + τ) * c))) -
        (1 - τ) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 - τ) * c)))) / τ =
      4 * (log (sinh (2 * c)) - log 2) - ((c + τ * c) ^ 2 * log (sinh (c + τ * c)) -
        (c - τ * c) ^ 2 * log (sinh (c - τ * c))) / (τ * c) / c := by
    intro τ hτ
    rw [show c + τ * c = (1 + τ) * c by ring, show c - τ * c = (1 - τ) * c by ring]
    field_simp
    ring
  rw [key τ₂ (h1.trans h12), key τ₁ h1]
  have hm := (sq_mul_logSinh_symmetric_quotient c).1
    ⟨mul_pos h1 hc, by nlinarith⟩ ⟨mul_pos (h1.trans h12) hc, by nlinarith⟩
    (mul_lt_mul_of_pos_right h12 hc)
  simp only at hm
  have := div_lt_div_of_pos_right hm hc
  linarith

theorem mixture_ratio_lt {c τ₁ τ₂ : ℝ} (hc : 0 < c) (h1 : 0 < τ₁) (h12 : τ₁ < τ₂)
    (h2 : τ₂ < 1) :
    (log (sinh ((1 + τ₁) * c)) - log (sinh ((1 - τ₁) * c))) / (2 * τ₁) <
      (log (sinh ((1 + τ₂) * c)) - log (sinh ((1 - τ₂) * c))) / (2 * τ₂) := by
  have key : ∀ τ : ℝ, 0 < τ →
      (log (sinh ((1 + τ) * c)) - log (sinh ((1 - τ) * c))) / (2 * τ) =
      c * ((log (sinh (c + τ * c)) - log (sinh (c - τ * c))) / (τ * c)) / 2 := by
    intro τ hτ
    rw [show c + τ * c = (1 + τ) * c by ring, show c - τ * c = (1 - τ) * c by ring]
    field_simp
  rw [key τ₂ (h1.trans h12), key τ₁ h1]
  have hm := (logSinh_symmetric_quotient c).1
    ⟨mul_pos h1 hc, by nlinarith⟩ ⟨mul_pos (h1.trans h12) hc, by nlinarith⟩
    (mul_lt_mul_of_pos_right h12 hc)
  simp only at hm
  have := mul_lt_mul_of_pos_left hm hc
  linarith

theorem hasDerivAt_log_sinh_mul {k c : ℝ} (hkc : 0 < k * c) :
    HasDerivAt (fun c ↦ log (sinh (k * c))) (k * (cosh (k * c) / sinh (k * c))) c := by
  have h := (hasDerivAt_log_sinh hkc).comp c ((hasDerivAt_id' c).const_mul k)
  exact h.congr_deriv (by ring)

theorem monotoneOn_critical_function {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    MonotoneOn (fun c ↦ (1 + τ) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 + τ) * c))) -
      (1 - τ) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 - τ) * c)))) (Ioi 0) := by
  have hd : ∀ c ∈ Ioi (0 : ℝ), HasDerivAt
      (fun c ↦ (1 + τ) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 + τ) * c))) -
        (1 - τ) ^ 2 * (log (sinh (2 * c)) - log 2 - log (sinh ((1 - τ) * c))))
      ((1 + τ) ^ 2 * (2 * (cosh (2 * c) / sinh (2 * c)) -
          (1 + τ) * (cosh ((1 + τ) * c) / sinh ((1 + τ) * c))) -
        (1 - τ) ^ 2 * (2 * (cosh (2 * c) / sinh (2 * c)) -
          (1 - τ) * (cosh ((1 - τ) * c) / sinh ((1 - τ) * c)))) c := by
    intro c hc
    have hc : 0 < c := hc
    have e2 := hasDerivAt_log_sinh_mul (k := 2) (c := c) (by positivity)
    have ep := hasDerivAt_log_sinh_mul (k := 1 + τ) (c := c) (by nlinarith)
    have em := hasDerivAt_log_sinh_mul (k := 1 - τ) (c := c) (by nlinarith)
    have h := (((e2.sub_const (log 2)).sub ep).const_mul ((1 + τ) ^ 2)).sub
      (((e2.sub_const (log 2)).sub em).const_mul ((1 - τ) ^ 2))
    exact h
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun c hc ↦ (hd c hc).continuousAt.continuousWithinAt)
    (fun c hc ↦ (hd c (interior_subset hc)).differentiableAt.differentiableWithinAt)
    fun c hc ↦ ?_
  rw [interior_Ioi] at hc
  have hc : 0 < c := hc
  rw [(hd c hc).deriv]
  have hp : 0 < (1 + τ) * c := by nlinarith
  have hm : 0 < (1 - τ) * c := by nlinarith
  have hpm : (1 + τ) * c < 2 * c := by nlinarith
  have hmm : (1 - τ) * c < 2 * c := by nlinarith
  have hα := strictMonoOn_mul_coth (mem_Ioi.2 hp) (mem_Ioi.2 (by positivity : (0 : ℝ) < 2 * c)) hpm
  have hβ := strictMonoOn_mul_coth (mem_Ioi.2 hm) (mem_Ioi.2 (by positivity : (0 : ℝ) < 2 * c)) hmm
  simp only at hα hβ
  have hsec := convexOn_mul_coth.secant_mono (mem_Ioi.2 (by positivity : (0 : ℝ) < 2 * c))
    (mem_Ioi.2 hm) (mem_Ioi.2 hp) hmm.ne hpm.ne (by nlinarith)
  rw [show (1 - τ) * c - 2 * c = -((1 + τ) * c) by ring,
    show (1 + τ) * c - 2 * c = -((1 - τ) * c) by ring, div_neg, div_neg, neg_le_neg_iff,
    div_le_div_iff₀ hm hp] at hsec
  have hcd : c * ((1 + τ) ^ 2 * (2 * (cosh (2 * c) / sinh (2 * c)) -
          (1 + τ) * (cosh ((1 + τ) * c) / sinh ((1 + τ) * c))) -
        (1 - τ) ^ 2 * (2 * (cosh (2 * c) / sinh (2 * c)) -
          (1 - τ) * (cosh ((1 - τ) * c) / sinh ((1 - τ) * c)))) =
      (1 + τ) ^ 2 * (2 * c * cosh (2 * c) / sinh (2 * c) -
          (1 + τ) * c * cosh ((1 + τ) * c) / sinh ((1 + τ) * c)) -
        (1 - τ) ^ 2 * (2 * c * cosh (2 * c) / sinh (2 * c) -
          (1 - τ) * c * cosh ((1 - τ) * c) / sinh ((1 - τ) * c)) := by ring
  have hsec' : (1 - τ) * (2 * c * cosh (2 * c) / sinh (2 * c) -
      (1 - τ) * c * cosh ((1 - τ) * c) / sinh ((1 - τ) * c)) ≤
      (1 + τ) * (2 * c * cosh (2 * c) / sinh (2 * c) -
        (1 + τ) * c * cosh ((1 + τ) * c) / sinh ((1 + τ) * c)) := by
    have : c * ((1 - τ) * (2 * c * cosh (2 * c) / sinh (2 * c) -
      (1 - τ) * c * cosh ((1 - τ) * c) / sinh ((1 - τ) * c))) ≤
      c * ((1 + τ) * (2 * c * cosh (2 * c) / sinh (2 * c) -
        (1 + τ) * c * cosh ((1 + τ) * c) / sinh ((1 + τ) * c))) := by nlinarith
    exact le_of_mul_le_mul_left this hc
  have hpos : 0 ≤ c * ((1 + τ) ^ 2 * (2 * (cosh (2 * c) / sinh (2 * c)) -
          (1 + τ) * (cosh ((1 + τ) * c) / sinh ((1 + τ) * c))) -
        (1 - τ) ^ 2 * (2 * (cosh (2 * c) / sinh (2 * c)) -
          (1 - τ) * (cosh ((1 - τ) * c) / sinh ((1 - τ) * c)))) := by
    rw [hcd]
    nlinarith [mul_le_mul_of_nonneg_left hsec' (by linarith : (0 : ℝ) ≤ 1 + τ),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ) (sub_nonneg.2 hβ.le)) h0.le]
  exact (mul_nonneg_iff_of_pos_left hc).1 hpos

theorem monotoneOn_mixture_ratio {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    MonotoneOn (fun c ↦ (log (sinh ((1 + τ) * c)) - log (sinh ((1 - τ) * c))) / (2 * τ))
      (Ioi 0) := by
  have hd : ∀ c ∈ Ioi (0 : ℝ), HasDerivAt
      (fun c ↦ (log (sinh ((1 + τ) * c)) - log (sinh ((1 - τ) * c))) / (2 * τ))
      (((1 + τ) * (cosh ((1 + τ) * c) / sinh ((1 + τ) * c)) -
        (1 - τ) * (cosh ((1 - τ) * c) / sinh ((1 - τ) * c))) / (2 * τ)) c := by
    intro c hc
    have hc : 0 < c := hc
    exact ((hasDerivAt_log_sinh_mul (k := 1 + τ) (c := c) (by nlinarith)).sub
      (hasDerivAt_log_sinh_mul (k := 1 - τ) (c := c) (by nlinarith))).div_const (2 * τ)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun c hc ↦ (hd c hc).continuousAt.continuousWithinAt)
    (fun c hc ↦ (hd c (interior_subset hc)).differentiableAt.differentiableWithinAt)
    fun c hc ↦ ?_
  rw [interior_Ioi] at hc
  have hc : 0 < c := hc
  rw [(hd c hc).deriv]
  have hp : 0 < (1 + τ) * c := by nlinarith
  have hm : 0 < (1 - τ) * c := by nlinarith
  have hlt := strictMonoOn_mul_coth (mem_Ioi.2 hm) (mem_Ioi.2 hp) (by nlinarith)
  simp only at hlt
  apply div_nonneg _ (by positivity)
  have hcd : c * ((1 + τ) * (cosh ((1 + τ) * c) / sinh ((1 + τ) * c)) -
        (1 - τ) * (cosh ((1 - τ) * c) / sinh ((1 - τ) * c))) =
      (1 + τ) * c * cosh ((1 + τ) * c) / sinh ((1 + τ) * c) -
        (1 - τ) * c * cosh ((1 - τ) * c) / sinh ((1 - τ) * c) := by ring
  refine (mul_nonneg_iff_of_pos_left hc).1 ?_
  rw [hcd]
  linarith

theorem root_sum_ne_zero {z : ℝ} (hz : 0 < z) (hroot : 2 * log (cosh z) = z / tanh z) {a : ℝ}
    (ha : 0 < a) (haz : a ≤ √(2 * log (cosh z))) {h : ℝ} (hh : h ∈ Ioo 0 a) :
    positiveRoot a h + negativeRoot a h ≠ 0 := by
  intro hσ
  obtain ⟨c, τ, hc, hτ, hτ1, -, hH, hR⟩ := root_sum_zero_critical ha hh hσ
  have ht : τ * c ∈ Ioo 0 c := ⟨mul_pos hτ hc, by nlinarith⟩
  have q1 := (sq_mul_logSinh_symmetric_quotient c).2 (τ * c) ht
  have q2 := (logSinh_symmetric_quotient c).2 (τ * c) ht
  rw [show c + τ * c = (1 + τ) * c by ring, show c - τ * c = (1 - τ) * c by ring] at q1 q2
  have hs : 0 < sinh c := sinh_pos_iff.2 hc
  have hl2 : log (sinh (2 * c)) = log 2 + log (sinh c) + log (cosh c) := by
    rw [sinh_two_mul, log_mul (by positivity) (cosh_pos c).ne', log_mul two_ne_zero hs.ne']
  have e1 : (((1 + τ) * c) ^ 2 * log (sinh ((1 + τ) * c)) -
      ((1 - τ) * c) ^ 2 * log (sinh ((1 - τ) * c))) / (τ * c) =
      4 * c * (log (sinh (2 * c)) - log 2) := by
    rw [div_eq_iff (mul_pos hτ hc).ne']
    linear_combination (-c ^ 2) * hH
  rw [e1, hl2] at q1
  have hg : c * cosh c / sinh c < 2 * log (cosh c) := by
    have : 2 * c * (c * (cosh c / sinh c)) < 2 * c * (2 * log (cosh c)) := by nlinarith
    have := lt_of_mul_lt_mul_left this (by positivity)
    rwa [← mul_div_assoc] at this
  have hzc : z < c := by
    by_contra hcz
    push Not at hcz
    have hle := (strictMonoOn_logCosh_sub.le_iff_le (mem_Ioi.2 hc) (mem_Ioi.2 hz)).2 hcz
    rw [div_tanh_eq] at hroot
    linarith
  have hA := strictMonoOn_mul_coth (mem_Ioi.2 hz) (mem_Ioi.2 hc) hzc
  simp only at hA
  have hRc : c * cosh c / sinh c < a ^ 2 := by
    rw [hR]
    have key : (log (sinh ((1 + τ) * c)) - log (sinh ((1 - τ) * c))) / (2 * τ) =
        c * ((log (sinh ((1 + τ) * c)) - log (sinh ((1 - τ) * c))) / (τ * c)) / 2 := by
      field_simp
    rw [key, mul_div_assoc]
    have := mul_lt_mul_of_pos_left q2 hc
    linarith
  have hX : 0 ≤ 2 * log (cosh z) := by
    rw [hroot, div_tanh_eq]
    exact (div_pos (mul_pos hz (cosh_pos z)) (sinh_pos_iff.2 hz)).le
  have ha2 : a ^ 2 ≤ 2 * log (cosh z) := by
    have := pow_le_pow_left₀ ha.le haz 2
    rwa [sq_sqrt hX] at this
  rw [hroot, div_tanh_eq] at ha2
  linarith

theorem root_sum_zero_not_lt {a h₁ h₂ : ℝ} (ha : 0 < a) (hh₁ : h₁ ∈ Ioo 0 a)
    (hh₂ : h₂ ∈ Ioo 0 a) (h12 : h₁ < h₂) (hσ₁ : positiveRoot a h₁ + negativeRoot a h₁ = 0)
    (hσ₂ : positiveRoot a h₂ + negativeRoot a h₂ = 0) : False := by
  obtain ⟨c₁, τ₁, hc₁, hτ₁, hτ₁1, hh₁τ, hH₁, hR₁⟩ := root_sum_zero_critical ha hh₁ hσ₁
  obtain ⟨c₂, τ₂, hc₂, hτ₂, hτ₂1, hh₂τ, hH₂, hR₂⟩ := root_sum_zero_critical ha hh₂ hσ₂
  have hτ : τ₁ < τ₂ := by
    rw [hh₁τ, hh₂τ] at h12
    exact lt_of_mul_lt_mul_left h12 ha.le
  have hc : c₁ < c₂ := by
    by_contra hle
    push Not at hle
    have hm := monotoneOn_critical_function hτ₂ hτ₂1 (mem_Ioi.2 hc₂) (mem_Ioi.2 hc₁) hle
    simp only at hm
    have hq := critical_function_div_lt hc₁ hτ₁ hτ hτ₂1
    rw [hH₁, zero_div] at hq
    have hneg := (div_neg_iff.1 hq).resolve_left (fun h ↦ (lt_asymm h.2 hτ₂).elim)
    linarith [hneg.1]
  have hm := monotoneOn_mixture_ratio hτ₁ hτ₁1 (mem_Ioi.2 hc₁) (mem_Ioi.2 hc₂) hc.le
  simp only at hm
  have hlt := mixture_ratio_lt hc₂ hτ₁ hτ hτ₂1
  linarith

theorem root_sum_zero_unique {a h₁ h₂ : ℝ} (ha : 0 < a) (hh₁ : h₁ ∈ Ioo 0 a)
    (hh₂ : h₂ ∈ Ioo 0 a) (hσ₁ : positiveRoot a h₁ + negativeRoot a h₁ = 0)
    (hσ₂ : positiveRoot a h₂ + negativeRoot a h₂ = 0) : h₁ = h₂ := by
  rcases lt_trichotomy h₁ h₂ with h | h | h
  · exact (root_sum_zero_not_lt ha hh₁ hh₂ h hσ₁ hσ₂).elim
  · exact h
  · exact (root_sum_zero_not_lt ha hh₂ hh₁ h hσ₂ hσ₁).elim

theorem detection_minimiser {z : ℝ} (hz : 0 < z) (hroot : 2 * log (cosh z) = z / tanh z) :
    (∀ a : ℝ, 0 < a → a ≤ √(2 * log (cosh z)) → ∀ h ∈ Icc 0 a,
      (mixtureDistance a h = minimalMixtureDistance a ↔ h = 0)) ∧
    ∀ a : ℝ, √(2 * log (cosh z)) < a → ∃ h ∈ Ioo 0 a,
      mixtureDistance a h = minimalMixtureDistance a ∧
        ∀ h' ∈ Icc 0 a, mixtureDistance a h' = minimalMixtureDistance a → h' = h :=
  detection_minimiser_of_root_sum hz hroot
    (fun _ ha haz _ hh ↦ root_sum_ne_zero hz hroot ha haz hh)
    (fun _ ha _ hh _ hh' e e' ↦ root_sum_zero_unique ((sqrt_nonneg _).trans_lt ha) hh hh' e e')

end B0142
