module

public import B0142.Detection.Roots

@[expose] public section

namespace B0142

open Real Set

theorem positiveRoot_le {a h : ℝ} (ha : 0 < a) (hh : h ∈ Ioo 0 a) :
    positiveRoot a h ≤ (1 + 2 * a ^ 2) / a := by
  have hh' : |h| < a := abs_lt.2 ⟨by linarith [hh.1], hh.2⟩
  obtain ⟨hs, hs1⟩ := positiveRoot_spec ha hh'
  set s := positiveRoot a h
  unfold mixtureDensity at hs1
  have e2 := exp_pos ((h - a) * s - (h - a) ^ 2 / 2)
  have e1 : exp ((h + a) * s - (h + a) ^ 2 / 2) ≤ 2 := by linarith
  have t1 := add_one_le_exp ((h + a) * s - (h + a) ^ 2 / 2)
  have hu : a ≤ h + a := by linarith [hh.1]
  rw [le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_left hu hs.le, hh.1, hh.2,
    mul_pos (by linarith [hh.2] : (0 : ℝ) < 2 * a - (h + a))
      (by linarith [hh.1] : (0 : ℝ) < 2 * a + (h + a))]

theorem negativeRoot_le {a h : ℝ} (ha : 0 < a) (hh : h ∈ Ioo 0 a) :
    (a - h) * negativeRoot a h ≤ -log (2 - exp (-(a ^ 2 / 2))) := by
  have hh' : |h| < a := abs_lt.2 ⟨by linarith [hh.1], hh.2⟩
  obtain ⟨hr, hr1⟩ := negativeRoot_spec ha hh'
  set r := negativeRoot a h
  unfold mixtureDensity at hr1
  have hc0 : exp (-(a ^ 2 / 2)) < 1 := (exp_lt_exp.2 (by nlinarith)).trans_eq exp_zero
  have e1 : exp ((h + a) * r - (h + a) ^ 2 / 2) ≤ exp (-(a ^ 2 / 2)) :=
    exp_le_exp.2 (by
      nlinarith [hh.1, mul_neg_of_pos_of_neg (by linarith [hh.1] : 0 < h + a) hr])
  have e2 : 2 - exp (-(a ^ 2 / 2)) ≤ exp ((h - a) * r - (h - a) ^ 2 / 2) := by linarith
  have hpos : 0 < 2 - exp (-(a ^ 2 / 2)) := by linarith
  have l := (log_le_iff_le_exp hpos).2 e2
  nlinarith [sq_nonneg (h - a)]

theorem exists_root_sum_neg {a : ℝ} (ha : 0 < a) :
    ∃ h₁ ∈ Ioo 0 a, ∀ h ∈ Ioo h₁ a, positiveRoot a h + negativeRoot a h < 0 := by
  set c := log (2 - exp (-(a ^ 2 / 2)))
  have hc0 : exp (-(a ^ 2 / 2)) < 1 := (exp_lt_exp.2 (by nlinarith)).trans_eq exp_zero
  have hc : 0 < c := log_pos (by linarith)
  set K := (1 + 2 * a ^ 2) / a
  have hK : 0 < K := by positivity
  set η := min (a / 2) (c / (2 * K))
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hηa : η ≤ a / 2 := min_le_left _ _
  have hηc : η ≤ c / (2 * K) := min_le_right _ _
  refine ⟨a - η, ⟨by linarith, by linarith⟩, fun h hh ↦ ?_⟩
  have hh0 : h ∈ Ioo 0 a := ⟨by linarith [hh.1], hh.2⟩
  have h1 := positiveRoot_le ha hh0
  have h2 := negativeRoot_le ha hh0
  have hv : 0 < a - h := by linarith [hh.2]
  have hvη : a - h < η := by linarith [hh.1]
  have h3 : (a - h) * K < c := by
    calc (a - h) * K < η * K := mul_lt_mul_of_pos_right hvη hK
      _ ≤ c / (2 * K) * K := mul_le_mul_of_nonneg_right hηc hK.le
      _ = c / 2 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hK.ne']
      _ < c := by linarith
  have h4 : (a - h) * (positiveRoot a h + negativeRoot a h) < 0 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hv.le]
  by_contra hc'
  push Not at hc'
  nlinarith [mul_nonneg hv.le hc']

end B0142
