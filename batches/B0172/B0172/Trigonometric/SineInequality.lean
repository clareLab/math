module

public import B0172.Trigonometric.Taylor
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0172

open Real Set

theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {a c : ℝ}
    (hac : a ≤ c) (hf' : ∀ y ∈ Ioo a c, 0 ≤ f' y) : f a ≤ f c :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a c)
    (fun y _ ↦ (hf y).continuousAt.continuousWithinAt) (fun y _ ↦ (hf y).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hf') (left_mem_Icc.2 hac) (right_mem_Icc.2 hac) hac

theorem hasDerivAt_sin_pow_three_mul_cos (x : ℝ) :
    HasDerivAt (fun y ↦ sin y ^ 3 * cos y) (sin x ^ 2 * (4 * cos x ^ 2 - 1)) x := by
  refine (((hasDerivAt_sin x).pow 3).mul (hasDerivAt_cos x)).congr_deriv ?_
  simp only [Pi.pow_apply]
  linear_combination (-(sin x ^ 2)) * sin_sq_add_cos_sq x

theorem hasDerivAt_sub_sin_mul_cos_sub_sin_pow_six (x : ℝ) :
    HasDerivAt (fun y ↦ 2250 * (y - sin y * cos y) - 929 * π * sin y ^ 6)
      (sin x ^ 2 * (4500 - 5574 * π * (sin x ^ 3 * cos x))) x := by
  refine ((((hasDerivAt_id' x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).const_mul
    2250).sub (((hasDerivAt_sin x).pow 6).const_mul (929 * π))).congr_deriv ?_
  linear_combination (-2250) * sin_sq_add_cos_sq x

theorem monotoneOn_sin_pow_three_mul_cos :
    MonotoneOn (fun y ↦ sin y ^ 3 * cos y) (Icc 0 (π / 3)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun y _ ↦ (hasDerivAt_sin_pow_three_mul_cos y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hasDerivAt_sin_pow_three_mul_cos y).hasDerivWithinAt) ?_
  intro y hy
  rw [interior_Icc] at hy
  have hc : 1 / 2 ≤ cos y := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hy.1.le (by linarith [pi_pos]) hy.2.le
  exact mul_nonneg (sq_nonneg _) (by nlinarith)

theorem antitoneOn_sin_pow_three_mul_cos :
    AntitoneOn (fun y ↦ sin y ^ 3 * cos y) (Icc (π / 3) (π / 2)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun y _ ↦ (hasDerivAt_sin_pow_three_mul_cos y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hasDerivAt_sin_pow_three_mul_cos y).hasDerivWithinAt) ?_
  intro y hy
  rw [interior_Icc] at hy
  have hc : cos y ≤ 1 / 2 := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos, hy.2])
      hy.1.le
  have hc0 : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hy.1], hy.2.le⟩
  nlinarith [mul_nonneg (sq_nonneg (sin y)) (by nlinarith : (0 : ℝ) ≤ 1 - 4 * cos y ^ 2)]

theorem pow_three_mul_le_pow_three_mul {s c S C : ℝ} (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hs : s ≤ S)
    (hc : c ≤ C) : s ^ 3 * c ≤ S ^ 3 * C :=
  mul_le_mul (pow_le_pow_left₀ hs0 hs 3) hc hc0 (pow_nonneg (hs0.trans hs) 3)

theorem sin_pow_six_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ π / 2) :
    929 * π * sin b ^ 6 ≤ 2250 * (b - sin b * cos b) := by
  set h : ℝ → ℝ := fun y ↦ 2250 * (y - sin y * cos y) - 929 * π * sin y ^ 6 with hh
  set u : ℝ → ℝ := fun y ↦ sin y ^ 3 * cos y with hu
  suffices hfin : 0 ≤ h b by
    simp only [hh] at hfin
    linarith
  have hd : ∀ x, HasDerivAt h (sin x ^ 2 * (4500 - 5574 * π * u x)) x :=
    hasDerivAt_sub_sin_mul_cos_sub_sin_pow_six
  have hmono : MonotoneOn u (Icc 0 (π / 3)) := monotoneOn_sin_pow_three_mul_cos
  have hanti : AntitoneOn u (Icc (π / 3) (π / 2)) := antitoneOn_sin_pow_three_mul_cos
  clear_value h u
  have hpi0 := pi_gt_d6
  have hpi1 := pi_lt_d6
  set L : ℝ := 63 / 50 with hL
  set R : ℝ := 32 / 25 with hR
  clear_value L R
  have hL3 : π / 3 ≤ L := by rw [hL]; linarith
  have hLR : L ≤ R := by rw [hL, hR]; norm_num
  have hR2 : R ≤ π / 2 := by rw [hR]; linarith
  have hL0 : (0 : ℝ) ≤ L := by rw [hL]; norm_num
  have hR0 : (0 : ℝ) ≤ R := by rw [hR]; norm_num
  have hsL0 : (952068 / 10 ^ 6 : ℝ) ≤ sin L :=
    le_trans (by rw [hL]; norm_num) (sin_taylor_seven_le hL0)
  have hsL1 : sin L ≤ 952091 / 10 ^ 6 :=
    le_trans (sin_le_taylor_nine hL0) (by rw [hL]; norm_num)
  have hcL0 : (305662 / 10 ^ 6 : ℝ) ≤ cos L :=
    le_trans (by rw [hL]; norm_num) (cos_taylor_six_le hL0)
  have hcL1 : cos L ≤ 305820 / 10 ^ 6 :=
    le_trans (cos_le_taylor_eight hL0) (by rw [hL]; norm_num)
  have hsR1 : sin R ≤ 958020 / 10 ^ 6 :=
    le_trans (sin_le_taylor_nine hR0) (by rw [hR]; norm_num)
  have hcR1 : cos R ≤ 286720 / 10 ^ 6 :=
    le_trans (cos_le_taylor_eight hR0) (by rw [hR]; norm_num)
  have hsR0 : 0 ≤ sin R := sin_nonneg_of_nonneg_of_le_pi hR0 (by linarith [pi_pos])
  have hcR0 : 0 ≤ cos R := cos_nonneg_of_mem_Icc ⟨by linarith, hR2⟩
  have hsL : 0 ≤ sin L := sin_nonneg_of_nonneg_of_le_pi hL0 (by linarith [pi_pos])
  have hcL : 0 ≤ cos L := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hN1 : 4500 ≤ 5574 * π * u L := by
    have e := pow_three_mul_le_pow_three_mul (by norm_num) (by norm_num) hsL0 hcL0
    have e' : (4500 : ℝ) ≤ 5574 * 3.141592 * ((952068 / 10 ^ 6) ^ 3 * (305662 / 10 ^ 6)) := by
      norm_num
    have e'' : 5574 * 3.141592 * ((952068 / 10 ^ 6 : ℝ) ^ 3 * (305662 / 10 ^ 6)) ≤
        5574 * π * (sin L ^ 3 * cos L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpi0.le (by norm_num)) e (by norm_num)
        (by positivity)
    simp only [hu]
    linarith
  have hN2 : 5574 * π * u R ≤ 4500 := by
    have e := pow_three_mul_le_pow_three_mul hsR0 hcR0 hsR1 hcR1
    have e' : 5574 * 3.141593 * ((958020 / 10 ^ 6 : ℝ) ^ 3 * (286720 / 10 ^ 6)) ≤ 4500 := by
      norm_num
    have e'' : 5574 * π * (sin R ^ 3 * cos R) ≤
        5574 * 3.141593 * ((958020 / 10 ^ 6 : ℝ) ^ 3 * (286720 / 10 ^ 6)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpi1.le (by norm_num)) e
        (mul_nonneg (pow_nonneg hsR0 3) hcR0) (by norm_num)
    simp only [hu]
    linarith
  have hN3 : (R - L) * (5574 * π * u L - 4500) ≤ h L := by
    have e1 : sin L * cos L ≤ 952091 / 10 ^ 6 * (305820 / 10 ^ 6) :=
      mul_le_mul hsL1 hcL1 hcL (by norm_num)
    have e2 : π * sin L ^ 6 ≤ 3.141593 * (952091 / 10 ^ 6) ^ 6 :=
      mul_le_mul hpi1.le (pow_le_pow_left₀ hsL hsL1 6) (pow_nonneg hsL 6) (by norm_num)
    have e3 : π * (sin L ^ 3 * cos L) ≤
        3.141593 * ((952091 / 10 ^ 6) ^ 3 * (305820 / 10 ^ 6)) :=
      mul_le_mul hpi1.le (pow_three_mul_le_pow_three_mul hsL hcL hsL1 hcL1)
        (mul_nonneg (pow_nonneg hsL 3) hcL) (by norm_num)
    have e4 : (R - L) * (5574 * (3.141593 * ((952091 / 10 ^ 6) ^ 3 * (305820 / 10 ^ 6))) -
        4500) ≤ 2250 * (L - 952091 / 10 ^ 6 * (305820 / 10 ^ 6)) -
          929 * (3.141593 * (952091 / 10 ^ 6) ^ 6) := by
      rw [hL, hR]
      norm_num
    have hRL : 0 ≤ R - L := by linarith
    have e5 := mul_le_mul_of_nonneg_left e3 hRL
    simp only [hh, hu]
    linarith
  have hM : 0 ≤ 5574 * π * u L - 4500 := by linarith
  have hmid : ∀ y ∈ Icc L R, 0 ≤ h y := by
    intro y hy
    have hg := le_of_hasDerivAt_nonneg (f := fun z ↦ h z + (5574 * π * u L - 4500) * z)
      (f' := fun z ↦ sin z ^ 2 * (4500 - 5574 * π * u z) + (5574 * π * u L - 4500))
      (fun x ↦ (hd x).add ((hasDerivAt_id' x).const_mul _ |>.congr_deriv (mul_one _)))
      hy.1 (fun z hz ↦ by
        have huz : u z ≤ u L :=
          hanti ⟨hL3, by linarith⟩ ⟨by linarith [hz.1], by linarith [hz.2, hy.2]⟩ hz.1.le
        have h1 : sin z ^ 2 * (5574 * π * u z) ≤ sin z ^ 2 * (5574 * π * u L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huz (by positivity))
            (sq_nonneg _)
        have h2 : 0 ≤ (1 - sin z ^ 2) * (5574 * π * u L - 4500) :=
          mul_nonneg (by nlinarith [sin_sq_le_one z]) hM
        linarith)
    beta_reduce at hg
    nlinarith [mul_nonneg hM (sub_nonneg.2 hy.2)]
  rcases le_total b L with hbL | hbL
  · have hhL := hmid L ⟨le_rfl, hLR⟩
    by_cases hc : b ≤ π / 3 ∧ 5574 * π * u b ≤ 4500
    · have h0 : h 0 = 0 := by simp [hh]
      have := le_of_hasDerivAt_nonneg hd hb0 (fun y hy ↦ by
        have huy : u y ≤ u b := hmono ⟨hy.1.le, by linarith [hy.2, hc.1]⟩ ⟨hb0, hc.1⟩ hy.2.le
        have : 5574 * π * u y ≤ 5574 * π * u b :=
          mul_le_mul_of_nonneg_left huy (by positivity)
        exact mul_nonneg (sq_nonneg _) (by linarith [hc.2]))
      linarith
    · have := le_of_hasDerivAt_nonneg (f := fun y ↦ -h y)
        (f' := fun y ↦ -(sin y ^ 2 * (4500 - 5574 * π * u y))) (fun x ↦ (hd x).neg) hbL
        (fun y hy ↦ by
          have hy' : 4500 ≤ 5574 * π * u y := by
            rcases le_total y (π / 3) with hy3 | hy3
            · have hb3 : b ≤ π / 3 := by linarith [hy.1]
              have hub : 4500 < 5574 * π * u b := by
                by_contra hcon
                exact hc ⟨hb3, not_lt.1 hcon⟩
              have huy : u b ≤ u y := hmono ⟨hb0, hb3⟩ ⟨by linarith [hy.1], hy3⟩ hy.1.le
              nlinarith [mul_le_mul_of_nonneg_left huy (by positivity : (0 : ℝ) ≤ 5574 * π)]
            · have huy : u L ≤ u y :=
                hanti ⟨hy3, by linarith [hy.2]⟩ ⟨hL3, by linarith⟩ hy.2.le
              nlinarith [mul_le_mul_of_nonneg_left huy (by positivity : (0 : ℝ) ≤ 5574 * π)]
          nlinarith [sq_nonneg (sin y)])
      beta_reduce at this
      linarith
  rcases le_total b R with hbR | hbR
  · exact hmid b ⟨hbL, hbR⟩
  · have hhR := hmid R ⟨hLR, le_rfl⟩
    have := le_of_hasDerivAt_nonneg hd hbR (fun y hy ↦ by
      have huy : u y ≤ u R :=
        hanti ⟨by linarith, hR2⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy.1.le
      have : 5574 * π * u y ≤ 5574 * π * u R := mul_le_mul_of_nonneg_left huy (by positivity)
      exact mul_nonneg (sq_nonneg _) (by linarith))
    linarith

theorem cos_pow_six_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) :
    929 * π * cos a ^ 6 ≤ 2250 * (π / 2 - a - sin a * cos a) := by
  have h := sin_pow_six_le (b := π / 2 - a) (by linarith) (by linarith)
  rw [sin_pi_div_two_sub, cos_pi_div_two_sub] at h
  linarith

end B0172
