module

public import B0129.RayUnionIntervalConstant
public import B0129.Statements.Main
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace B0129

open MeasureTheory Real Set Filter Topology
open B0070

theorem rayUnionInterval_ratio_eq_integral {t w : ℝ} (ht : 0 < t) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    (noiseStability (1 - w) (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability (1 - w) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √w =
      ∫ u in (0 : ℝ)..1, 1 / √u * (exp (-t ^ 2 / (2 - w * u)) / (π * √(2 - w * u)) -
        (2 * exp (-t ^ 2 / (2 * (w * u) * (2 - w * u))) - exp (-t ^ 2 / (w * u))) /
          (π * √(2 - w * u))) := by
  rw [rayUnionInterval_deficit_eq_integral_inv_sqrt ht hw0 hw1]
  set G : ℝ → ℝ := fun v ↦ exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) -
    (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v))
  have h := intervalIntegral.integral_comp_mul_left (fun v ↦ 1 / √v * G v) (a := 0) (b := 1)
    hw0.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have hs := Real.sqrt_pos.2 hw0
  have h2 : ∫ u in (0 : ℝ)..1, 1 / √(w * u) * G (w * u) =
      1 / √w * ∫ u in (0 : ℝ)..1, 1 / √u * G (w * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [Real.sqrt_mul hw0.le]
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]
      simp
    · have := Real.sqrt_pos.2 h0
      field_simp
  have h3 : ∫ v in (0 : ℝ)..w, 1 / √v * G v = w * (1 / √w * ∫ u in (0 : ℝ)..1,
      1 / √u * G (w * u)) := by
    rw [← h2, h, ← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul]
  rw [h3]
  have hss : √w * √w = w := Real.mul_self_sqrt hw0.le
  calc w * (1 / √w * ∫ u in (0 : ℝ)..1, 1 / √u * G (w * u)) / √w =
      w / (√w * √w) * ∫ u in (0 : ℝ)..1, 1 / √u * G (w * u) := by ring
    _ = ∫ u in (0 : ℝ)..1, 1 / √u * G (w * u) := by rw [hss, div_self hw0.ne', one_mul]

theorem rayUnionInterval_kernel_hasDerivAt (t : ℝ) {v : ℝ} (hv0 : 0 < v) (hv2 : v < 2) :
    HasDerivAt (fun v ↦ exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) -
        (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)))
      ((exp (-t ^ 2 / (2 - v)) * (-t ^ 2 / (2 - v) ^ 2) -
          2 * (exp (-t ^ 2 / (2 * v * (2 - v))) * (t ^ 2 * (4 - 4 * v) / (2 * v * (2 - v)) ^ 2)) +
          exp (-t ^ 2 / v) * (t ^ 2 / v ^ 2) +
          (exp (-t ^ 2 / (2 - v)) - 2 * exp (-t ^ 2 / (2 * v * (2 - v))) + exp (-t ^ 2 / v)) /
            (2 - v) / 2) * exp (-log (2 - v) / 2) / π) v := by
  have hu : (2 : ℝ) - v ≠ 0 := by linarith
  have hd : (2 : ℝ) * v * (2 - v) ≠ 0 := by
    have : 0 < 2 - v := by linarith
    positivity
  have h1 : HasDerivAt (fun v : ℝ ↦ 2 - v) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 2
  have ha : HasDerivAt (fun v ↦ -t ^ 2 / (2 - v)) (-t ^ 2 / (2 - v) ^ 2) v :=
    ((hasDerivAt_const v (-t ^ 2)).div h1 hu).congr_deriv (by ring)
  have h2 : HasDerivAt (fun v : ℝ ↦ 2 * v * (2 - v)) (2 * 1 * (2 - v) + 2 * v * (-1)) v :=
    ((hasDerivAt_id' v).const_mul 2).mul h1
  have hα : HasDerivAt (fun v ↦ -t ^ 2 / (2 * v * (2 - v)))
      (t ^ 2 * (4 - 4 * v) / (2 * v * (2 - v)) ^ 2) v :=
    ((hasDerivAt_const v (-t ^ 2)).div h2 hd).congr_deriv (by ring)
  have hβ : HasDerivAt (fun v ↦ -t ^ 2 / v) (t ^ 2 / v ^ 2) v :=
    ((hasDerivAt_const v (-t ^ 2)).div (hasDerivAt_id' v) hv0.ne').congr_deriv (by ring)
  have hl : HasDerivAt (fun v ↦ -log (2 - v) / 2) (1 / (2 - v) / 2) v := by
    have h := (h1.log hu).const_mul (-1 / 2)
    convert h using 1
    · funext y
      ring
    · ring
  have hE := hl.exp
  have hN := ((ha.exp.sub (hα.exp.const_mul 2)).add hβ.exp).mul hE
  refine (hN.div_const π).congr_deriv
    (by simp only [Pi.add_apply, Pi.sub_apply]; ring) |>.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hv2] with x hx
  have hx2 : (0 : ℝ) < 2 - x := by linarith [mem_Iio.1 hx]
  have e : exp (-log (2 - x) / 2) = (√(2 - x))⁻¹ := by
    rw [sqrt_eq_exp_log_div_two hx2, ← Real.exp_neg]
    congr 1
    ring
  simp only [e, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

theorem exp_seven_le : exp 7 ≤ 2048 := by
  have h : exp 1 ^ 7 < 2.7182818286 ^ 7 :=
    pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
  rw [exp_one_pow] at h
  norm_num at h
  linarith

theorem sq_mul_exp_neg_le {y : ℝ} (hy : 7 ≤ y) : y ^ 2 * exp (-y) ≤ 1 / 2 := by
  have h4 := pow_div_factorial_le_exp (x := _) (show 0 ≤ y by linarith) 4
  norm_num [Nat.factorial] at h4
  have h49 : 49 ≤ y ^ 2 := by nlinarith
  have hk : 2 * y ^ 2 ≤ exp y := by
    nlinarith [mul_le_mul_of_nonneg_left h49 (sq_nonneg y)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos y)]
  linarith

theorem cube_le_exp_half {y : ℝ} (hy : 24 ≤ y) : y ^ 3 ≤ 16 * exp (y / 2) := by
  have h4 := pow_div_factorial_le_exp (x := _) (show 0 ≤ y / 2 by linarith) 4
  norm_num [Nat.factorial] at h4
  have h3 : 0 ≤ y ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hy h3]

theorem rayUnionInterval_kernel_deriv_pos {t v : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hv0 : 0 < v)
    (hv1 : v ≤ 1 - t ^ 2) (hv2 : v ≤ t ^ 2 / (8 * log (512 / (t ^ 2 * (1 - t ^ 2))))) :
    0 < exp (-t ^ 2 / (2 - v)) * (-t ^ 2 / (2 - v) ^ 2) -
          2 * (exp (-t ^ 2 / (2 * v * (2 - v))) * (t ^ 2 * (4 - 4 * v) / (2 * v * (2 - v)) ^ 2)) +
          exp (-t ^ 2 / v) * (t ^ 2 / v ^ 2) +
          (exp (-t ^ 2 / (2 - v)) - 2 * exp (-t ^ 2 / (2 * v * (2 - v))) + exp (-t ^ 2 / v)) /
            (2 - v) / 2 := by
  set A := exp (-t ^ 2 / (2 - v))
  set B := exp (-t ^ 2 / (2 * v * (2 - v)))
  set C := exp (-t ^ 2 / v)
  set u := 2 - v with hu
  set q := t ^ 2 * (1 - t ^ 2) with hq
  have ht2 : 0 < t ^ 2 := by positivity
  have ht21 : t ^ 2 < 1 := by nlinarith
  have hq0 : 0 < q := by positivity
  have hq4 : q ≤ 1 / 4 := by nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]
  set z := 512 / q with hz
  have hz0 : 0 < z := by positivity
  have hz1 : 2048 ≤ z := by rw [hz, le_div_iff₀ hq0]; nlinarith
  set Lg := log z with hLg
  have hL7 : 7 ≤ Lg := (Real.le_log_iff_exp_le hz0).2 (exp_seven_le.trans hz1)
  have hv8 : v ≤ 1 / 8 := by
    refine hv2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hu1 : 15 / 8 ≤ u := by rw [hu]; linarith
  have hu2 : u ≤ 2 := by rw [hu]; linarith
  set y := t ^ 2 / (8 * v) with hy
  have hyv : 8 * y * v = t ^ 2 := by rw [hy]; field_simp
  have hLy : Lg ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Lg)).1 hv2
    linarith
  have hy7 : 7 ≤ y := hL7.trans hLy
  have hy0 : 0 < y := by linarith
  set E := exp (-y) with hE
  have hE0 : 0 < E := exp_pos _
  have hEq : E ≤ q / 512 := by
    have : E ≤ exp (-Lg) := exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, hLg, Real.exp_log hz0, hz] at this
    rw [inv_div] at this
    exact this
  have hyE : y ^ 2 * E ≤ 1 / 2 := sq_mul_exp_neg_le hy7
  have hB : B ≤ E * E := by
    rw [hE, ← Real.exp_add]
    refine exp_le_exp.2 ?_
    have h := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity : (0 : ℝ) < 2 * v * u)
      (by nlinarith : 2 * v * u ≤ 4 * v)
    have e1 : -y + -y = -(t ^ 2 / (4 * v)) := by rw [hy]; ring
    have e2 : -t ^ 2 / (2 * v * u) = -(t ^ 2 / (2 * v * u)) := by ring
    rw [e1, e2]
    linarith
  have hB0 : 0 < B := exp_pos _
  have hC0 : 0 < C := exp_pos _
  have hA : 1 / 2 ≤ A := by
    have h1 : t ^ 2 / u ≤ 8 / 15 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
    have h3 : exp (-log 2) ≤ A := exp_le_exp.2 (by rw [neg_div]; linarith)
    rw [Real.exp_neg, Real.exp_log two_pos] at h3
    linarith
  have hkA : (1 - t ^ 2) / 8 ≤ -t ^ 2 / u ^ 2 + 1 / (2 * u) := by
    have e : -t ^ 2 / u ^ 2 + 1 / (2 * u) = (u - 2 * t ^ 2) / (2 * u ^ 2) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have h8 : 2 * u ^ 2 ≤ 8 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h8 (by linarith : (0 : ℝ) ≤ 1 - t ^ 2)]
  have hpA : (1 - t ^ 2) / 16 ≤ A * (-t ^ 2 / u ^ 2) + A / (2 * u) := by
    have e : A * (-t ^ 2 / u ^ 2) + A / (2 * u) = A * (-t ^ 2 / u ^ 2 + 1 / (2 * u)) := by ring
    rw [e]
    have h0 : 0 ≤ (1 - t ^ 2) / 8 := by linarith
    linarith [mul_le_mul hA hkA h0 (by linarith)]
  have hr : t ^ 2 * (4 - 4 * v) / (2 * v * u) ^ 2 ≤ t ^ 2 / (3 * v ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 3 ≤ u ^ 2 := by nlinarith
    have k1 := mul_nonneg (mul_nonneg ht2.le (sq_nonneg v)) (sub_nonneg.2 h3)
    have k2 := mul_nonneg (mul_nonneg ht2.le (sq_nonneg v)) hv0.le
    linarith [k1, k2]
  have hBu : B / u ≤ B := div_le_self hB0.le (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * t ^ 2 / (3 * v ^ 2) + 1 := ⟨_, rfl⟩
  have htv : t ^ 2 / v ^ 2 = 64 * (y ^ 2 / t ^ 2) := by
    rw [hy]
    field_simp
    ring
  have hY : 49 ≤ y ^ 2 / t ^ 2 := by
    rw [le_div_iff₀ ht2]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hy7 2
    norm_num at h
    linarith
  have hKY : K ≤ 44 * (y ^ 2 / t ^ 2) := by
    have e : K = 2 / 3 * (t ^ 2 / v ^ 2) + 1 := by rw [hK]; ring
    rw [e, htv]
    linarith
  have hpB : -(B * K) ≤ -2 * (B * (t ^ 2 * (4 - 4 * v) / (2 * v * u) ^ 2)) - B / u := by
    have e : B * K = 2 * (B * (t ^ 2 / (3 * v ^ 2))) + B := by rw [hK]; ring
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hr hB0.le]
  have hBK : B * K ≤ 11 / 256 * (1 - t ^ 2) := by
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have h1 : B * K ≤ E * E * (44 * (y ^ 2 / t ^ 2)) :=
      mul_le_mul hB hKY hK0 (by positivity)
    have h2 : E * E * (44 * (y ^ 2 / t ^ 2)) = 44 * (y ^ 2 * E) * E / t ^ 2 := by ring
    have h3 : 44 * (y ^ 2 * E) * E / t ^ 2 ≤ 44 * (1 / 2) * (q / 512) / t ^ 2 := by
      gcongr
    have h4 : 44 * (1 / 2) * (q / 512) / t ^ 2 = 11 / 256 * (1 - t ^ 2) := by
      rw [hq]
      field_simp
      ring
    linarith
  have hpC : 0 ≤ C * (t ^ 2 / v ^ 2) + C / (2 * u) := by positivity
  have e : A * (-t ^ 2 / u ^ 2) - 2 * (B * (t ^ 2 * (4 - 4 * v) / (2 * v * u) ^ 2)) +
      C * (t ^ 2 / v ^ 2) + (A - 2 * B + C) / u / 2 =
      (A * (-t ^ 2 / u ^ 2) + A / (2 * u)) +
        (-2 * (B * (t ^ 2 * (4 - 4 * v) / (2 * v * u) ^ 2)) - B / u) +
        (C * (t ^ 2 / v ^ 2) + C / (2 * u)) := by
    ring_nf
  rw [e]
  linarith

theorem rayUnionInterval_kernel_deriv_neg {t v : ℝ} (ht : 1 ≤ t) (hv0 : 0 < v)
    (hv1 : v ≤ t ^ 2 / (2 * t ^ 2 + 24)) :
    exp (-t ^ 2 / (2 - v)) * (-t ^ 2 / (2 - v) ^ 2) -
          2 * (exp (-t ^ 2 / (2 * v * (2 - v))) * (t ^ 2 * (4 - 4 * v) / (2 * v * (2 - v)) ^ 2)) +
          exp (-t ^ 2 / v) * (t ^ 2 / v ^ 2) +
          (exp (-t ^ 2 / (2 - v)) - 2 * exp (-t ^ 2 / (2 * v * (2 - v))) + exp (-t ^ 2 / v)) /
            (2 - v) / 2 < 0 := by
  set A := exp (-t ^ 2 / (2 - v))
  set B := exp (-t ^ 2 / (2 * v * (2 - v)))
  set C := exp (-t ^ 2 / v) with hCdef
  set u := 2 - v with hu
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have ht20 : 0 < t ^ 2 := by linarith
  have hv12 : v ≤ 1 / 2 := by
    refine hv1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hu1 : 3 / 2 ≤ u := by rw [hu]; linarith
  have hu2 : u ≤ 2 := by rw [hu]; linarith
  have hu0 : 0 < u := by linarith
  have hA : exp (-(2 * t ^ 2 / 3)) ≤ A := by
    refine exp_le_exp.2 ?_
    have : t ^ 2 / u ≤ 2 * t ^ 2 / 3 := by rw [div_le_iff₀ hu0]; nlinarith
    rw [neg_div]
    linarith
  have hpA : A * (-t ^ 2 / u ^ 2) + A / (2 * u) ≤ -(A * v / 8) := by
    have e : A * (-t ^ 2 / u ^ 2) + A / (2 * u) = A * ((u - 2 * t ^ 2) / (2 * u ^ 2)) := by
      field_simp
      ring
    have hk : (u - 2 * t ^ 2) / (2 * u ^ 2) ≤ -(v / 8) := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : u ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hv0.le]
    rw [e]
    have hA0 : 0 < A := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left hk hA0.le]
  have hB0 : 0 < B := exp_pos _
  have hCB : C ≤ B := by
    refine exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht20.le hv0 (by nlinarith)
  have hmid : -2 * (B * (t ^ 2 * (4 - 4 * v) / (2 * v * u) ^ 2)) + (C - 2 * B) / (2 * u) ≤ 0 := by
    have h1 : 0 ≤ B * (t ^ 2 * (4 - 4 * v) / (2 * v * u) ^ 2) := by
      have : 0 ≤ 4 - 4 * v := by linarith
      positivity
    have h2 : (C - 2 * B) / (2 * u) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  set y := t ^ 2 / v with hy
  have hy24 : 2 * t ^ 2 + 24 ≤ y := by
    rw [hy, le_div_iff₀ hv0]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t ^ 2 + 24)).1 hv1
    linarith
  have hy0 : 0 < y := by linarith
  have hCy : C = exp (-y) := by rw [hCdef, hy, neg_div]
  have hid : t ^ 2 / v ^ 2 = y ^ 3 * v / (t ^ 2) ^ 2 := by
    rw [hy]
    field_simp
  have hy3 := cube_le_exp_half (show 24 ≤ y by linarith)
  have h12 : (128 : ℝ) < exp 12 := by
    have h := pow_div_factorial_le_exp (x := _) (show (0 : ℝ) ≤ 12 by norm_num) 3
    norm_num [Nat.factorial] at h
    linarith
  have hkey : exp (-y) * y ^ 3 < exp (-(2 * t ^ 2 / 3)) / 8 := by
    have h1 : exp (-y) * y ^ 3 ≤ 16 * exp (-(y / 2)) := by
      have : exp (-y) * (16 * exp (y / 2)) = 16 * exp (-(y / 2)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hy3 (exp_pos _).le
    have h2 : exp (-(y / 2)) ≤ exp (-t ^ 2 - 12) := exp_le_exp.2 (by linarith)
    have h3 : exp (-(2 * t ^ 2 / 3)) = exp (-t ^ 2 - 12) * exp (t ^ 2 / 3 + 12) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : exp 12 ≤ exp (t ^ 2 / 3 + 12) := exp_le_exp.2 (by linarith)
    have h5 := exp_pos (-t ^ 2 - 12)
    rw [h3]
    nlinarith [mul_lt_mul_of_pos_left (h12.trans_le h4) h5]
  have hpC : C * (t ^ 2 / v ^ 2) < A * v / 8 := by
    rw [hid, hCy]
    have h1 : exp (-y) * (y ^ 3 * v / (t ^ 2) ^ 2) ≤ exp (-y) * y ^ 3 * v := by
      have h := mul_le_mul_of_nonneg_left
        (div_le_self (by positivity : 0 ≤ y ^ 3 * v) (one_le_pow₀ ht2 : 1 ≤ (t ^ 2) ^ 2))
        (exp_pos (-y)).le
      calc exp (-y) * (y ^ 3 * v / (t ^ 2) ^ 2) ≤ exp (-y) * (y ^ 3 * v) := h
        _ = exp (-y) * y ^ 3 * v := by ring
    have h2 : exp (-y) * y ^ 3 * v < exp (-(2 * t ^ 2 / 3)) / 8 * v :=
      mul_lt_mul_of_pos_right hkey hv0
    have h3 : exp (-(2 * t ^ 2 / 3)) / 8 * v ≤ A * v / 8 := by
      have := mul_le_mul_of_nonneg_right hA hv0.le
      linarith
    linarith
  have e : A * (-t ^ 2 / u ^ 2) - 2 * (B * (t ^ 2 * (4 - 4 * v) / (2 * v * u) ^ 2)) +
      C * (t ^ 2 / v ^ 2) + (A - 2 * B + C) / u / 2 =
      (A * (-t ^ 2 / u ^ 2) + A / (2 * u)) +
        (-2 * (B * (t ^ 2 * (4 - 4 * v) / (2 * v * u) ^ 2)) + (C - 2 * B) / (2 * u)) +
        C * (t ^ 2 / v ^ 2) := by
    ring_nf
  rw [e]
  linarith

theorem abs_rayUnionInterval_kernel_le {t v : ℝ} (ht : 0 < t) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    |exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) -
        (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v))| ≤
      1 / π + 32 / (π * t ^ 4) := by
  have hpi := pi_pos
  obtain ⟨h0, h1⟩ := rayUnionInterval_second_term_bounds ht hv0 hv1
  have hs1 : 1 ≤ √(2 - v) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hg0 : 0 ≤ exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) := by positivity
  have hg1 : exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) ≤ 1 / (π * 1) := by
    refine div_le_div₀ zero_le_one (exp_le_one_iff.2 ?_) (by positivity)
      (mul_le_mul_of_nonneg_left hs1 hpi.le)
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  have hv2 : 32 / (π * t ^ 4) * v ^ 2 ≤ 32 / (π * t ^ 4) := by
    have : v ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ 32 / (π * t ^ 4) := by positivity
    nlinarith
  rw [mul_one] at hg1
  rw [abs_le]
  constructor <;> linarith

theorem integral_inv_sqrt_mul_comp_lt {G : ℝ → ℝ} {M w₁ w₂ : ℝ} (hm : Measurable G)
    (hb : ∀ v ∈ Ioc (0 : ℝ) 1, |G v| ≤ M) (h1 : 0 < w₁) (h1' : w₁ ≤ 1) (h2 : 0 < w₂)
    (h2' : w₂ ≤ 1) (hlt : ∀ u ∈ Ioo (0 : ℝ) 1, G (w₁ * u) < G (w₂ * u)) :
    ∫ u in (0 : ℝ)..1, 1 / √u * G (w₁ * u) < ∫ u in (0 : ℝ)..1, 1 / √u * G (w₂ * u) := by
  have hI : ∀ w, 0 < w → w ≤ 1 →
      IntervalIntegrable (fun u ↦ 1 / √u * G (w * u)) volume 0 1 := by
    intro w hw hw'
    refine intervalIntegrable_inv_sqrt_mul zero_le_one (hm.comp (measurable_const_mul w))
      (M := M) fun u hu ↦ hb _ ⟨mul_pos hw hu.1, ?_⟩
    calc w * u ≤ 1 * 1 := mul_le_mul hw' hu.2 hu.1.le zero_le_one
      _ = 1 := one_mul 1
  rw [← sub_pos, ← intervalIntegral.integral_sub (hI w₂ h2 h2') (hI w₁ h1 h1')]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hI w₂ h2 h2').sub (hI w₁ h1 h1'))
    (fun u hu ↦ ?_) zero_lt_one
  have hs := Real.sqrt_pos.2 hu.1
  rw [← mul_sub]
  exact mul_pos (by positivity) (sub_pos.2 (hlt u hu))

theorem rayUnionInterval_ratio_lt {t w₁ w₂ : ℝ} (ht : 0 < t) (h1 : 0 < w₁) (h1' : w₁ ≤ 1)
    (h2 : 0 < w₂) (h2' : w₂ ≤ 1)
    (hlt : ∀ u ∈ Ioo (0 : ℝ) 1,
      exp (-t ^ 2 / (2 - w₁ * u)) / (π * √(2 - w₁ * u)) -
          (2 * exp (-t ^ 2 / (2 * (w₁ * u) * (2 - w₁ * u))) - exp (-t ^ 2 / (w₁ * u))) /
            (π * √(2 - w₁ * u)) <
        exp (-t ^ 2 / (2 - w₂ * u)) / (π * √(2 - w₂ * u)) -
          (2 * exp (-t ^ 2 / (2 * (w₂ * u) * (2 - w₂ * u))) - exp (-t ^ 2 / (w₂ * u))) /
            (π * √(2 - w₂ * u))) :
    (noiseStability (1 - w₁) (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability (1 - w₁) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √w₁ <
      (noiseStability (1 - w₂) (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability (1 - w₂) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √w₂ := by
  rw [rayUnionInterval_ratio_eq_integral ht h1 h1', rayUnionInterval_ratio_eq_integral ht h2 h2']
  exact integral_inv_sqrt_mul_comp_lt
    (G := fun v ↦ exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) -
      (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)))
    (by fun_prop) (fun v hv ↦ abs_rayUnionInterval_kernel_le ht hv.1 hv.2) h1 h1' h2 h2' hlt

theorem rayUnionInterval_ratio_eq_one_sub {t ρ : ℝ} :
    (noiseStability ρ (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √(1 - ρ) =
      (noiseStability (1 - (1 - ρ)) (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability (1 - (1 - ρ))
          {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) / √(1 - ρ) := by
  rw [sub_sub_cancel]

theorem rayUnionInterval_ratio_strictAntiOn {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    StrictAntiOn (fun ρ ↦
      (noiseStability ρ (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √(1 - ρ))
      (Ico (1 - min (1 - t ^ 2) (t ^ 2 / (8 * log (512 / (t ^ 2 * (1 - t ^ 2)))))) 1) := by
  set W := min (1 - t ^ 2) (t ^ 2 / (8 * log (512 / (t ^ 2 * (1 - t ^ 2))))) with hW
  have hW1 : W ≤ 1 - t ^ 2 := min_le_left _ _
  have hW2 : W ≤ t ^ 2 / (8 * log (512 / (t ^ 2 * (1 - t ^ 2)))) := min_le_right _ _
  have hW : W ≤ 1 := by nlinarith
  set G : ℝ → ℝ := fun v ↦ exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) -
    (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)) with hG
  have hmono : StrictMonoOn G (Ioc 0 W) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 W) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact (rayUnionInterval_kernel_hasDerivAt t hx.1
        (by linarith [hx.2])).continuousAt.continuousWithinAt
    · rw [interior_Ioc] at hx
      rw [(rayUnionInterval_kernel_hasDerivAt t hx.1 (by linarith [hx.2])).deriv]
      have := rayUnionInterval_kernel_deriv_pos ht0 ht1 hx.1 (hx.2.le.trans hW1) (hx.2.le.trans hW2)
      positivity
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hw1 : 0 < 1 - ρ₁ := by linarith [hρ₁.2]
  have hw2 : 0 < 1 - ρ₂ := by linarith [hρ₂.2]
  have hw1' : 1 - ρ₁ ≤ W := by linarith [hρ₁.1]
  have hw2' : 1 - ρ₂ ≤ W := by linarith [hρ₂.1]
  dsimp only
  rw [rayUnionInterval_ratio_eq_one_sub, rayUnionInterval_ratio_eq_one_sub (ρ := ρ₁)]
  refine rayUnionInterval_ratio_lt ht0 hw2 (hw2'.trans hW) hw1 (hw1'.trans hW) fun u hu ↦ ?_
  refine hmono ⟨mul_pos hw2 hu.1, ?_⟩ ⟨mul_pos hw1 hu.1, ?_⟩ ?_
  · exact (mul_le_of_le_one_right hw2.le hu.2.le).trans hw2'
  · exact (mul_le_of_le_one_right hw1.le hu.2.le).trans hw1'
  · exact mul_lt_mul_of_pos_right (by linarith) hu.1

theorem rayUnionInterval_ratio_strictMonoOn {t : ℝ} (ht : 1 ≤ t) :
    StrictMonoOn (fun ρ ↦
      (noiseStability ρ (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √(1 - ρ))
      (Ico (1 - t ^ 2 / (2 * t ^ 2 + 24)) 1) := by
  set W := t ^ 2 / (2 * t ^ 2 + 24) with hW
  have ht0 : 0 < t := by linarith
  have hW : W ≤ 1 := by
    rw [hW, div_le_iff₀ (by positivity)]
    nlinarith
  set G : ℝ → ℝ := fun v ↦ exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) -
    (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)) with hG
  have hanti : StrictAntiOn G (Ioc 0 W) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 W) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact (rayUnionInterval_kernel_hasDerivAt t hx.1
        (by linarith [hx.2])).continuousAt.continuousWithinAt
    · rw [interior_Ioc] at hx
      rw [(rayUnionInterval_kernel_hasDerivAt t hx.1 (by linarith [hx.2])).deriv]
      have := rayUnionInterval_kernel_deriv_neg ht hx.1 hx.2.le
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this (exp_pos _)) pi_pos
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hw1 : 0 < 1 - ρ₁ := by linarith [hρ₁.2]
  have hw2 : 0 < 1 - ρ₂ := by linarith [hρ₂.2]
  have hw1' : 1 - ρ₁ ≤ W := by linarith [hρ₁.1]
  have hw2' : 1 - ρ₂ ≤ W := by linarith [hρ₂.1]
  dsimp only
  rw [rayUnionInterval_ratio_eq_one_sub, rayUnionInterval_ratio_eq_one_sub (ρ := ρ₂)]
  refine rayUnionInterval_ratio_lt ht0 hw1 (hw1'.trans hW) hw2 (hw2'.trans hW) fun u hu ↦ ?_
  refine hanti ⟨mul_pos hw2 hu.1, ?_⟩ ⟨mul_pos hw1 hu.1, ?_⟩ ?_
  · exact (mul_le_of_le_one_right hw2.le hu.2.le).trans hw2'
  · exact (mul_le_of_le_one_right hw1.le hu.2.le).trans hw1'
  · exact mul_lt_mul_of_pos_right (by linarith) hu.1

theorem borell_deficit_near_one : Statements.BorellDeficitNearOne := by
  unfold Statements.BorellDeficitNearOne
  dsimp only
  refine ⟨fun t ht ↦ ⟨measurableSet_rayUnionInterval t, stdGaussian_real_rayUnionInterval ht,
    fun ρ h1 h2 ↦
    ⟨(integrableOn_rayUnionInterval_density t h1).mono_set Ioo_subset_Ioc_self,
      rayUnionInterval_deficit_eq_integral ht h1 h2⟩,
    fun w hw0 hw1 ↦ rayUnionInterval_expansion ht hw0 hw1⟩,
    fun t ht0 ht1 ↦ rayUnionInterval_ratio_strictAntiOn ht0 ht1,
    fun t ht ↦ rayUnionInterval_ratio_strictMonoOn ht,
    fun C hC ↦ rayUnionInterval_constant_ge C hC⟩

end B0129
