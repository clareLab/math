module

public import B0031.Data
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Monotonicity.Lemmas

@[expose] public section

namespace B0031

noncomputable section

private theorem sqrt3_gt : (1.7320508 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private theorem rpow_two_thirds_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 3) :
    x ^ ((2 : ℝ) / 3) ≤ y := by
  have h3 : (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) hy (h3 ▸ h)

private theorem rpow23_concave :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ ((2 : ℝ) / 3)) :=
  Real.concaveOn_rpow (by norm_num) (by norm_num)

private theorem rpow23_one_sub_concave :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun q : ℝ => ((1 - q) / 3) ^ ((2 : ℝ) / 3)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : (0 : ℝ) ≤ (1 - x) / 3 := div_nonneg (by linarith [hx.2]) (by norm_num)
  have hy' : (0 : ℝ) ≤ (1 - y) / 3 := div_nonneg (by linarith [hy.2]) (by norm_num)
  have key := rpow23_concave.2 (Set.mem_Ici.2 hx') (Set.mem_Ici.2 hy') ha hb hab
  simp only [smul_eq_mul] at key ⊢
  have he : (1 - (a * x + b * y)) / 3 = a * ((1 - x) / 3) + b * ((1 - y) / 3) := by
    linear_combination (-1 / 3 : ℝ) * hab
  rw [he]
  exact key

private theorem phi_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) phi := by
  have h1 := rpow23_concave.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  have h2 := rpow23_one_sub_concave.smul (show (0 : ℝ) ≤ 3 by norm_num)
  have h3 := h1.add h2
  convert h3 using 1
  funext q
  simp [phi, smul_eq_mul]

private theorem phi_le_quarter {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : phi q ≤ phi (1 / 4) := by
  have hq' : (0 : ℝ) ≤ (1 - q) / 3 := div_nonneg (by linarith [hq.2]) (by norm_num)
  have key := rpow23_concave.2 (Set.mem_Ici.2 hq.1) (Set.mem_Ici.2 hq')
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    (show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num)
  simp only [smul_eq_mul] at key
  have he : 1 / 4 * q + 3 / 4 * ((1 - q) / 3) = (1 / 4 : ℝ) := by ring
  rw [he] at key
  have h14 : (1 - 1 / 4 : ℝ) / 3 = 1 / 4 := by norm_num
  simp only [phi]
  rw [h14]
  linarith

theorem exp_entropy : Real.exp (Real.log 2 + Real.log 3 / 2) = 2 * Real.sqrt 3 := by
  rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.exp_log (by positivity)]

theorem phi_anti {q q' : ℝ} (h₁ : 1 / 4 ≤ q') (h₂ : q' ≤ q) (h₃ : q ≤ 1) :
    phi q ≤ phi q' := by
  have h := phi_concave.min_le_of_mem_Icc (x := 1 / 4) (y := q) (z := q')
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, h₃⟩ ⟨h₁, h₂⟩
  have hm : phi q ≤ phi (1 / 4) := phi_le_quarter ⟨by linarith, h₃⟩
  rw [min_eq_right hm] at h
  exact h

theorem pval_bounds (t : ℝ) (h₁ : 15 ≤ Real.exp (-4 * Real.pi * t))
    (h₂ : Real.exp (-4 * Real.pi * t) ≤ 65537) : 0.6015 ≤ pval t ∧ pval t ≤ 1 := by
  have hl3 := Real.log_three_gt_d9
  have hl3' := Real.log_three_lt_d9
  have hl5 := Real.log_five_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hpi := Real.pi_lt_d4
  have hpi' := Real.pi_gt_d4
  have hs3 := sqrt3_gt
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h17 : Real.log 65537 ≤ 17 * Real.log 2 := by
    calc Real.log 65537 ≤ Real.log ((2 : ℝ) ^ 17) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 17 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have ha : Real.log 15 ≤ -4 * Real.pi * t := by
    simpa using Real.log_le_log (by norm_num) h₁
  have hb : -4 * Real.pi * t ≤ Real.log 65537 := by
    simpa using Real.log_le_log (Real.exp_pos _) h₂
  rw [h15] at ha
  have hA : 2.7080502008 ≤ -4 * Real.pi * t := by linarith
  have hA' : -4 * Real.pi * t ≤ 11.7835020736 := by linarith
  have hlo : 2.7080502008 * 1.0986122885 ≤ -4 * Real.pi * t * Real.log 3 :=
    mul_le_mul hA hl3.le (by norm_num) (by linarith)
  have hhi : -4 * Real.pi * t * Real.log 3 ≤ 11.7835020736 * 1.0986122888 :=
    mul_le_mul hA' hl3'.le (by linarith) (by norm_num)
  have hkey : 4 * Real.pi * -(t * Real.log 3) = -4 * Real.pi * t * Real.log 3 := by ring
  have hpp : 3.1415 * 3.1415 ≤ Real.pi * Real.pi :=
    mul_le_mul hpi'.le hpi'.le (by norm_num) Real.pi_pos.le
  have hv0 : 0.2367 ≤ -(t * Real.log 3) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * Real.pi)
    linarith
  have hv1 : -(t * Real.log 3) ≤ Real.pi / 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * Real.pi)
    nlinarith
  have hsin : Real.sin 0.2367 ≤ Real.sin (-(t * Real.log 3)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hv1 hv0
  have hcube := Real.sin_gt_sub_cube (show (0 : ℝ) < 0.2367 by norm_num)
  have hp : pval t = 1 / 2 + Real.sqrt 3 / 4 * Real.sin (-(t * Real.log 3)) := by
    rw [Real.sin_neg]
    simp only [pval]
    ring
  have hm : (0.2367 - 0.2367 ^ 3 / 6 : ℝ) ≤ Real.sin (-(t * Real.log 3)) := by linarith
  have hs2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · have hprod : 1.7320508 / 4 * (0.2367 - 0.2367 ^ 3 / 6 : ℝ) ≤
        Real.sqrt 3 / 4 * Real.sin (-(t * Real.log 3)) :=
      mul_le_mul (by linarith) hm (by norm_num) (by positivity)
    have hnum : (0.6015 : ℝ) ≤ 1 / 2 + 1.7320508 / 4 * (0.2367 - 0.2367 ^ 3 / 6) := by norm_num
    linarith
  · have h1 := Real.sin_le_one (-(t * Real.log 3))
    have hle : Real.sqrt 3 / 4 * Real.sin (-(t * Real.log 3)) ≤ Real.sqrt 3 / 4 :=
      mul_le_of_le_one_right (by positivity) h1
    linarith

theorem phi_cube_le (t : ℝ) (h₁ : 15 ≤ Real.exp (-4 * Real.pi * t))
    (h₂ : Real.exp (-4 * Real.pi * t) ≤ 65537) :
    phi (pval t) ^ 3 ≤ 2 * Real.sqrt 3 * Real.exp (-(37 / 1000)) := by
  obtain ⟨hlo, hhi⟩ := pval_bounds t h₁ h₂
  have hΦ : phi (pval t) ≤ phi 0.6015 := phi_anti (by norm_num) hlo hhi
  have hy1 : (0.6015 : ℝ) ^ ((2 : ℝ) / 3) ≤ 0.71257 :=
    rpow_two_thirds_le (by norm_num) (by norm_num) (by norm_num)
  have hy2 : ((1 - 0.6015 : ℝ) / 3) ^ ((2 : ℝ) / 3) ≤ 0.26035 :=
    rpow_two_thirds_le (by norm_num) (by norm_num) (by norm_num)
  have hS : phi 0.6015 ≤ 0.71257 + 3 * 0.26035 := by
    simp only [phi]
    linarith
  have h0 : 0 ≤ phi (pval t) := by
    have e1 := Real.rpow_nonneg (show (0 : ℝ) ≤ pval t by linarith) ((2 : ℝ) / 3)
    have e2 := Real.rpow_nonneg
      (show (0 : ℝ) ≤ (1 - pval t) / 3 from div_nonneg (by linarith) (by norm_num)) ((2 : ℝ) / 3)
    simp only [phi]
    linarith
  have hE : 1 - 37 / 1000 ≤ Real.exp (-(37 / 1000)) := by
    linarith [Real.add_one_le_exp (-(37 / 1000 : ℝ))]
  have hs3 := sqrt3_gt
  calc phi (pval t) ^ 3 ≤ (0.71257 + 3 * 0.26035 : ℝ) ^ 3 := pow_le_pow_left₀ h0 (hΦ.trans hS) 3
    _ ≤ 2 * 1.7320508 * (1 - 37 / 1000) := by norm_num
    _ ≤ 2 * Real.sqrt 3 * Real.exp (-(37 / 1000)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs3.le (by norm_num)) hE (by norm_num) (by positivity)

end

end B0031
