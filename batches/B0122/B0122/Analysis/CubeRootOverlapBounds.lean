module

public import B0122.Analysis.BranchEstimates
public import B0122.Analysis.CubeRootOverlap
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace B0122

open B0077
open Complex

theorem two_rpow_neg_le_one {t : ℝ} (ht : 0 ≤ t) : (2 : ℝ) ^ (-t) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem three_rpow_neg_le_one {t : ℝ} (ht : 0 ≤ t) : (3 : ℝ) ^ (-t) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem six_rpow_neg_le_two_rpow_neg {t : ℝ} (ht : 0 ≤ t) : (6 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-t) := by
  rw [six_rpow_neg]
  have h2 := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-t)
  have := three_rpow_neg_le_one ht
  nlinarith

theorem swapCoeff_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ swapCoeff t := by
  unfold swapCoeff
  have := six_rpow_neg_le_two_rpow_neg ht
  linarith

theorem identityCoeff_le_one {t : ℝ} (ht : 0 ≤ t) : identityCoeff t ≤ 1 := by
  unfold identityCoeff
  have := six_rpow_neg_le_two_rpow_neg ht
  have := two_rpow_neg_le_one ht
  linarith

theorem identityCoeff_anti {s t : ℝ} (h : s ≤ t) : identityCoeff t ≤ identityCoeff s := by
  unfold identityCoeff
  have h2 : (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h6 : (6 : ℝ) ^ (-t) ≤ (6 : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

theorem norm_primitiveCubeRoot_le : ‖primitiveCubeRoot‖ ≤ 1 := by
  have h : ‖primitiveCubeRoot‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [primitiveCubeRoot]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  nlinarith [norm_nonneg primitiveCubeRoot]

theorem norm_cubeRootOverlap_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖cubeRootOverlap a b‖ ≤ 1 := by
  unfold cubeRootOverlap
  have hc : 0 ≤ identityCoeff a * identityCoeff b :=
    mul_nonneg (identityCoeff_pos a).le (identityCoeff_pos b).le
  have hd : 0 ≤ swapCoeff a * swapCoeff b := mul_nonneg (swapCoeff_nonneg ha) (swapCoeff_nonneg hb)
  have hsum : identityCoeff a * identityCoeff b + swapCoeff a * swapCoeff b ≤ 1 := by
    unfold identityCoeff swapCoeff
    have h1 := two_rpow_neg_le_one ha
    have h2 := two_rpow_neg_le_one hb
    have h3 := (six_rpow_neg_le_two_rpow_neg ha).trans h1
    have h4 := (six_rpow_neg_le_two_rpow_neg hb).trans h2
    have p1 := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-a)
    have p2 := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-b)
    have p3 := Real.rpow_pos_of_pos (show (0 : ℝ) < 6 by norm_num) (-a)
    have p4 := Real.rpow_pos_of_pos (show (0 : ℝ) < 6 by norm_num) (-b)
    nlinarith [mul_le_mul h1 h2 p2.le zero_le_one, mul_le_mul h3 h4 p4.le zero_le_one]
  calc ‖((identityCoeff a * identityCoeff b : ℝ) : ℂ) +
        primitiveCubeRoot * ((swapCoeff a * swapCoeff b : ℝ) : ℂ)‖
      ≤ ‖((identityCoeff a * identityCoeff b : ℝ) : ℂ)‖ +
        ‖primitiveCubeRoot‖ * ‖((swapCoeff a * swapCoeff b : ℝ) : ℂ)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ identityCoeff a * identityCoeff b + 1 * (swapCoeff a * swapCoeff b) := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc,
          Real.norm_of_nonneg hd]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right norm_primitiveCubeRoot_le hd)
    _ ≤ 1 := by linarith

theorem rpow_le_self_of_le_one {x d : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : 1 ≤ d) :
    x ^ d ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 zero_le_one hd
  rwa [Real.rpow_one] at this

theorem norm_markedOverlap_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (σ : Bool) : ‖markedOverlap a b s σ‖ ≤ 1 := by
  have hd : 1 ≤ 1 + a + b := by linarith
  have hz : ‖(if σ then cubeRootOverlap a b else (starRingEnd ℂ) (cubeRootOverlap a b))‖ ≤ 1 := by
    cases σ <;> simp [norm_cubeRootOverlap_le ha hb]
  have h1 := rpow_le_self_of_le_one (by linarith : (0 : ℝ) ≤ 1 - s) (by linarith) hd
  have h2 := rpow_le_self_of_le_one hs0 hs1 hd
  have h3 : 0 ≤ (1 - s) ^ (1 + a + b) := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ s ^ (1 + a + b) := Real.rpow_nonneg hs0 _
  unfold markedOverlap
  calc _ ≤ ‖(((1 - s) ^ (1 + a + b) : ℝ) : ℂ)‖ + ‖((s ^ (1 + a + b) : ℝ) : ℂ)‖ *
        ‖(if σ then cubeRootOverlap a b else (starRingEnd ℂ) (cubeRootOverlap a b))‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ (1 - s) ^ (1 + a + b) + s ^ (1 + a + b) * 1 := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h3, Real.norm_of_nonneg h4]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz h4)
    _ ≤ 1 := by linarith

theorem re_markedOverlap_ge {a b s B : ℝ} (ha : 0 < a) (hb : 0 < b) (haB : a ≤ B) (hbB : b ≤ B)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (σ : Bool) :
    identityCoeff B ^ 2 / 2 * (1 / 2 : ℝ) ^ (1 + 2 * B) ≤ (markedOverlap a b s σ).re := by
  simp only [markedOverlap, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, ite_re_eq]
  set d := 1 + a + b with hd
  have hcB : 0 < identityCoeff B := identityCoeff_pos B
  have hcB1 : identityCoeff B ≤ 1 := identityCoeff_le_one (by linarith)
  have hca : identityCoeff B ≤ identityCoeff a := identityCoeff_anti haB
  have hcb : identityCoeff B ≤ identityCoeff b := identityCoeff_anti hbB
  have hzre : identityCoeff B ^ 2 / 2 ≤ (cubeRootOverlap a b).re := by
    rw [cubeRootOverlap_eq, Complex.re_ofReal_mul, re_one_add_mul]
    have := swapRatio_lt_one a
    have := swapRatio_lt_one b
    have := swapRatio_pos ha
    have := swapRatio_pos hb
    have hr : swapRatio a * swapRatio b < 1 := by nlinarith
    have hcc : identityCoeff B ^ 2 ≤ identityCoeff a * identityCoeff b := by
      rw [sq]; exact mul_le_mul hca hcb hcB.le (identityCoeff_pos a).le
    nlinarith [identityCoeff_pos a, identityCoeff_pos b]
  set m := identityCoeff B ^ 2 / 2 with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 := by rw [hm]; nlinarith
  have h3 : 0 ≤ (1 - s) ^ d := Real.rpow_nonneg (by linarith) _
  have h4 : 0 ≤ s ^ d := Real.rpow_nonneg hs0 _
  have hhalf : (1 / 2 : ℝ) ^ (1 + 2 * B) ≤ (1 - s) ^ d + s ^ d := by
    have hexp : (1 / 2 : ℝ) ^ (1 + 2 * B) ≤ (1 / 2 : ℝ) ^ d :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by rw [hd]; linarith)
    refine hexp.trans ?_
    rcases le_total s (1 / 2) with h | h
    · have : (1 / 2 : ℝ) ^ d ≤ (1 - s) ^ d :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by rw [hd]; linarith)
      linarith
    · have : (1 / 2 : ℝ) ^ d ≤ s ^ d := Real.rpow_le_rpow (by norm_num) h (by rw [hd]; linarith)
      linarith
  have h5 : m * (1 - s) ^ d ≤ (1 - s) ^ d := by nlinarith
  have h6 : m * s ^ d ≤ s ^ d * (cubeRootOverlap a b).re := by nlinarith
  nlinarith

theorem norm_phase_sub_le {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖phase u - phase v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
  unfold phase
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have e : u / (‖u‖ : ℂ) - v / (‖v‖ : ℂ) =
      (u - v) / (‖u‖ : ℂ) + v * (((‖v‖ - ‖u‖ : ℝ) : ℂ) / ((‖u‖ * ‖v‖ : ℝ) : ℂ)) := by
    have : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu'.ne'
    have : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv'.ne'
    push_cast
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hu'.le, Real.norm_of_nonneg (mul_pos hu' hv').le, Real.norm_eq_abs]
  have h1 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  have h2 : ‖v‖ * (|‖v‖ - ‖u‖| / (‖u‖ * ‖v‖)) = |‖v‖ - ‖u‖| / ‖u‖ := by
    field_simp
  rw [h2]
  have h3 : |‖v‖ - ‖u‖| / ‖u‖ ≤ ‖u - v‖ / ‖u‖ := div_le_div_of_nonneg_right h1 hu'.le
  calc ‖u - v‖ / ‖u‖ + |‖v‖ - ‖u‖| / ‖u‖ ≤ ‖u - v‖ / ‖u‖ + ‖u - v‖ / ‖u‖ := by linarith
    _ = 2 * ‖u - v‖ / ‖u‖ := by ring

theorem phase_pow (u : ℂ) (N : ℕ) : phase (u ^ N) = phase u ^ N := by
  unfold phase
  rw [div_pow, norm_pow]
  push_cast
  rfl

theorem norm_pow_sub_pow_le {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (N : ℕ) :
    ‖p ^ N - q ^ N‖ ≤ N * ‖p - q‖ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e : p ^ (n + 1) - q ^ (n + 1) = p * (p ^ n - q ^ n) + (p - q) * q ^ n := by ring
    rw [e]
    have hqn : ‖q ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq
    calc ‖p * (p ^ n - q ^ n) + (p - q) * q ^ n‖
        ≤ ‖p‖ * ‖p ^ n - q ^ n‖ + ‖p - q‖ * ‖q ^ n‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * (n * ‖p - q‖) + ‖p - q‖ * 1 := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖p - q‖ := by push_cast; ring

end B0122
