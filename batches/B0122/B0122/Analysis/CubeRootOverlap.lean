module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace B0122

open Complex

noncomputable def primitiveCubeRoot : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

noncomputable def identityCoeff (t : ℝ) : ℝ := ((2 : ℝ) ^ (-t) + (6 : ℝ) ^ (-t)) / 2

noncomputable def swapCoeff (t : ℝ) : ℝ := ((2 : ℝ) ^ (-t) - (6 : ℝ) ^ (-t)) / 2

noncomputable def swapRatio (t : ℝ) : ℝ := (1 - (3 : ℝ) ^ (-t)) / (1 + (3 : ℝ) ^ (-t))

noncomputable def cubeRootOverlap (a b : ℝ) : ℂ :=
  (identityCoeff a * identityCoeff b : ℝ) + primitiveCubeRoot * (swapCoeff a * swapCoeff b : ℝ)

noncomputable def markedOverlap (a b s : ℝ) (σ : Bool) : ℂ :=
  ((1 - s) ^ (1 + a + b) : ℝ) +
    ((s ^ (1 + a + b) : ℝ) : ℂ) *
      (if σ then cubeRootOverlap a b else (starRingEnd ℂ) (cubeRootOverlap a b))

theorem six_rpow_neg (t : ℝ) : (6 : ℝ) ^ (-t) = (2 : ℝ) ^ (-t) * (3 : ℝ) ^ (-t) := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]

theorem identityCoeff_pos (t : ℝ) : 0 < identityCoeff t := by
  unfold identityCoeff
  have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-t)
  have := Real.rpow_pos_of_pos (show (0 : ℝ) < 6 by norm_num) (-t)
  linarith

theorem three_rpow_neg_lt_one {t : ℝ} (ht : 0 < t) : (3 : ℝ) ^ (-t) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem swapCoeff_eq (t : ℝ) : swapCoeff t = swapRatio t * identityCoeff t := by
  unfold swapCoeff swapRatio identityCoeff
  rw [six_rpow_neg]
  have h3 := Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) (-t)
  field_simp

theorem swapRatio_pos {t : ℝ} (ht : 0 < t) : 0 < swapRatio t := by
  unfold swapRatio
  have h3 := Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) (-t)
  have := three_rpow_neg_lt_one ht
  exact div_pos (by linarith) (by linarith)

theorem swapRatio_lt_one (t : ℝ) : swapRatio t < 1 := by
  unfold swapRatio
  have h3 := Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) (-t)
  rw [div_lt_one (by linarith)]
  linarith

theorem swapRatio_mono {s t : ℝ} (hst : s ≤ t) : swapRatio s ≤ swapRatio t := by
  unfold swapRatio
  have hs := Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) (-s)
  have ht := Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) (-t)
  have h : (3 : ℝ) ^ (-t) ≤ (3 : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem swapRatio_one : swapRatio 1 = 1 / 2 := by
  unfold swapRatio
  rw [Real.rpow_neg (by norm_num), Real.rpow_one]
  norm_num

theorem cubeRootOverlap_eq (a b : ℝ) :
    cubeRootOverlap a b = (identityCoeff a * identityCoeff b : ℝ) *
      (1 + primitiveCubeRoot * (swapRatio a * swapRatio b : ℝ)) := by
  unfold cubeRootOverlap
  rw [swapCoeff_eq, swapCoeff_eq]
  push_cast
  ring

theorem re_one_add_mul (r : ℝ) : (1 + primitiveCubeRoot * (r : ℂ)).re = 1 - r / 2 := by
  simp only [primitiveCubeRoot, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem im_one_add_mul (r : ℝ) :
    (1 + primitiveCubeRoot * (r : ℂ)).im = Real.sqrt 3 / 2 * r := by
  simp only [primitiveCubeRoot, Complex.add_im, Complex.one_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem norm_sq_one_add_mul (r : ℝ) :
    ‖1 + primitiveCubeRoot * (r : ℂ)‖ ^ 2 = 1 - r + r ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two, re_one_add_mul,
    im_one_add_mul, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem arg_ge_im_div_norm {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) : z.im / ‖z‖ ≤ arg z := by
  have hz : z ≠ 0 := fun h => by simp [h] at hre
  have hnn : 0 ≤ arg z := Complex.arg_nonneg_iff.mpr him.le
  have := Real.sin_le hnn
  rwa [Complex.sin_arg] at this

theorem im_div_norm_sq_ge {r r₀ : ℝ} (h₀ : 0 ≤ r₀) (hr : r₀ ≤ r) (hr1 : r ≤ 1) :
    3 / 4 * r₀ ^ 2 / (1 - r₀ + r₀ ^ 2) ≤
      ((1 + primitiveCubeRoot * (r : ℂ)).im / ‖1 + primitiveCubeRoot * (r : ℂ)‖) ^ 2 := by
  rw [div_pow, norm_sq_one_add_mul, im_one_add_mul, mul_pow, div_pow,
    Real.sq_sqrt (by norm_num)]
  have hd0 : 0 < 1 - r₀ + r₀ ^ 2 := by nlinarith
  have hd : 0 < 1 - r + r ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hd0 hd]
  have : r₀ ^ 2 * (1 - r + r ^ 2) ≤ r ^ 2 * (1 - r₀ + r₀ ^ 2) := by
    have h1 : 0 ≤ r - r₀ := by linarith
    have h2 : 0 ≤ r + r₀ - r₀ * r := by nlinarith
    nlinarith [mul_nonneg h1 h2]
  nlinarith

theorem cubeRootOverlap_re_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (cubeRootOverlap a b).re := by
  rw [cubeRootOverlap_eq, Complex.re_ofReal_mul, re_one_add_mul]
  have := swapRatio_lt_one a
  have := swapRatio_lt_one b
  have := swapRatio_pos ha
  have := swapRatio_pos hb
  have : swapRatio a * swapRatio b < 1 := by nlinarith
  exact mul_pos (mul_pos (identityCoeff_pos a) (identityCoeff_pos b)) (by linarith)

theorem cubeRootOverlap_im_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (cubeRootOverlap a b).im := by
  rw [cubeRootOverlap_eq, Complex.im_ofReal_mul, im_one_add_mul]
  have := swapRatio_pos ha
  have := swapRatio_pos hb
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact mul_pos (mul_pos (identityCoeff_pos a) (identityCoeff_pos b))
    (mul_pos (by linarith) (mul_pos ‹_› ‹_›))

theorem arg_cubeRootOverlap_ge {η a b : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b) :
    Real.sqrt (3 / 4 * (swapRatio η ^ 2) ^ 2 / (1 - swapRatio η ^ 2 + (swapRatio η ^ 2) ^ 2)) ≤
      arg (cubeRootOverlap a b) := by
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  have hb0 : 0 < b := lt_of_lt_of_le hη hb
  have hc : 0 < identityCoeff a * identityCoeff b :=
    mul_pos (identityCoeff_pos a) (identityCoeff_pos b)
  set r := swapRatio a * swapRatio b with hr
  set r₀ := swapRatio η ^ 2 with hr₀
  have hη0 := swapRatio_pos hη
  have hra := swapRatio_mono ha
  have hrb := swapRatio_mono hb
  have hr₀r : r₀ ≤ r := by rw [hr₀, hr, sq]; exact mul_le_mul hra hrb hη0.le (by linarith)
  have hr1 : r ≤ 1 := by
    have := swapRatio_lt_one a
    have := swapRatio_lt_one b
    nlinarith
  have hrpos : 0 < r := by nlinarith
  rw [cubeRootOverlap_eq, Complex.arg_real_mul _ hc]
  have hre : 0 < (1 + primitiveCubeRoot * (r : ℂ)).re := by rw [re_one_add_mul]; linarith
  have him : 0 < (1 + primitiveCubeRoot * (r : ℂ)).im := by
    rw [im_one_add_mul]
    exact mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) hrpos
  refine le_trans ?_ (arg_ge_im_div_norm hre him)
  have hq := im_div_norm_sq_ge (sq_nonneg _) hr₀r hr1
  have hnn : 0 ≤ (1 + primitiveCubeRoot * (r : ℂ)).im / ‖1 + primitiveCubeRoot * (r : ℂ)‖ :=
    div_nonneg him.le (norm_nonneg _)
  calc Real.sqrt (3 / 4 * r₀ ^ 2 / (1 - r₀ + r₀ ^ 2))
      ≤ Real.sqrt (((1 + primitiveCubeRoot * (r : ℂ)).im /
          ‖1 + primitiveCubeRoot * (r : ℂ)‖) ^ 2) := Real.sqrt_le_sqrt hq
    _ = _ := Real.sqrt_sq hnn

theorem ite_re_eq (σ : Bool) (z : ℂ) : (if σ then z else (starRingEnd ℂ) z).re = z.re := by
  cases σ <;> simp

theorem markedOverlap_re_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (σ : Bool) : 0 < (markedOverlap a b s σ).re := by
  simp only [markedOverlap, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, ite_re_eq]
  have hz := cubeRootOverlap_re_pos ha hb
  have hd : 0 < 1 + a + b := by linarith
  rcases eq_or_lt_of_le hs1 with h | h
  · rw [h, sub_self, Real.zero_rpow hd.ne', Real.one_rpow]
    linarith
  · have h1 : 0 < (1 - s) ^ (1 + a + b) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 ≤ s ^ (1 + a + b) := Real.rpow_nonneg hs0 _
    nlinarith

theorem markedOverlap_false (a b s : ℝ) :
    markedOverlap a b s false = (starRingEnd ℂ) (markedOverlap a b s true) := by
  simp [markedOverlap, map_add, map_mul, Complex.conj_ofReal]

theorem continuous_markedOverlap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (σ : Bool) :
    Continuous fun s => markedOverlap a b s σ := by
  have hq : 0 ≤ 1 + a + b := by linarith
  have hc1 : Continuous fun s : ℝ => (1 - s) ^ (1 + a + b) :=
    (Real.continuous_rpow_const hq).comp (continuous_const.sub continuous_id)
  have hc2 : Continuous fun s : ℝ => s ^ (1 + a + b) := Real.continuous_rpow_const hq
  exact (Complex.continuous_ofReal.comp hc1).add
    ((Complex.continuous_ofReal.comp hc2).mul continuous_const)

theorem pow_div_norm_pow_of_arg {W : ℂ} {t : ℝ} (hW : W ≠ 0) (ht : arg W = t) (N : ℕ) :
    W ^ N / ((‖W‖ ^ N : ℝ) : ℂ) = Complex.exp ((N * t : ℝ) * Complex.I) := by
  have hW' := norm_mul_exp_arg_mul_I W
  rw [ht] at hW'
  have hn : ((‖W‖ ^ N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero N (norm_ne_zero_iff.mpr hW)
  rw [div_eq_iff hn]
  conv_lhs => rw [← hW']
  rw [mul_pow, ← Complex.exp_nat_mul, show (N : ℂ) * ((t : ℂ) * Complex.I) =
    ((N * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  push_cast
  ring

theorem exists_marker_phase {a b : ℝ} {N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hN : Real.pi < N * arg (cubeRootOverlap a b)) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ σ : Bool,
      markedOverlap a b s σ ^ N / ((‖markedOverlap a b s σ‖ ^ N : ℝ) : ℂ) = u := by
  have hd : 0 < 1 + a + b := by linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    push Not at h
    have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [this, zero_mul] at hN
    linarith [Real.pi_pos]
  set g : ℝ → ℝ := fun s => arg (markedOverlap a b s true) with hg
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    intro s hs
    have hslit : markedOverlap a b s true ∈ Complex.slitPlane :=
      Or.inl (markedOverlap_re_pos ha hb hs.1 hs.2 true)
    exact (ContinuousAt.comp (g := arg) (f := fun s => markedOverlap a b s true)
      (Complex.continuousAt_arg hslit)
      (continuous_markedOverlap ha hb true).continuousAt).continuousWithinAt
  have hg0 : g 0 = 0 := by
    simp [hg, markedOverlap, Real.zero_rpow hd.ne']
  have hg1 : g 1 = arg (cubeRootOverlap a b) := by
    simp [hg, markedOverlap, Real.zero_rpow hd.ne']
  set φ := arg u with hφ
  have hφpi : |φ| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩
  set t := |φ| / N with ht
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg φ) hNpos.le
  have ht1 : t ≤ g 1 := by
    rw [hg1, ht, div_le_iff₀ hNpos]
    nlinarith
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hcont
    ⟨by rw [hg0]; exact ht0, ht1⟩
  have hW0 : markedOverlap a b s true ≠ 0 := fun h => by
    have := markedOverlap_re_pos ha hb hs.1 hs.2 true
    rw [h, Complex.zero_re] at this
    exact lt_irrefl 0 this
  have key := pow_div_norm_pow_of_arg hW0 hgs N
  have hNt : (N : ℝ) * t = |φ| := by rw [ht]; field_simp
  rw [hNt] at key
  have hu' : Complex.exp ((φ : ℂ) * Complex.I) = u := by
    have := norm_mul_exp_arg_mul_I u
    rwa [hu, Complex.ofReal_one, one_mul] at this
  refine ⟨s, hs, ?_⟩
  rcases le_total 0 φ with hφ0 | hφ0
  · refine ⟨true, ?_⟩
    rw [key, abs_of_nonneg hφ0, hu']
  · refine ⟨false, ?_⟩
    rw [markedOverlap_false, Complex.norm_conj, ← map_pow]
    have : (starRingEnd ℂ) (markedOverlap a b s true ^ N) /
        ((‖markedOverlap a b s true‖ ^ N : ℝ) : ℂ) =
        (starRingEnd ℂ) (markedOverlap a b s true ^ N /
          ((‖markedOverlap a b s true‖ ^ N : ℝ) : ℂ)) := by
      rw [map_div₀, Complex.conj_ofReal]
    rw [this, key, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      abs_of_nonpos hφ0, ← hu']
    congr 1
    push_cast
    ring

end B0122
