module

public import Mathlib

@[expose] public section

noncomputable section

open Complex Real Set intervalIntegral
open scoped ContDiff

namespace Selberg.Artin.Profile

def ex (m v : ℝ) : ℂ := cexp (2 * π * I / m * v)

def a0 (m v : ℝ) : ℂ := (1 - ex m v) / m

def cut (m δ v : ℝ) : ℝ := smoothTransition ((v - δ) / δ) * smoothTransition ((m - δ - v) / δ)

def prof (m δ v : ℝ) : ℂ := a0 m v * cut m δ v

def ph (m δ x : ℝ) : ℝ := (∫ v in (0 : ℝ)..m, prof m δ v * cexp (-(x : ℂ) * I * v)).re

def tgt (j : ℤ) : ℝ := (if j = 0 then 1 else 0) - (if j = 1 then 1 else 0)

lemma norm_ex (m v : ℝ) : ‖ex m v‖ = 1 := by
  unfold ex
  rw [Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

lemma ex_zero (m : ℝ) : ex m 0 = 1 := by simp [ex]

lemma ex_self {m : ℝ} (hm : m ≠ 0) : ex m m = 1 := by
  unfold ex
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have : 2 * π * I / m * (m : ℂ) = 1 * (2 * π * I) := by
    field_simp
  rw [this]
  exact_mod_cast Complex.exp_int_mul_two_pi_mul_I 1

lemma norm_a0_le {m : ℝ} (hm : 0 < m) (v : ℝ) : ‖a0 m v‖ ≤ 2 * π * |v| / m ^ 2 := by
  unfold a0 ex
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, norm_sub_rev]
  have e : 2 * π * I / m * (v : ℂ) = I * ((2 * π * v / m : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, div_le_div_iff₀ hm (by positivity)]
  have := norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * v / m)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hm, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at this
  calc ‖cexp (I * ((2 * π * v / m : ℝ) : ℂ)) - 1‖ * m ^ 2 ≤ 2 * π * |v| / m * m ^ 2 := by gcongr
    _ = 2 * π * |v| * m := by field_simp

lemma ex_sub_self {m : ℝ} (hm : m ≠ 0) (v : ℝ) : ex m (v - m) = ex m v := by
  have h := ex_self hm
  unfold ex at *
  have e : 2 * π * I / m * ((v - m : ℝ) : ℂ) = 2 * π * I / m * v + -(2 * π * I / m * m) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_neg, h, inv_one, mul_one]

lemma a0_sub_self {m : ℝ} (hm : m ≠ 0) (v : ℝ) : a0 m (v - m) = a0 m v := by
  unfold a0; rw [ex_sub_self hm]

lemma norm_a0_le' {m : ℝ} (hm : 0 < m) (v : ℝ) : ‖a0 m v‖ ≤ 2 * π * |m - v| / m ^ 2 := by
  rw [← a0_sub_self hm.ne', abs_sub_comm]
  exact norm_a0_le hm _

lemma norm_a0_le_two {m : ℝ} (hm : 0 < m) (v : ℝ) : ‖a0 m v‖ ≤ 2 / m := by
  unfold a0
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  gcongr
  calc ‖1 - ex m v‖ ≤ ‖(1 : ℂ)‖ + ‖ex m v‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_ex]; norm_num

lemma a0_zero (m : ℝ) : a0 m 0 = 0 := by simp [a0, ex_zero]

lemma a0_self {m : ℝ} (hm : m ≠ 0) : a0 m m = 0 := by simp [a0, ex_self hm]

lemma a0_continuous (m : ℝ) : Continuous (a0 m) := by
  unfold a0 ex; fun_prop

lemma int_ex {m : ℝ} (hm : 0 < m) (k : ℤ) :
    ∫ v in (0 : ℝ)..m, cexp (2 * π * I * k / m * v) = if k = 0 then (m : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hc : 2 * π * I * k / m ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have := Real.pi_pos
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      simp_all
    rw [integral_exp_mul_complex hc]
    have e : 2 * π * I * k / m * (m : ℂ) = k * (2 * π * I) := by field_simp
    rw [e, Complex.exp_int_mul_two_pi_mul_I]
    simp

lemma a0_mul_exp (m : ℝ) (j : ℤ) (v : ℝ) :
    a0 m v * cexp (-((2 * π * j / m : ℝ) : ℂ) * I * v) =
      (cexp (2 * π * I * ((-j : ℤ) : ℂ) / m * v) - cexp (2 * π * I * ((1 - j : ℤ) : ℂ) / m * v)) / m := by
  have hB : cexp (-((2 * π * j / m : ℝ) : ℂ) * I * v) = cexp (2 * π * I * ((-j : ℤ) : ℂ) / m * v) := by
    congr 1; push_cast; ring
  have hAB : cexp (2 * π * I / m * v) * cexp (-((2 * π * j / m : ℝ) : ℂ) * I * v) =
      cexp (2 * π * I * ((1 - j : ℤ) : ℂ) / m * v) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold a0 ex
  rw [← hB, ← hAB]
  ring

lemma int_a0 {m : ℝ} (hm : 0 < m) (j : ℤ) :
    ∫ v in (0 : ℝ)..m, a0 m v * cexp (-((2 * π * j / m : ℝ) : ℂ) * I * v) = tgt j := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp_rw [a0_mul_exp m j]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by
    apply Continuous.intervalIntegrable; fun_prop) (by
    apply Continuous.intervalIntegrable; fun_prop), int_ex hm, int_ex hm]
  unfold tgt
  have h1 : ((-j : ℤ) = 0) ↔ j = 0 := neg_eq_zero
  have h2 : ((1 - j : ℤ) = 0) ↔ j = 1 := by omega
  by_cases hj0 : j = 0
  · subst hj0; simp [hm']
  · by_cases hj1 : j = 1
    · subst hj1; simp [hm']
    · simp [hj0, hj1, show (-j : ℤ) ≠ 0 by omega, show (1 - j : ℤ) ≠ 0 by omega]

section cut

variable {m δ v : ℝ}

lemma cut_nonneg : 0 ≤ cut m δ v :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

lemma cut_le_one : cut m δ v ≤ 1 := by
  unfold cut
  calc _ ≤ 1 * 1 := mul_le_mul (smoothTransition.le_one _) (smoothTransition.le_one _)
        (smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma cut_zero_left (hδ : 0 < δ) (hv : v ≤ δ) : cut m δ v = 0 := by
  unfold cut
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]

lemma cut_zero_right (hδ : 0 < δ) (hv : m - δ ≤ v) : cut m δ v = 0 := by
  unfold cut
  rw [smoothTransition.zero_of_nonpos (x := (m - δ - v) / δ)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_zero]

lemma cut_left (hδ : 0 < δ) (hv : v ≤ m - 2 * δ) : cut m δ v = smoothTransition ((v - δ) / δ) := by
  unfold cut
  rw [smoothTransition.one_of_one_le (x := (m - δ - v) / δ) (by rw [le_div_iff₀ hδ]; linarith),
    mul_one]

lemma cut_right (hδ : 0 < δ) (hv : 2 * δ ≤ v) :
    cut m δ v = smoothTransition ((m - δ - v) / δ) := by
  unfold cut
  rw [smoothTransition.one_of_one_le (x := (v - δ) / δ) (by rw [le_div_iff₀ hδ]; linarith), one_mul]

lemma cut_one (hδ : 0 < δ) (h1 : 2 * δ ≤ v) (h2 : v ≤ m - 2 * δ) : cut m δ v = 1 := by
  rw [cut_left hδ h2, smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)]

lemma cut_continuous (m δ : ℝ) : Continuous (cut m δ) := by
  unfold cut
  have := smoothTransition.continuous
  fun_prop

end cut

lemma prof_continuous (m δ : ℝ) : Continuous (prof m δ) := by
  unfold prof
  have := a0_continuous m
  have := cut_continuous m δ
  fun_prop

lemma prof_sub_a0 (m δ v : ℝ) : prof m δ v - a0 m v = a0 m v * ((cut m δ v : ℂ) - 1) := by
  unfold prof; ring

lemma ph_lattice {m δ : ℝ} (hm : 0 < m) (j : ℤ) :
    ph m δ (2 * π * j / m) = tgt j +
      (∫ v in (0 : ℝ)..m, (prof m δ v - a0 m v) * cexp (-((2 * π * j / m : ℝ) : ℂ) * I * v)).re := by
  unfold ph
  have hi : ∀ f : ℝ → ℂ, Continuous f →
      IntervalIntegrable (fun v => f v * cexp (-((2 * π * j / m : ℝ) : ℂ) * I * v)) MeasureTheory.volume 0 m :=
    fun f hf => (hf.mul (by fun_prop)).intervalIntegrable _ _
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hi _ (prof_continuous m δ)) (hi _ (a0_continuous m)),
    int_a0 hm]
  simp

lemma bound1 {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ ≤ m / 6) {e : ℝ → ℂ}
    (he : Continuous e) (he1 : ∀ v, ‖e v‖ ≤ 1) :
    ‖∫ v in (0 : ℝ)..m, (prof m δ v - a0 m v) * e v‖ ≤ 36 * π * δ ^ 2 / m ^ 2 := by
  have hc : Continuous fun v => (prof m δ v - a0 m v) * e v :=
    ((prof_continuous m δ).sub (a0_continuous m)).mul he
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun v => (prof m δ v - a0 m v) * e v)
      MeasureTheory.volume a b := fun a b => hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 * δ)) (hi (3 * δ) m),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (3 * δ) (m - 3 * δ)) (hi (m - 3 * δ) m)]
  have hmid : ∫ v in (3 * δ)..(m - 3 * δ), (prof m δ v - a0 m v) * e v = 0 := by
    rw [← intervalIntegral.integral_zero]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith)] at hv
    rw [prof_sub_a0, cut_one hδ (by linarith [hv.1]) (by linarith [hv.2])]
    simp
  rw [hmid, zero_add]
  have hb : 0 < m ^ 2 := by positivity
  have hL : ‖∫ v in (0 : ℝ)..(3 * δ), (prof m δ v - a0 m v) * e v‖ ≤
      6 * π * δ / m ^ 2 * |3 * δ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [uIoc_of_le (by linarith)] at hv
    rw [prof_sub_a0, norm_mul, norm_mul]
    have h1 := norm_a0_le hm v
    have h2 : ‖(cut m δ v : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith [cut_nonneg (m := m) (δ := δ) (v := v), cut_le_one (m := m) (δ := δ) (v := v)]
    have h3 : 2 * π * |v| / m ^ 2 ≤ 6 * π * δ / m ^ 2 := by
      rw [abs_of_pos hv.1]
      apply div_le_div_of_nonneg_right _ hb.le
      nlinarith [Real.pi_pos, hv.2]
    calc ‖a0 m v‖ * ‖(cut m δ v : ℂ) - 1‖ * ‖e v‖ ≤ ‖a0 m v‖ * 1 * 1 := by
          gcongr
          · exact he1 v
      _ ≤ _ := by linarith
  have hR : ‖∫ v in (m - 3 * δ)..m, (prof m δ v - a0 m v) * e v‖ ≤
      6 * π * δ / m ^ 2 * |m - (m - 3 * δ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [uIoc_of_le (by linarith)] at hv
    rw [prof_sub_a0, norm_mul, norm_mul]
    have h1 := norm_a0_le' hm v
    have h2 : ‖(cut m δ v : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith [cut_nonneg (m := m) (δ := δ) (v := v), cut_le_one (m := m) (δ := δ) (v := v)]
    have h3 : 2 * π * |m - v| / m ^ 2 ≤ 6 * π * δ / m ^ 2 := by
      rw [abs_of_nonneg (by linarith [hv.2])]
      apply div_le_div_of_nonneg_right _ hb.le
      nlinarith [Real.pi_pos, hv.1]
    calc ‖a0 m v‖ * ‖(cut m δ v : ℂ) - 1‖ * ‖e v‖ ≤ ‖a0 m v‖ * 1 * 1 := by
          gcongr
          · exact he1 v
      _ ≤ _ := by linarith
  rw [sub_zero, abs_of_pos (by linarith)] at hL
  rw [show m - (m - 3 * δ) = 3 * δ by ring, abs_of_pos (by linarith)] at hR
  calc _ ≤ ‖∫ v in (0 : ℝ)..(3 * δ), (prof m δ v - a0 m v) * e v‖ +
        ‖∫ v in (m - 3 * δ)..m, (prof m δ v - a0 m v) * e v‖ := norm_add_le _ _
    _ ≤ 6 * π * δ / m ^ 2 * (3 * δ) + 6 * π * δ / m ^ 2 * (3 * δ) := add_le_add hL hR
    _ = 36 * π * δ ^ 2 / m ^ 2 := by ring

section smooth

open Filter Topology

local notation "S" => smoothTransition

lemma S_smooth : ContDiff ℝ ∞ S := smoothTransition.contDiff

lemma S1_smooth : ContDiff ℝ ∞ (deriv S) := (contDiff_infty_iff_deriv.mp S_smooth).2

lemma S_hasDeriv (x : ℝ) : HasDerivAt S (deriv S x) x :=
  ((contDiff_infty_iff_deriv.mp S_smooth).1 x).hasDerivAt

lemma S1_hasDeriv (x : ℝ) : HasDerivAt (deriv S) (deriv (deriv S) x) x :=
  ((contDiff_infty_iff_deriv.mp S1_smooth).1 x).hasDerivAt

lemma S1_cont : Continuous (deriv S) := S1_smooth.continuous

lemma S2_cont : Continuous (deriv (deriv S)) := (contDiff_infty_iff_deriv.mp S1_smooth).2.continuous

lemma S_ev {x : ℝ} (hx : x < 0 ∨ 1 < x) : ∃ c : ℝ, S =ᶠ[𝓝 x] fun _ => c := by
  rcases hx with hx | hx
  · exact ⟨0, Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy =>
      smoothTransition.zero_of_nonpos (le_of_lt hy)⟩
  · exact ⟨1, Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy =>
      smoothTransition.one_of_one_le (le_of_lt hy)⟩

lemma S1_out {x : ℝ} (hx : x < 0 ∨ 1 < x) : deriv S x = 0 := by
  obtain ⟨c, hc⟩ := S_ev hx
  rw [hc.deriv_eq]; simp

lemma S2_out {x : ℝ} (hx : x < 0 ∨ 1 < x) : deriv (deriv S) x = 0 := by
  obtain ⟨c, hc⟩ := S_ev hx
  rw [hc.deriv.deriv_eq]; simp

lemma bound_of_out {f : ℝ → ℝ} (hf : Continuous f) (ho : ∀ x, x < 0 ∨ 1 < x → f x = 0) :
    ∃ M, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact hC x hx
  · rw [ho x (by simp only [mem_Icc, not_and_or, not_le] at hx; exact hx)]
    simpa using hC0

end smooth

def a1 (m v : ℝ) : ℂ := -(2 * π * I / m) * ex m v / m

def a2 (m v : ℝ) : ℂ := -(2 * π * I / m) ^ 2 * ex m v / m

lemma ex_hasDeriv (m v : ℝ) : HasDerivAt (ex m) (2 * π * I / m * ex m v) v := by
  have h : HasDerivAt (fun v : ℝ => 2 * π * I / m * (v : ℂ)) (2 * π * I / m * 1) v :=
    (hasDerivAt_id v).ofReal_comp.const_mul _
  have := h.cexp
  unfold ex
  convert this using 1
  ring

lemma a0_hasDeriv (m v : ℝ) : HasDerivAt (a0 m) (a1 m v) v := by
  have := ((ex_hasDeriv m v).const_sub 1).div_const (m : ℂ)
  unfold a0 a1
  convert this using 1
  ring

lemma a1_hasDeriv (m v : ℝ) : HasDerivAt (a1 m) (a2 m v) v := by
  have := ((ex_hasDeriv m v).const_mul (-(2 * π * I / m))).div_const (m : ℂ)
  unfold a1 a2
  convert this using 1
  ring

lemma a1_continuous (m : ℝ) : Continuous (a1 m) := by unfold a1 ex; fun_prop

lemma a2_continuous (m : ℝ) : Continuous (a2 m) := by unfold a2 ex; fun_prop

lemma norm_a1 {m : ℝ} (hm : 0 < m) (v : ℝ) : ‖a1 m v‖ = 2 * π / m ^ 2 := by
  unfold a1
  rw [norm_div, norm_mul, norm_neg, norm_ex, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Complex.norm_I, Complex.norm_ofNat]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm, abs_of_pos Real.pi_pos]
  field_simp

lemma norm_a2 {m : ℝ} (hm : 0 < m) (v : ℝ) : ‖a2 m v‖ = 4 * π ^ 2 / m ^ 3 := by
  unfold a2
  rw [norm_div, norm_mul, norm_neg, norm_ex, norm_pow, norm_div, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm, abs_of_pos Real.pi_pos]
  field_simp
  ring

lemma u_hasDeriv (m : ℝ) {g g1 : ℝ → ℝ} (hg : ∀ v, HasDerivAt g (g1 v) v) (v : ℝ) :
    HasDerivAt (fun v => a0 m v * ((g v : ℂ) - 1))
      (a1 m v * ((g v : ℂ) - 1) + a0 m v * (g1 v : ℂ)) v := by
  have h := (a0_hasDeriv m v).mul (((hg v).ofReal_comp).sub_const 1)
  convert h using 1

lemma u1_hasDeriv (m : ℝ) {g g1 g2 : ℝ → ℝ} (hg : ∀ v, HasDerivAt g (g1 v) v)
    (hg1 : ∀ v, HasDerivAt g1 (g2 v) v) (v : ℝ) :
    HasDerivAt (fun v => a1 m v * ((g v : ℂ) - 1) + a0 m v * (g1 v : ℂ))
      (a2 m v * ((g v : ℂ) - 1) + 2 * a1 m v * (g1 v : ℂ) + a0 m v * (g2 v : ℂ)) v := by
  have h := ((a1_hasDeriv m v).mul (((hg v).ofReal_comp).sub_const 1)).add
    ((a0_hasDeriv m v).mul ((hg1 v).ofReal_comp))
  convert h using 1
  ring

lemma ibp2 {u u1 u2 : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) (hu : ∀ v, HasDerivAt u (u1 v) v)
    (hu1 : ∀ v, HasDerivAt u1 (u2 v) v) (hu2 : Continuous u2) (a b : ℝ) :
    ∫ v in a..b, u v * cexp (c * v) =
      (u b * cexp (c * b) - u a * cexp (c * a)) / c -
        (u1 b * cexp (c * b) - u1 a * cexp (c * a)) / c ^ 2 +
          (∫ v in a..b, u2 v * cexp (c * v)) / c ^ 2 := by
  have hE : ∀ v : ℝ, HasDerivAt (fun v : ℝ => cexp (c * v) / c) (cexp (c * v)) v := by
    intro v
    have h : HasDerivAt (fun v : ℝ => c * (v : ℂ)) (c * 1) v :=
      (hasDerivAt_id v).ofReal_comp.const_mul _
    convert h.cexp.div_const c using 1
    field_simp
  have hE2 : ∀ v : ℝ, HasDerivAt (fun v : ℝ => cexp (c * v) / c ^ 2) (cexp (c * v) / c) v := by
    intro v
    convert (hE v).div_const c using 1
    funext w; rw [div_div, sq]
  have hu1c : Continuous u1 := continuous_iff_continuousAt.mpr fun v => (hu1 v).continuousAt
  have hec : Continuous fun v : ℝ => cexp (c * v) := by fun_prop
  have i1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun v _ => hu v) (fun v _ => hE v) (hu1c.intervalIntegrable _ _) (hec.intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun v _ => hu1 v) (fun v _ => hE2 v) (hu2.intervalIntegrable _ _)
    ((hec.div_const c).intervalIntegrable _ _)
  rw [i1]
  have e1 : ∫ v in a..b, u1 v * (cexp (c * v) / c) =
      (∫ v in a..b, u1 v * cexp (c * v)) / c := by
    rw [← intervalIntegral.integral_div]; congr 1; funext v; ring
  have e2 : ∫ v in a..b, u2 v * (cexp (c * v) / c ^ 2) =
      (∫ v in a..b, u2 v * cexp (c * v)) / c ^ 2 := by
    rw [← intervalIntegral.integral_div]; congr 1; funext v; ring
  have e3 : ∫ v in a..b, u1 v * cexp (c * v) =
      u1 b * (cexp (c * b) / c) - u1 a * (cexp (c * a) / c) -
        ∫ v in a..b, u2 v * (cexp (c * v) / c ^ 2) * c := by
    have := i2
    rw [show (fun v => u1 v * (cexp (c * v) / c)) = fun v => (u1 v * cexp (c * v)) / c by
      funext v; ring] at this
    rw [intervalIntegral.integral_div] at this
    have h' : (∫ v in a..b, u1 v * cexp (c * v)) =
        c * (u1 b * (cexp (c * b) / c ^ 2) - u1 a * (cexp (c * a) / c ^ 2) -
          ∫ v in a..b, u2 v * (cexp (c * v) / c ^ 2)) := by
      rw [← this]; field_simp
    rw [h', intervalIntegral.integral_mul_const]
    field_simp
  rw [e1, e3, intervalIntegral.integral_mul_const, e2]
  field_simp
  ring

def M1 : ℝ := Classical.choose (bound_of_out S1_cont fun _ h => S1_out h)

def M2 : ℝ := Classical.choose (bound_of_out S2_cont fun _ h => S2_out h)

lemma M1_spec : 0 ≤ M1 ∧ ∀ x, |deriv smoothTransition x| ≤ M1 :=
  Classical.choose_spec (bound_of_out S1_cont fun _ h => S1_out h)

lemma M2_spec : 0 ≤ M2 ∧ ∀ x, |deriv (deriv smoothTransition) x| ≤ M2 :=
  Classical.choose_spec (bound_of_out S2_cont fun _ h => S2_out h)

def Kp : ℝ := 4 * π ^ 2 + 4 * π * M1 + 4 * π * M2

lemma Kp_nonneg : 0 ≤ Kp := by
  have := M1_spec.1; have := M2_spec.1; have := Real.pi_pos
  unfold Kp; positivity

def gL (δ v : ℝ) : ℝ := smoothTransition ((v - δ) / δ)
def gL1 (δ v : ℝ) : ℝ := deriv smoothTransition ((v - δ) / δ) / δ
def gL2 (δ v : ℝ) : ℝ := deriv (deriv smoothTransition) ((v - δ) / δ) / δ ^ 2
def gR (m δ v : ℝ) : ℝ := smoothTransition ((m - δ - v) / δ)
def gR1 (m δ v : ℝ) : ℝ := -(deriv smoothTransition ((m - δ - v) / δ) / δ)
def gR2 (m δ v : ℝ) : ℝ := deriv (deriv smoothTransition) ((m - δ - v) / δ) / δ ^ 2

lemma gL_hasDeriv (δ v : ℝ) : HasDerivAt (gL δ) (gL1 δ v) v := by
  have hi : HasDerivAt (fun v : ℝ => (v - δ) / δ) (1 / δ) v :=
    ((hasDerivAt_id v).sub_const δ).div_const δ
  have := (S_hasDeriv ((v - δ) / δ)).comp v hi
  unfold gL gL1
  exact this.congr_deriv (by ring)

lemma gL1_hasDeriv (δ v : ℝ) : HasDerivAt (gL1 δ) (gL2 δ v) v := by
  have hi : HasDerivAt (fun v : ℝ => (v - δ) / δ) (1 / δ) v :=
    ((hasDerivAt_id v).sub_const δ).div_const δ
  have := ((S1_hasDeriv ((v - δ) / δ)).comp v hi).div_const δ
  unfold gL1 gL2
  exact this.congr_deriv (by ring)

lemma gR_hasDeriv (m δ v : ℝ) : HasDerivAt (gR m δ) (gR1 m δ v) v := by
  have hi : HasDerivAt (fun v : ℝ => (m - δ - v) / δ) (-1 / δ) v :=
    ((hasDerivAt_id v).const_sub (m - δ)).div_const δ
  have := (S_hasDeriv ((m - δ - v) / δ)).comp v hi
  unfold gR gR1
  exact this.congr_deriv (by ring)

lemma gR1_hasDeriv (m δ v : ℝ) : HasDerivAt (gR1 m δ) (gR2 m δ v) v := by
  have hi : HasDerivAt (fun v : ℝ => (m - δ - v) / δ) (-1 / δ) v :=
    ((hasDerivAt_id v).const_sub (m - δ)).div_const δ
  have := (((S1_hasDeriv ((m - δ - v) / δ)).comp v hi).div_const δ).neg
  unfold gR1 gR2
  exact this.congr_deriv (by ring)

lemma gL2_cont (δ : ℝ) : Continuous (gL2 δ) := by
  unfold gL2; have := S2_cont; fun_prop

lemma gR2_cont (m δ : ℝ) : Continuous (gR2 m δ) := by
  unfold gR2; have := S2_cont; fun_prop

def uu (m : ℝ) (g : ℝ → ℝ) (v : ℝ) : ℂ := a0 m v * ((g v : ℂ) - 1)
def uu1 (m : ℝ) (g g1 : ℝ → ℝ) (v : ℝ) : ℂ := a1 m v * ((g v : ℂ) - 1) + a0 m v * (g1 v : ℂ)
def uu2 (m : ℝ) (g g1 g2 : ℝ → ℝ) (v : ℝ) : ℂ :=
  a2 m v * ((g v : ℂ) - 1) + 2 * a1 m v * (g1 v : ℂ) + a0 m v * (g2 v : ℂ)

lemma uu_hasDeriv (m : ℝ) {g g1 : ℝ → ℝ} (hg : ∀ v, HasDerivAt g (g1 v) v) (v : ℝ) :
    HasDerivAt (uu m g) (uu1 m g g1 v) v := u_hasDeriv m hg v

lemma uu1_hasDeriv (m : ℝ) {g g1 g2 : ℝ → ℝ} (hg : ∀ v, HasDerivAt g (g1 v) v)
    (hg1 : ∀ v, HasDerivAt g1 (g2 v) v) (v : ℝ) :
    HasDerivAt (uu1 m g g1) (uu2 m g g1 g2 v) v := u1_hasDeriv m hg hg1 v

lemma uu2_cont (m : ℝ) {g g1 g2 : ℝ → ℝ} (hg : ∀ v, HasDerivAt g (g1 v) v)
    (hg1 : ∀ v, HasDerivAt g1 (g2 v) v) (hg2 : Continuous g2) : Continuous (uu2 m g g1 g2) := by
  have c0 : Continuous g := continuous_iff_continuousAt.mpr fun v => (hg v).continuousAt
  have c1 : Continuous g1 := continuous_iff_continuousAt.mpr fun v => (hg1 v).continuousAt
  have := a0_continuous m; have := a1_continuous m; have := a2_continuous m
  unfold uu2; fun_prop

lemma uu2_le {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ ≤ m) {g g1 g2 : ℝ → ℝ} {v : ℝ}
    (hg : 0 ≤ g v ∧ g v ≤ 1) (hg1 : |g1 v| ≤ M1 / δ) (hg2 : |g2 v| ≤ M2 / δ ^ 2)
    (ha : g2 v ≠ 0 → ‖a0 m v‖ ≤ 4 * π * δ / m ^ 2) :
    ‖uu2 m g g1 g2 v‖ ≤ Kp / (m ^ 2 * δ) := by
  have hpi := Real.pi_pos
  have hM1 := M1_spec.1
  have hM2 := M2_spec.1
  unfold uu2 Kp
  have t1 : ‖a2 m v * ((g v : ℂ) - 1)‖ ≤ 4 * π ^ 2 / (m ^ 2 * δ) := by
    rw [norm_mul, norm_a2 hm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have : |g v - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc 4 * π ^ 2 / m ^ 3 * |g v - 1| ≤ 4 * π ^ 2 / m ^ 3 * 1 := by gcongr
      _ ≤ 4 * π ^ 2 / (m ^ 2 * δ) := by
          rw [mul_one]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have e : m ^ 3 = m ^ 2 * m := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left hδm (by positivity)
  have t2 : ‖2 * a1 m v * (g1 v : ℂ)‖ ≤ 4 * π * M1 / (m ^ 2 * δ) := by
    rw [norm_mul, norm_mul, norm_a1 hm, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    calc 2 * (2 * π / m ^ 2) * |g1 v| ≤ 2 * (2 * π / m ^ 2) * (M1 / δ) := by gcongr
      _ = _ := by field_simp; ring
  have t3 : ‖a0 m v * (g2 v : ℂ)‖ ≤ 4 * π * M2 / (m ^ 2 * δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases h0 : g2 v = 0
    · rw [h0]; simp; positivity
    calc ‖a0 m v‖ * |g2 v| ≤ 4 * π * δ / m ^ 2 * (M2 / δ ^ 2) := by
          gcongr
          exact ha h0
      _ = _ := by field_simp
  calc _ ≤ ‖a2 m v * ((g v : ℂ) - 1)‖ + ‖2 * a1 m v * (g1 v : ℂ)‖ + ‖a0 m v * (g2 v : ℂ)‖ :=
        norm_add₃_le
    _ ≤ 4 * π ^ 2 / (m ^ 2 * δ) + 4 * π * M1 / (m ^ 2 * δ) + 4 * π * M2 / (m ^ 2 * δ) := by
        gcongr
    _ = _ := by ring

lemma uu2L_le {m δ v : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ ≤ m) (hv : 0 ≤ v) :
    ‖uu2 m (gL δ) (gL1 δ) (gL2 δ) v‖ ≤ Kp / (m ^ 2 * δ) := by
  refine uu2_le hm hδ hδm ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ ?_ ?_ ?_
  · unfold gL1; rw [abs_div, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right (M1_spec.2 _) hδ.le
  · unfold gL2; rw [abs_div, abs_of_pos (pow_pos hδ 2)]
    exact div_le_div_of_nonneg_right (M2_spec.2 _) (pow_pos hδ 2).le
  · intro h
    unfold gL2 at h
    have hx : ¬ ((v - δ) / δ < 0 ∨ 1 < (v - δ) / δ) := fun hx => h (by rw [S2_out hx]; simp)
    push Not at hx
    have : v ≤ 2 * δ := by
      have := hx.2; rw [div_le_iff₀ hδ] at this; linarith
    refine (norm_a0_le hm v).trans ?_
    rw [abs_of_nonneg hv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Real.pi_pos]

lemma uu2R_le {m δ v : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ ≤ m) (hv : v ≤ m) :
    ‖uu2 m (gR m δ) (gR1 m δ) (gR2 m δ) v‖ ≤ Kp / (m ^ 2 * δ) := by
  refine uu2_le hm hδ hδm ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ ?_ ?_ ?_
  · unfold gR1; rw [abs_neg, abs_div, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right (M1_spec.2 _) hδ.le
  · unfold gR2; rw [abs_div, abs_of_pos (pow_pos hδ 2)]
    exact div_le_div_of_nonneg_right (M2_spec.2 _) (pow_pos hδ 2).le
  · intro h
    unfold gR2 at h
    have hx : ¬ ((m - δ - v) / δ < 0 ∨ 1 < (m - δ - v) / δ) := fun hx => h (by rw [S2_out hx]; simp)
    push Not at hx
    have : m - v ≤ 2 * δ := by
      have := hx.2; rw [div_le_iff₀ hδ] at this; linarith
    refine (norm_a0_le' hm v).trans ?_
    rw [abs_of_nonneg (by linarith)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Real.pi_pos]

lemma norm_e (x v : ℝ) : ‖cexp (-(x : ℂ) * I * v)‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma e_self {m : ℝ} (hm : 0 < m) (j : ℤ) : cexp (-((2 * π * j / m : ℝ) : ℂ) * I * (m : ℝ)) = 1 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : -((2 * π * j / m : ℝ) : ℂ) * I * (m : ℝ) = ((-j : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma two_div (δ : ℝ) (hδ : 0 < δ) : (3 * δ - δ) / δ = 2 := by field_simp; ring

lemma bL0 (m δ : ℝ) : uu m (gL δ) 0 = 0 := by simp [uu, a0_zero]

lemma bL3 {δ : ℝ} (m : ℝ) (hδ : 0 < δ) : uu m (gL δ) (3 * δ) = 0 := by
  unfold uu gL
  rw [two_div δ hδ, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
  simp

lemma b1L0 {δ : ℝ} (m : ℝ) (hδ : 0 < δ) : uu1 m (gL δ) (gL1 δ) 0 = -a1 m 0 := by
  have : (0 - δ) / δ = -1 := by rw [zero_sub, neg_div, div_self hδ.ne']
  unfold uu1 gL
  rw [this, smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), a0_zero]
  simp

lemma b1L3 {δ : ℝ} (m : ℝ) (hδ : 0 < δ) : uu1 m (gL δ) (gL1 δ) (3 * δ) = 0 := by
  unfold uu1 gL gL1
  rw [two_div δ hδ, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
    S1_out (Or.inr (show (1 : ℝ) < 2 by norm_num))]
  simp

lemma bR3 {m δ : ℝ} (hδ : 0 < δ) : uu m (gR m δ) (m - 3 * δ) = 0 := by
  have : (m - δ - (m - 3 * δ)) / δ = 2 := by field_simp; ring
  unfold uu gR
  rw [this, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
  simp

lemma bRm {m : ℝ} (δ : ℝ) (hm : 0 < m) : uu m (gR m δ) m = 0 := by
  simp [uu, a0_self hm.ne']

lemma b1Rm {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) : uu1 m (gR m δ) (gR1 m δ) m = -a1 m 0 := by
  have : (m - δ - m) / δ = -1 := by
    rw [show m - δ - m = -δ by ring, neg_div, div_self hδ.ne']
  have ha : a1 m m = a1 m 0 := by simp [a1, ex_self hm.ne', ex_zero]
  unfold uu1 gR
  rw [this, smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), a0_self hm.ne', ha]
  simp

lemma b1R3 {m δ : ℝ} (hδ : 0 < δ) : uu1 m (gR m δ) (gR1 m δ) (m - 3 * δ) = 0 := by
  have : (m - δ - (m - 3 * δ)) / δ = 2 := by field_simp; ring
  unfold uu1 gR gR1
  rw [this, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
    S1_out (Or.inr (show (1 : ℝ) < 2 by norm_num))]
  simp

theorem bound2 {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ ≤ m / 6) {j : ℤ} (hj : j ≠ 0) :
    ‖∫ v in (0 : ℝ)..m, (prof m δ v - a0 m v) * cexp (-((2 * π * j / m : ℝ) : ℂ) * I * v)‖ ≤
      6 * Kp / (4 * π ^ 2 * j ^ 2) := by
  have hpi := Real.pi_pos
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  set x : ℝ := 2 * π * j / m with hx
  have hx0 : x ≠ 0 := by rw [hx]; positivity
  set c : ℂ := -(x : ℂ) * I with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; simp [hx0]
  have hcn : ‖c‖ = |x| := by
    rw [hc, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hcont : Continuous fun v : ℝ => (prof m δ v - a0 m v) * cexp (c * v) :=
    ((prof_continuous m δ).sub (a0_continuous m)).mul (by fun_prop)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ => (prof m δ v - a0 m v) * cexp (c * v))
      MeasureTheory.volume a b := fun a b => hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 * δ)) (hi (3 * δ) m),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (3 * δ) (m - 3 * δ)) (hi (m - 3 * δ) m)]
  have hmid : ∫ v in (3 * δ)..(m - 3 * δ), (prof m δ v - a0 m v) * cexp (c * v) = 0 := by
    rw [← intervalIntegral.integral_zero]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith)] at hv
    rw [prof_sub_a0, cut_one hδ (by linarith [hv.1]) (by linarith [hv.2])]
    simp
  have hL : ∫ v in (0 : ℝ)..(3 * δ), (prof m δ v - a0 m v) * cexp (c * v) =
      ∫ v in (0 : ℝ)..(3 * δ), uu m (gL δ) v * cexp (c * v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith)] at hv
    rw [prof_sub_a0, cut_left hδ (by linarith [hv.2])]
    rfl
  have hR : ∫ v in (m - 3 * δ)..m, (prof m δ v - a0 m v) * cexp (c * v) =
      ∫ v in (m - 3 * δ)..m, uu m (gR m δ) v * cexp (c * v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith)] at hv
    rw [prof_sub_a0, cut_right hδ (by linarith [hv.1])]
    rfl
  have em : cexp (c * (m : ℝ)) = 1 := e_self hm j
  have e0 : cexp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
  have key : (∫ v in (0 : ℝ)..(3 * δ), uu m (gL δ) v * cexp (c * v)) +
      (∫ v in (m - 3 * δ)..m, uu m (gR m δ) v * cexp (c * v)) =
      ((∫ v in (0 : ℝ)..(3 * δ), uu2 m (gL δ) (gL1 δ) (gL2 δ) v * cexp (c * v)) +
        ∫ v in (m - 3 * δ)..m, uu2 m (gR m δ) (gR1 m δ) (gR2 m δ) v * cexp (c * v)) / c ^ 2 := by
    rw [ibp2 hc0 (uu_hasDeriv m (gL_hasDeriv δ)) (uu1_hasDeriv m (gL_hasDeriv δ) (gL1_hasDeriv δ))
      (uu2_cont m (gL_hasDeriv δ) (gL1_hasDeriv δ) (gL2_cont δ)) 0 (3 * δ),
      ibp2 hc0 (uu_hasDeriv m (gR_hasDeriv m δ)) (uu1_hasDeriv m (gR_hasDeriv m δ) (gR1_hasDeriv m δ))
      (uu2_cont m (gR_hasDeriv m δ) (gR1_hasDeriv m δ) (gR2_cont m δ)) (m - 3 * δ) m,
      bL0, bL3 m hδ, b1L0 m hδ, b1L3 m hδ, bR3 hδ, bRm δ hm, b1Rm hm hδ, b1R3 hδ, em, e0]
    field_simp
    ring
  rw [hmid, zero_add, hL, hR, key]
  have hb : ∀ {a b : ℝ} {g g1 g2 : ℝ → ℝ}, a ≤ b →
      (∀ v ∈ Set.uIoc a b, ‖uu2 m g g1 g2 v‖ ≤ Kp / (m ^ 2 * δ)) →
      ‖∫ v in a..b, uu2 m g g1 g2 v * cexp (c * v)‖ ≤ Kp / (m ^ 2 * δ) * (b - a) := by
    intro a b g g1 g2 hab h
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun v => uu2 m g g1 g2 v * cexp (c * v)) (C := Kp / (m ^ 2 * δ)) fun v hv => by
        rw [norm_mul, hc, norm_e, mul_one]; exact h v hv
    rwa [abs_of_nonneg (by linarith)] at this
  have h1 := hb (a := 0) (b := 3 * δ) (by linarith) fun v hv => by
    rw [uIoc_of_le (by linarith)] at hv
    exact uu2L_le hm hδ (by linarith) hv.1.le
  have h2 := hb (a := m - 3 * δ) (b := m) (by linarith) fun v hv => by
    rw [uIoc_of_le (by linarith)] at hv
    exact uu2R_le hm hδ (by linarith) hv.2
  have hK := Kp_nonneg
  rw [norm_div, norm_pow, hcn, sq_abs]
  have hx2 : 0 < x ^ 2 := by positivity
  rw [div_le_iff₀ hx2]
  calc _ ≤ Kp / (m ^ 2 * δ) * (3 * δ - 0) + Kp / (m ^ 2 * δ) * (m - (m - 3 * δ)) :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 6 * Kp / m ^ 2 := by field_simp; ring
    _ = 6 * Kp / (4 * π ^ 2 * j ^ 2) * x ^ 2 := by rw [hx]; field_simp; ring

lemma tail_pos (N : ℕ) (S : Finset ℤ) (hS : ∀ j ∈ S, (N : ℤ) < j) :
    ∑ j ∈ S, ((j : ℝ) ^ 2)⁻¹ ≤ 2 / (N + 1) := by
  have hinj : Set.InjOn Int.toNat S := fun a ha b hb h => by
    have := hS a ha; have := hS b hb; omega
  have e : ∑ j ∈ S, ((j : ℝ) ^ 2)⁻¹ = ∑ k ∈ S.image Int.toNat, ((k : ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := hS j hj
    have h0 : (0 : ℤ) ≤ j := by omega
    rw [show ((j.toNat : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast Int.toNat_of_nonneg h0]
  rw [e]
  set B := (S.image Int.toNat).sup id + 1
  have hsub : S.image Int.toNat ⊆ Finset.Ioo N B := by
    intro k hk
    rw [Finset.mem_Ioo]
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    constructor
    · have := hS j hj; omega
    · have := Finset.le_sup (f := id) hk; simp only [id] at this; omega
  calc ∑ k ∈ S.image Int.toNat, ((k : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Finset.Ioo N B, ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 / (N + 1) := sum_Ioo_inv_sq_le N B

lemma tail_sum (N : ℕ) (S : Finset ℤ) (hS : ∀ j ∈ S, (N : ℤ) < |j|) :
    ∑ j ∈ S, ((j : ℝ) ^ 2)⁻¹ ≤ 4 / (N + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => 0 < j)]
  have h1 := tail_pos N (S.filter (fun j => 0 < j)) fun j hj => by
    rw [Finset.mem_filter] at hj
    have := hS j hj.1; rw [abs_of_pos hj.2] at this; exact this
  have e : ∑ j ∈ S.filter (fun j => ¬ 0 < j), ((j : ℝ) ^ 2)⁻¹ =
      ∑ j ∈ (S.filter (fun j => ¬ 0 < j)).image Neg.neg, ((j : ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_image fun a _ b _ h => neg_injective h]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have h2 := tail_pos N ((S.filter (fun j => ¬ 0 < j)).image Neg.neg) fun k hk => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter] at hj
    have := hS j hj.1
    rw [abs_of_nonpos (by push Not at hj; exact hj.2)] at this
    exact this
  rw [e]
  have : (4 : ℝ) / (N + 1) = 2 / (N + 1) + 2 / (N + 1) := by ring
  linarith

lemma cj_le {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδm : δ ≤ m / 6) (j : ℤ) :
    |ph m δ (2 * π * j / m) - tgt j| ≤ 36 * π * δ ^ 2 / m ^ 2 ∧
      (j ≠ 0 → |ph m δ (2 * π * j / m) - tgt j| ≤ 6 * Kp / (4 * π ^ 2 * j ^ 2)) := by
  rw [ph_lattice hm, add_sub_cancel_left]
  set c := ∫ v in (0 : ℝ)..m, (prof m δ v - a0 m v) * cexp (-((2 * π * j / m : ℝ) : ℂ) * I * v)
  have hre : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c
  refine ⟨hre.trans (bound1 hm hδ hδm (by fun_prop) fun v => (norm_e _ v).le), fun hj => ?_⟩
  exact hre.trans (bound2 hm hδ hδm hj)

theorem sampling {m : ℝ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ m / 6 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ S : Finset ℤ,
      ∑ j ∈ S, |ph m δ (2 * π * j / m) - tgt j| ≤ ε := by
  have hpi := Real.pi_pos
  have hK := Kp_nonneg
  set N : ℕ := ⌈12 * Kp / (π ^ 2 * ε)⌉₊
  have hN : 6 * Kp / (π ^ 2 * (N + 1)) ≤ ε / 2 := by
    have h1 : 12 * Kp / (π ^ 2 * ε) ≤ N := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  set δ₀ := min (m / 6) (min 1 (ε * m ^ 2 / (72 * π * (2 * N + 1))))
  refine ⟨δ₀, by positivity, min_le_left _ _, fun δ hδ hδ0 S => ?_⟩
  have hδm : δ ≤ m / 6 := hδ0.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδe : δ ≤ ε * m ^ 2 / (72 * π * (2 * N + 1)) :=
    hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => |j| ≤ (N : ℤ))]
  have hA : ∑ j ∈ S.filter (fun j => |j| ≤ (N : ℤ)), |ph m δ (2 * π * j / m) - tgt j| ≤ ε / 2 := by
    have hcard : ((S.filter (fun j => |j| ≤ (N : ℤ))).card : ℝ) ≤ 2 * N + 1 := by
      have hsub : S.filter (fun j => |j| ≤ (N : ℤ)) ⊆ Finset.Icc (-(N : ℤ)) N := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_Icc]
        exact abs_le.mp hj.2
      have := Finset.card_le_card hsub
      rw [Int.card_Icc] at this
      have e : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [e] at this
      exact_mod_cast this
    calc _ ≤ ∑ j ∈ S.filter (fun j => |j| ≤ (N : ℤ)), 36 * π * δ ^ 2 / m ^ 2 :=
          Finset.sum_le_sum fun j _ => (cj_le hm hδ hδm j).1
      _ = (S.filter (fun j => |j| ≤ (N : ℤ))).card * (36 * π * δ ^ 2 / m ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * N + 1) * (36 * π * δ / m ^ 2) := by
          gcongr
          nlinarith
      _ ≤ (2 * N + 1) * (36 * π * (ε * m ^ 2 / (72 * π * (2 * N + 1))) / m ^ 2) := by gcongr
      _ = ε / 2 := by field_simp; ring
  have hB : ∑ j ∈ S.filter (fun j => ¬ |j| ≤ (N : ℤ)), |ph m δ (2 * π * j / m) - tgt j| ≤
      ε / 2 := by
    calc _ ≤ ∑ j ∈ S.filter (fun j => ¬ |j| ≤ (N : ℤ)), 6 * Kp / (4 * π ^ 2) * ((j : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_filter] at hj
          have hj0 : j ≠ 0 := by
            rintro rfl; simp at hj
          refine ((cj_le hm hδ hδm j).2 hj0).trans (le_of_eq ?_)
          field_simp
      _ = 6 * Kp / (4 * π ^ 2) * ∑ j ∈ S.filter (fun j => ¬ |j| ≤ (N : ℤ)), ((j : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 6 * Kp / (4 * π ^ 2) * (4 / (N + 1)) := by
          gcongr
          exact tail_sum N _ fun j hj => by
            rw [Finset.mem_filter] at hj; push Not at hj; exact hj.2
      _ = 6 * Kp / (π ^ 2 * (N + 1)) := by field_simp
      _ ≤ ε / 2 := hN
  linarith

lemma prof_smooth (m δ : ℝ) : ContDiff ℝ ∞ (prof m δ) := by
  have hS := S_smooth
  have hof : ContDiff ℝ ∞ (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have ha : ContDiff ℝ ∞ (a0 m) := by unfold a0 ex; fun_prop
  have hc : ContDiff ℝ ∞ (cut m δ) := by unfold cut; fun_prop
  unfold prof
  exact ha.mul (Complex.ofRealCLM.contDiff.comp hc)

lemma prof_zero {m δ v : ℝ} (hδ : 0 < δ) (hv : v ≤ δ ∨ m - δ ≤ v) : prof m δ v = 0 := by
  unfold prof
  rcases hv with hv | hv
  · rw [cut_zero_left hδ hv]; simp
  · rw [cut_zero_right hδ hv]; simp

lemma norm_prof_le {m δ : ℝ} (hm : 0 < m) (v : ℝ) : ‖prof m δ v‖ ≤ 2 / m := by
  unfold prof
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg cut_nonneg]
  calc ‖a0 m v‖ * cut m δ v ≤ 2 / m * 1 :=
        mul_le_mul (norm_a0_le_two hm v) cut_le_one cut_nonneg (by positivity)
    _ = 2 / m := mul_one _

theorem ph_lip {m δ : ℝ} (hm : 0 < m) (x y : ℝ) : |ph m δ x - ph m δ y| ≤ 2 * m * |x - y| := by
  unfold ph
  have hc : ∀ x : ℝ, Continuous fun v : ℝ => prof m δ v * cexp (-(x : ℂ) * I * v) := fun x =>
    (prof_continuous m δ).mul (by fun_prop)
  rw [← Complex.sub_re, ← intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _)
    ((hc y).intervalIntegrable _ _)]
  refine (Complex.abs_re_le_norm _).trans ?_
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := m)
    (f := fun v : ℝ => prof m δ v * cexp (-(x : ℂ) * I * v) - prof m δ v * cexp (-(y : ℂ) * I * v))
    (C := 2 * |x - y|) fun v hv => by
      rw [uIoc_of_le hm.le] at hv
      rw [← mul_sub, norm_mul]
      have e : cexp (-(x : ℂ) * I * v) - cexp (-(y : ℂ) * I * v) =
          cexp (-(y : ℂ) * I * v) * (cexp (I * ((-((x - y) * v) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [e, norm_mul, norm_e, one_mul]
      have h1 := norm_exp_I_mul_ofReal_sub_one_le (x := -((x - y) * v))
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hv.1] at h1
      calc ‖prof m δ v‖ * ‖cexp (I * ((-((x - y) * v) : ℝ) : ℂ)) - 1‖ ≤ 2 / m * (|x - y| * m) := by
            gcongr
            · exact norm_prof_le hm v
            · exact h1.trans (by gcongr; exact hv.2)
        _ = 2 * |x - y| := by field_simp
  rw [sub_zero, abs_of_pos hm] at this
  linarith

theorem ph_dec {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) : ∃ C, ∀ x, |ph m δ x| ≤ C / (1 + x ^ 2) := by
  have hsm := prof_smooth m δ
  have h1 := contDiff_infty_iff_deriv.mp hsm
  have h2 := contDiff_infty_iff_deriv.mp h1.2
  have hd0 : ∀ v, HasDerivAt (prof m δ) (deriv (prof m δ) v) v := fun v => (h1.1 v).hasDerivAt
  have hd1 : ∀ v, HasDerivAt (deriv (prof m δ)) (deriv (deriv (prof m δ)) v) v :=
    fun v => (h2.1 v).hasDerivAt
  have hc2 : Continuous (deriv (deriv (prof m δ))) := h2.2.continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := m)).exists_bound_of_continuousOn
    hc2.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hm.le⟩)
  have hz0 : prof m δ =ᶠ[nhds 0] fun _ => 0 :=
    Filter.eventually_of_mem (Iio_mem_nhds hδ) fun v hv => prof_zero hδ (Or.inl (le_of_lt hv))
  have hzm : prof m δ =ᶠ[nhds m] fun _ => 0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds (show m - δ < m by linarith)) fun v hv =>
      prof_zero hδ (Or.inr (le_of_lt hv))
  have p0 : prof m δ 0 = 0 := hz0.eq_of_nhds
  have pm : prof m δ m = 0 := hzm.eq_of_nhds
  have d0 : deriv (prof m δ) 0 = 0 := by rw [hz0.deriv_eq]; simp
  have dm : deriv (prof m δ) m = 0 := by rw [hzm.deriv_eq]; simp
  refine ⟨4 + 2 * B * m, fun x => ?_⟩
  have hx1 : 0 < 1 + x ^ 2 := by positivity
  have hsmall : |ph m δ x| ≤ 2 := by
    unfold ph
    refine (Complex.abs_re_le_norm _).trans ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := m)
      (f := fun v : ℝ => prof m δ v * cexp (-(x : ℂ) * I * v)) (C := 2 / m) fun v _ => by
        rw [norm_mul, norm_e, mul_one]; exact norm_prof_le hm v
    rw [sub_zero, abs_of_pos hm] at this
    calc _ ≤ 2 / m * m := this
      _ = 2 := by field_simp
  by_cases hx : x ^ 2 ≤ 1
  · rw [le_div_iff₀ hx1]
    nlinarith [abs_nonneg (ph m δ x)]
  · push Not at hx
    have hxne : x ≠ 0 := by rintro rfl; norm_num at hx
    set c : ℂ := -(x : ℂ) * I
    have hc0 : c ≠ 0 := by simp [c, hxne]
    have hcn : ‖c‖ = |x| := by
      simp only [c]
      rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hi := ibp2 hc0 hd0 hd1 hc2 0 m
    rw [p0, pm, d0, dm] at hi
    have hbig : |ph m δ x| ≤ B * m / x ^ 2 := by
      unfold ph
      refine (Complex.abs_re_le_norm _).trans ?_
      have e : ∫ v in (0 : ℝ)..m, prof m δ v * cexp (-(x : ℂ) * I * v) =
          ∫ v in (0 : ℝ)..m, prof m δ v * cexp (c * v) := rfl
      rw [e, hi]
      simp only [zero_mul, sub_self, zero_div, zero_add]
      rw [norm_div, norm_pow, hcn, sq_abs, div_le_div_iff_of_pos_right (by positivity)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := m)
        (f := fun v : ℝ => deriv (deriv (prof m δ)) v * cexp (c * v)) (C := B) fun v hv => by
          rw [uIoc_of_le hm.le] at hv
          rw [norm_mul]
          simp only [c]
          rw [norm_e, mul_one]
          exact hB v ⟨hv.1.le, hv.2⟩
      rw [sub_zero, abs_of_pos hm] at this
      exact this
    rw [le_div_iff₀ hx1]
    have hx2 : 0 < x ^ 2 := by positivity
    have : B * m / x ^ 2 * (1 + x ^ 2) ≤ 2 * B * m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hx2]
      nlinarith [mul_nonneg hB0 hm.le]
    nlinarith [abs_nonneg (ph m δ x), mul_le_mul_of_nonneg_right hbig hx1.le]

end Selberg.Artin.Profile
