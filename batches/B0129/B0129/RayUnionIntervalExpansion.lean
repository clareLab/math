module

public import B0129.RayUnionIntervalSets
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace B0129

open MeasureTheory Real Set Filter Topology
open B0070

theorem abs_sub_sub_mul_le_half {g g' g'' : ℝ → ℝ} {L b h : ℝ} (hh : 0 ≤ h)
    (hg : ∀ x ∈ Icc b (b + h), HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc b (b + h), HasDerivAt g' (g'' x) x)
    (hL : ∀ x ∈ Icc b (b + h), |g'' x| ≤ L) :
    |g (b + h) - g b - g' b * h| ≤ L * h ^ 2 / 2 := by
  have hb : b ∈ Icc b (b + h) := ⟨le_rfl, by linarith⟩
  have hbh : b + h ∈ Icc b (b + h) := ⟨by linarith, le_rfl⟩
  have hlip : ∀ x ∈ Icc b (b + h), |g' x - g' b| ≤ L * (x - b) := by
    intro x hx
    have hsub : Icc b x ⊆ Icc b (b + h) := Icc_subset_Icc le_rfl hx.2
    have := (convex_Icc b x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
      (fun y hy ↦ (hg' y (hsub hy)).hasDerivWithinAt)
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hL y (hsub hy)) ⟨le_rfl, hx.1⟩
      ⟨hx.1, le_rfl⟩
    rwa [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ x - b by linarith [hx.1])] at this
  have hdp : ∀ x ∈ Icc b (b + h), HasDerivAt
      (fun x ↦ g x - g b - g' b * (x - b) - L * (x - b) ^ 2 / 2)
      (g' x - g' b - L * (x - b)) x := by
    intro x hx
    have h1 := ((hg x hx).sub_const (g b)).sub (((hasDerivAt_id' x).sub_const b).const_mul (g' b))
    have h2 := (((hasDerivAt_id' x).sub_const b).pow 2).const_mul L |>.div_const 2
    refine (h1.sub h2).congr_deriv ?_
    simp
    ring
  have hdm : ∀ x ∈ Icc b (b + h), HasDerivAt
      (fun x ↦ g x - g b - g' b * (x - b) + L * (x - b) ^ 2 / 2)
      (g' x - g' b + L * (x - b)) x := by
    intro x hx
    have h1 := ((hg x hx).sub_const (g b)).sub (((hasDerivAt_id' x).sub_const b).const_mul (g' b))
    have h2 := (((hasDerivAt_id' x).sub_const b).pow 2).const_mul L |>.div_const 2
    refine (h1.add h2).congr_deriv ?_
    simp
    ring
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc b (b + h))
    (HasDerivAt.continuousOn hdp)
    (fun x hx ↦ (hdp x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hdp x (interior_subset hx)).deriv]
      have := (abs_le.1 (hlip x (interior_subset hx))).2
      linarith)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc b (b + h))
    (HasDerivAt.continuousOn hdm)
    (fun x hx ↦ (hdm x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hdm x (interior_subset hx)).deriv]
      have := (abs_le.1 (hlip x (interior_subset hx))).1
      linarith)
  have k1 := hanti hb hbh (by linarith)
  have k2 := hmono hb hbh (by linarith)
  simp only [sub_self, mul_zero, add_sub_cancel_left] at k1 k2
  rw [abs_le]
  constructor <;> nlinarith

theorem sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ exp x := by
  have h1 := quadratic_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith)
  have h2 : exp x = exp (x / 2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
  have h3 : x ≤ 1 + x / 2 + (x / 2) ^ 2 / 2 := by nlinarith [sq_nonneg (x / 2 - 1)]
  rw [h2]
  exact pow_le_pow_left₀ hx (h3.trans h1) 2

theorem exp_neg_le_inv_sq {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 1 / x ^ 2 := by
  rw [exp_neg, one_div]
  exact inv_anti₀ (by positivity) (sq_le_exp hx.le)

theorem sqrt_eq_exp_log_div_two {u : ℝ} (hu : 0 < u) : √u = exp (log u / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu]
  ring_nf

theorem hasDerivAt_rayUnionInterval_exponent (t : ℝ) {v : ℝ} (hv : v < 2) :
    HasDerivAt (fun v ↦ -t ^ 2 / (2 - v) - log (2 - v) / 2)
      (-t ^ 2 / (2 - v) ^ 2 + 1 / (2 * (2 - v))) v := by
  have hu : (2 : ℝ) - v ≠ 0 := by linarith
  have h1 : HasDerivAt (fun v : ℝ ↦ 2 - v) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 2
  have h2 := (h1.inv hu).const_mul (-t ^ 2)
  have h3 := (h1.log hu).div_const 2
  refine (h2.sub h3).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · field_simp
    ring
  · filter_upwards with x
    simp [div_eq_mul_inv]

theorem hasDerivAt_rayUnionInterval_exponent_deriv (t : ℝ) {v : ℝ} (hv : v < 2) :
    HasDerivAt (fun v ↦ -t ^ 2 / (2 - v) ^ 2 + 1 / (2 * (2 - v)))
      (-2 * t ^ 2 / (2 - v) ^ 3 + 1 / (2 * (2 - v) ^ 2)) v := by
  have hu : (2 : ℝ) - v ≠ 0 := by linarith
  have h1 : HasDerivAt (fun v : ℝ ↦ 2 - v) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub 2
  have h2 := ((h1.pow 2).inv (pow_ne_zero 2 hu)).const_mul (-t ^ 2)
  have h3 := ((h1.const_mul 2).inv (mul_ne_zero two_ne_zero hu))
  refine (h2.add h3).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [Pi.pow_apply]
    field_simp
    ring
  · filter_upwards with x
    simp [div_eq_mul_inv]

theorem exp_rayUnionInterval_exponent_div {t v : ℝ} (hv : v < 2) :
    exp (-t ^ 2 / (2 - v) - log (2 - v) / 2) / π = exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) := by
  rw [exp_sub, ← sqrt_eq_exp_log_div_two (by linarith)]
  field_simp

theorem abs_rayUnionInterval_exponent_deriv_le {t x : ℝ} (hx1 : x ≤ 1) :
    |-t ^ 2 / (2 - x) ^ 2 + 1 / (2 * (2 - x))| ≤ t ^ 2 + 1 / 2 := by
  have hu1 : 1 ≤ 2 - x := by linarith
  have h1 : t ^ 2 / (2 - x) ^ 2 ≤ t ^ 2 :=
    div_le_self (sq_nonneg t) (one_le_pow₀ hu1)
  have h2 : 1 / (2 * (2 - x)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 0 ≤ t ^ 2 / (2 - x) ^ 2 := by positivity
  have h4 : 0 ≤ 1 / (2 * (2 - x)) := by positivity
  rw [abs_le, neg_div]
  constructor <;> linarith

theorem abs_rayUnionInterval_exponent_second_le {t x : ℝ} (hx1 : x ≤ 1) :
    |-2 * t ^ 2 / (2 - x) ^ 3 + 1 / (2 * (2 - x) ^ 2)| ≤ 2 * t ^ 2 + 1 / 2 := by
  have hu1 : 1 ≤ 2 - x := by linarith
  have h1 : 2 * t ^ 2 / (2 - x) ^ 3 ≤ 2 * t ^ 2 :=
    div_le_self (by positivity) (one_le_pow₀ hu1)
  have h2 : 1 / (2 * (2 - x) ^ 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ (n := 2) hu1])
  have h3 : 0 ≤ 2 * t ^ 2 / (2 - x) ^ 3 := by positivity
  have h4 : 0 ≤ 1 / (2 * (2 - x) ^ 2) := by positivity
  rw [abs_le, show -2 * t ^ 2 / (2 - x) ^ 3 = -(2 * t ^ 2 / (2 - x) ^ 3) by ring]
  constructor <;> linarith

theorem rayUnionInterval_first_term_taylor (t : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) - √2 * exp (-t ^ 2 / 2) / π / 2 -
        √2 * exp (-t ^ 2 / 2) / π / 2 * ((1 - t ^ 2) / 4) * v| ≤
      (2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π) * v ^ 2 := by
  set ℓ : ℝ → ℝ := fun v ↦ -t ^ 2 / (2 - v) - log (2 - v) / 2
  set ℓ' : ℝ → ℝ := fun v ↦ -t ^ 2 / (2 - v) ^ 2 + 1 / (2 * (2 - v))
  set ℓ'' : ℝ → ℝ := fun v ↦ -2 * t ^ 2 / (2 - v) ^ 3 + 1 / (2 * (2 - v) ^ 2)
  have hpi := pi_pos
  have hdg : ∀ x ∈ Icc 0 (0 + v), HasDerivAt (fun v ↦ exp (ℓ v) / π)
      (exp (ℓ x) * ℓ' x / π) x := fun x hx ↦
    ((hasDerivAt_rayUnionInterval_exponent t (by linarith [hx.2])).exp).div_const π
  have hdg' : ∀ x ∈ Icc 0 (0 + v), HasDerivAt (fun v ↦ exp (ℓ v) * ℓ' v / π)
      (exp (ℓ x) * (ℓ' x ^ 2 + ℓ'' x) / π) x := by
    intro x hx
    have hx2 : x < 2 := by linarith [hx.2]
    refine (((hasDerivAt_rayUnionInterval_exponent t hx2).exp.mul
      (hasDerivAt_rayUnionInterval_exponent_deriv t hx2)).div_const π).congr_deriv ?_
    simp only [ℓ', ℓ'']
    ring
  have hbound : ∀ x ∈ Icc 0 (0 + v), |exp (ℓ x) * (ℓ' x ^ 2 + ℓ'' x) / π| ≤
      2 * ((2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π)) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := by linarith [hx.2]
    have hℓ : ℓ x ≤ 0 := by
      simp only [ℓ]
      have : 0 ≤ log (2 - x) := Real.log_nonneg (by linarith)
      have : -t ^ 2 / (2 - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
      linarith
    have he : exp (ℓ x) ≤ 1 := exp_le_one_iff.2 hℓ
    have he0 : 0 < exp (ℓ x) := exp_pos _
    have h1 := abs_rayUnionInterval_exponent_deriv_le (t := t) hx1
    have h2 := abs_rayUnionInterval_exponent_second_le (t := t) hx1
    have h3 : ℓ' x ^ 2 ≤ (t ^ 2 + 1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : |ℓ' x ^ 2 + ℓ'' x| ≤ (t ^ 2 + 1 / 2) ^ 2 + (2 * t ^ 2 + 1 / 2) := by
      have := abs_add_le (ℓ' x ^ 2) (ℓ'' x)
      rw [abs_of_nonneg (sq_nonneg (ℓ' x))] at this
      linarith
    rw [abs_div, abs_mul, abs_of_pos he0, abs_of_pos hpi]
    calc exp (ℓ x) * |ℓ' x ^ 2 + ℓ'' x| / π ≤ 1 * ((t ^ 2 + 1 / 2) ^ 2 + (2 * t ^ 2 + 1 / 2)) / π :=
          div_le_div_of_nonneg_right (mul_le_mul he h4 (abs_nonneg _) zero_le_one) hpi.le
      _ = _ := by field_simp; ring
  have hT := abs_sub_sub_mul_le_half (hv0 : 0 ≤ v) hdg hdg' hbound
  rw [zero_add] at hT
  have hg : ∀ x, x < 2 → exp (ℓ x) / π = exp (-t ^ 2 / (2 - x)) / (π * √(2 - x)) :=
    fun x hx ↦ exp_rayUnionInterval_exponent_div hx
  have h0 : exp (ℓ 0) / π = √2 * exp (-t ^ 2 / 2) / π / 2 := by
    rw [hg 0 (by norm_num), show (2 : ℝ) - 0 = 2 by norm_num]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have h0' : exp (ℓ 0) * ℓ' 0 / π = √2 * exp (-t ^ 2 / 2) / π / 2 * ((1 - t ^ 2) / 4) := by
    rw [mul_div_right_comm, h0]
    simp only [ℓ']
    ring
  rw [hg v (by linarith), h0, h0'] at hT
  calc _ = |exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) - √2 * exp (-t ^ 2 / 2) / π / 2 -
        √2 * exp (-t ^ 2 / 2) / π / 2 * ((1 - t ^ 2) / 4) * v| := rfl
    _ ≤ 2 * ((2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π)) * v ^ 2 / 2 := hT
    _ = _ := by ring

theorem rayUnionInterval_second_term_bounds {t v : ℝ} (ht : 0 < t) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)) ∧
      (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)) ≤
        32 / (π * t ^ 4) * v ^ 2 := by
  have hpi := pi_pos
  have hs1 : 1 ≤ √(2 - v) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hαβ : -t ^ 2 / v ≤ -t ^ 2 / (2 * v * (2 - v)) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)
  have he1 : exp (-t ^ 2 / v) ≤ exp (-t ^ 2 / (2 * v * (2 - v))) := exp_le_exp.2 hαβ
  have he0 := exp_pos (-t ^ 2 / v)
  have hα : -t ^ 2 / (2 * v * (2 - v)) ≤ -(t ^ 2 / (4 * v)) := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by nlinarith) (by nlinarith)
  have he2 : exp (-t ^ 2 / (2 * v * (2 - v))) ≤ 16 * v ^ 2 / t ^ 4 := by
    refine (exp_le_exp.2 hα).trans ((exp_neg_le_inv_sq (by positivity)).trans (le_of_eq ?_))
    field_simp
    ring
  constructor
  · refine div_nonneg (by linarith) (by positivity)
  · calc (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)) ≤
        (2 * exp (-t ^ 2 / (2 * v * (2 - v)))) / (π * 1) := by
          apply div_le_div₀ (by positivity) (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_left hs1 hpi.le
      _ ≤ 2 * (16 * v ^ 2 / t ^ 4) / (π * 1) := by gcongr
      _ = 32 / (π * t ^ 4) * v ^ 2 := by field_simp; ring

theorem hasDerivAt_two_mul_sqrt {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v ↦ 2 * √v) (1 / √v * 1) v := by
  refine ((Real.hasDerivAt_sqrt hv.ne').const_mul 2).congr_deriv ?_
  have := Real.sqrt_pos.2 hv
  field_simp

theorem integrableOn_inv_sqrt (w : ℝ) :
    IntegrableOn (fun v : ℝ ↦ 1 / √v) (Ioc 0 w) := by
  have := intervalIntegral.integrableOn_deriv_of_nonneg (g := fun v ↦ 2 * √v)
    (g' := fun v ↦ 1 / √v * 1) (a := 0) (b := w) (by fun_prop)
    (fun v hv ↦ hasDerivAt_two_mul_sqrt hv.1) (fun v _ ↦ by positivity)
  simpa using this

theorem intervalIntegrable_inv_sqrt_mul {φ : ℝ → ℝ} {w M : ℝ} (hw : 0 ≤ w)
    (hm : Measurable φ) (hb : ∀ v ∈ Ioc 0 w, |φ v| ≤ M) :
    IntervalIntegrable (fun v ↦ 1 / √v * φ v) volume 0 w := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hw]
  refine ((integrableOn_inv_sqrt w).mul_const M).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb v hv) (by positivity)

theorem integral_inv_sqrt_mul_pow_zero {w : ℝ} (hw : 0 ≤ w) :
    ∫ v in (0 : ℝ)..w, 1 / √v * 1 = 2 * √w := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw (by fun_prop)
    (fun v hv ↦ hasDerivAt_two_mul_sqrt hv.1)
    (intervalIntegrable_inv_sqrt_mul hw measurable_const (M := 1) fun _ _ ↦ by norm_num)]
  simp

theorem integral_inv_sqrt_mul_pow_one {w : ℝ} (hw : 0 ≤ w) :
    ∫ v in (0 : ℝ)..w, 1 / √v * v = 2 / 3 * (w * √w) := by
  have hd : ∀ v ∈ Ioo 0 w, HasDerivAt (fun v ↦ 2 / 3 * (v * √v)) (1 / √v * v) v := by
    intro v hv
    refine (((hasDerivAt_id' v).mul (Real.hasDerivAt_sqrt hv.1.ne')).const_mul
      (2 / 3)).congr_deriv ?_
    have h1 := Real.sqrt_pos.2 hv.1
    have h2 := Real.sq_sqrt hv.1.le
    field_simp
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw (by fun_prop) hd
    (intervalIntegrable_inv_sqrt_mul hw measurable_id (M := w) fun v hv ↦ by
      rw [abs_of_pos hv.1]; exact hv.2)]
  simp

theorem integral_inv_sqrt_mul_pow_two {w : ℝ} (hw : 0 ≤ w) :
    ∫ v in (0 : ℝ)..w, 1 / √v * v ^ 2 = 2 / 5 * (w ^ 2 * √w) := by
  have hd : ∀ v ∈ Ioo 0 w, HasDerivAt (fun v ↦ 2 / 5 * (v ^ 2 * √v)) (1 / √v * v ^ 2) v := by
    intro v hv
    refine (((hasDerivAt_pow 2 v).mul (Real.hasDerivAt_sqrt hv.1.ne')).const_mul
      (2 / 5)).congr_deriv ?_
    have h1 := Real.sqrt_pos.2 hv.1
    have h2 := Real.sq_sqrt hv.1.le
    norm_num
    field_simp
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw (by fun_prop) hd
    (intervalIntegrable_inv_sqrt_mul hw (measurable_id.pow_const 2) (M := w ^ 2) fun v hv ↦ by
      rw [abs_of_pos (pow_pos hv.1 2)]
      exact pow_le_pow_left₀ hv.1.le hv.2 2)]
  simp

theorem rayUnionInterval_density_one_sub (t : ℝ) {v : ℝ} (hv0 : 0 < v) (hv2 : v < 2) :
    2 * bivariateNormalPDF (1 - v) t t - 4 * bivariateNormalPDF (1 - v) t 0 +
        2 * bivariateNormalPDF (1 - v) t (-t) =
      1 / √v * (exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) -
        (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v))) := by
  have hu : 0 < 2 - v := by linarith
  have hsv := Real.sqrt_pos.2 hv0
  have hsu := Real.sqrt_pos.2 hu
  unfold bivariateNormalPDF
  rw [show 1 - (1 - v) ^ 2 = v * (2 - v) by ring, Real.sqrt_mul hv0.le]
  have e1 : -(t ^ 2 - 2 * (1 - v) * t * t + t ^ 2) / (2 * (v * (2 - v))) = -t ^ 2 / (2 - v) := by
    field_simp
    ring
  have e2 : -(t ^ 2 - 2 * (1 - v) * t * 0 + 0 ^ 2) / (2 * (v * (2 - v))) =
      -t ^ 2 / (2 * v * (2 - v)) := by
    ring
  have e3 : -(t ^ 2 - 2 * (1 - v) * t * -t + (-t) ^ 2) / (2 * (v * (2 - v))) = -t ^ 2 / v := by
    field_simp
    ring
  rw [e1, e2, e3]
  field_simp
  ring

theorem rayUnionInterval_deficit_eq_integral_inv_sqrt {t w : ℝ} (ht : 0 < t) (hw0 : 0 < w)
    (hw1 : w ≤ 1) :
    noiseStability (1 - w) (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability (1 - w) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)} =
      ∫ v in (0 : ℝ)..w, 1 / √v * (exp (-t ^ 2 / (2 - v)) / (π * √(2 - v)) -
        (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v))) := by
  rw [rayUnionInterval_deficit_eq_integral ht (ρ := 1 - w) (by linarith) (by linarith),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hsub := intervalIntegral.integral_comp_sub_left (fun σ ↦ 2 * bivariateNormalPDF σ t t -
    4 * bivariateNormalPDF σ t 0 + 2 * bivariateNormalPDF σ t (-t)) (a := 0) (b := w) 1
  simp only [sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv ↦ ?_)
  rw [uIoc_of_le hw0.le] at hv
  exact rayUnionInterval_density_one_sub t hv.1 (by linarith [hv.2])

theorem rayUnionInterval_expansion {t w : ℝ} (ht : 0 < t) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    |(noiseStability (1 - w) (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability (1 - w) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √w - √2 * exp (-t ^ 2 / 2) / π - √2 * exp (-t ^ 2 / 2) / π * (1 - t ^ 2) * w / 12| ≤
      2 / 5 * ((2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π) + 32 / (π * t ^ 4)) *
        w ^ 2 := by
  rw [rayUnionInterval_deficit_eq_integral_inv_sqrt ht hw0 hw1]
  have hw := hw0.le
  have hpi := pi_pos
  obtain ⟨a, ha⟩ : ∃ a, a = √2 * exp (-t ^ 2 / 2) / π / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a * ((1 - t ^ 2) / 4) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 32 / (π * t ^ 4) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set G₁ : ℝ → ℝ := fun v ↦ exp (-t ^ 2 / (2 - v)) / (π * √(2 - v))
  set G₂ : ℝ → ℝ := fun v ↦
    (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v))
  have hR : ∀ v ∈ Ioc 0 w, |G₁ v - a - b * v| ≤ C * v ^ 2 := by
    intro v hv
    have := rayUnionInterval_first_term_taylor t hv.1.le (hv.2.trans hw1)
    rw [hb, ha, hC]
    convert this using 2
  have hG : ∀ v ∈ Ioc 0 w, 0 ≤ G₂ v ∧ G₂ v ≤ K * v ^ 2 := fun v hv ↦ by
    rw [hK]
    exact rayUnionInterval_second_term_bounds ht hv.1 (hv.2.trans hw1)
  have hmR : Measurable fun v ↦ G₁ v - a - b * v := by fun_prop
  have hmG : Measurable G₂ := by fun_prop
  have hv2 : ∀ v ∈ Ioc 0 w, v ^ 2 ≤ 1 := fun v hv ↦ by
    nlinarith [hv.1, hv.2.trans hw1]
  have i1 := intervalIntegrable_inv_sqrt_mul hw measurable_const (M := 1)
    (φ := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by norm_num
  have i2 := intervalIntegrable_inv_sqrt_mul hw measurable_id (M := w) (φ := fun v ↦ v)
    fun v hv ↦ by rw [abs_of_pos hv.1]; exact hv.2
  have i3 := intervalIntegrable_inv_sqrt_mul hw hmR (M := C) fun v hv ↦
    (hR v hv).trans (by nlinarith [hv2 v hv])
  have i4 := intervalIntegrable_inv_sqrt_mul hw hmG (M := K) fun v hv ↦ by
    rw [abs_of_nonneg (hG v hv).1]
    nlinarith [(hG v hv).2, hv2 v hv]
  have i5 := intervalIntegrable_inv_sqrt_mul hw (measurable_id.pow_const 2) (M := w ^ 2)
    (φ := fun v ↦ v ^ 2) fun v hv ↦ by
      rw [abs_of_pos (pow_pos hv.1 2)]
      exact pow_le_pow_left₀ hv.1.le hv.2 2
  have hsplit : ∫ v in (0 : ℝ)..w, 1 / √v * (G₁ v - G₂ v) =
      a * (∫ v in (0 : ℝ)..w, 1 / √v * 1) + b * (∫ v in (0 : ℝ)..w, 1 / √v * v) +
        (∫ v in (0 : ℝ)..w, 1 / √v * (G₁ v - a - b * v)) -
          ∫ v in (0 : ℝ)..w, 1 / √v * G₂ v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul a) (i2.const_mul b),
      ← intervalIntegral.integral_add ((i1.const_mul a).add (i2.const_mul b)) i3,
      ← intervalIntegral.integral_sub (((i1.const_mul a).add (i2.const_mul b)).add i3) i4]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    ring
  have hX : |∫ v in (0 : ℝ)..w, 1 / √v * (G₁ v - a - b * v)| ≤ C * (2 / 5 * (w ^ 2 * √w)) := by
    rw [← Real.norm_eq_abs, ← integral_inv_sqrt_mul_pow_two hw,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hw (ae_of_all _ fun v hv ↦ ?_)
      (i5.const_mul C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc 1 / √v * |G₁ v - a - b * v| ≤ 1 / √v * (C * v ^ 2) :=
          mul_le_mul_of_nonneg_left (hR v hv) (by positivity)
      _ = C * (1 / √v * v ^ 2) := by ring
  have hY0 : 0 ≤ ∫ v in (0 : ℝ)..w, 1 / √v * G₂ v := by
    refine intervalIntegral.integral_nonneg hw fun v hv ↦ ?_
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h]
      simp
    · exact mul_nonneg (by positivity) (hG v ⟨h, hv.2⟩).1
  have hY1 : ∫ v in (0 : ℝ)..w, 1 / √v * G₂ v ≤ K * (2 / 5 * (w ^ 2 * √w)) := by
    rw [← integral_inv_sqrt_mul_pow_two hw, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hw i4 (i5.const_mul K) fun v hv ↦ ?_
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h]
      simp
    · calc 1 / √v * G₂ v ≤ 1 / √v * (K * v ^ 2) :=
          mul_le_mul_of_nonneg_left (hG v ⟨h, hv.2⟩).2 (by positivity)
        _ = K * (1 / √v * v ^ 2) := by ring
  rw [hsplit, integral_inv_sqrt_mul_pow_zero hw, integral_inv_sqrt_mul_pow_one hw, ← hC, ← hK]
  set X := ∫ v in (0 : ℝ)..w, 1 / √v * (G₁ v - a - b * v)
  set Y := ∫ v in (0 : ℝ)..w, 1 / √v * G₂ v
  have hs := Real.sqrt_pos.2 hw0
  have hss : √w * √w = w := Real.mul_self_sqrt hw
  have e : (a * (2 * √w) + b * (2 / 3 * (w * √w)) + X - Y) / √w - √2 * exp (-t ^ 2 / 2) / π -
      √2 * exp (-t ^ 2 / 2) / π * (1 - t ^ 2) * w / 12 = (X - Y) / √w := by
    rw [hb, ha]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have h1 : |X - Y| ≤ |X| + Y := by
    have := abs_sub X Y
    rwa [abs_of_nonneg hY0] at this
  calc |X - Y| ≤ |X| + Y := h1
    _ ≤ C * (2 / 5 * (w ^ 2 * √w)) + K * (2 / 5 * (w ^ 2 * √w)) := add_le_add hX hY1
    _ = 2 / 5 * (C + K) * w ^ 2 * √w := by ring

theorem rayUnionInterval_second_term_le_exp {t v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)) ≤
      2 / π * exp (-(t ^ 2 / (4 * v))) := by
  have hpi := pi_pos
  have hs1 : 1 ≤ √(2 - v) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have he0 := exp_pos (-t ^ 2 / v)
  have hα : -t ^ 2 / (2 * v * (2 - v)) ≤ -(t ^ 2 / (4 * v)) := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by nlinarith) (by nlinarith)
  calc (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v)) ≤
      (2 * exp (-t ^ 2 / (2 * v * (2 - v)))) / (π * 1) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left hs1 hpi.le
    _ ≤ 2 * exp (-(t ^ 2 / (4 * v))) / (π * 1) := by gcongr
    _ = 2 / π * exp (-(t ^ 2 / (4 * v))) := by ring

theorem rayUnionInterval_lower_bound {t w : ℝ} (ht : 0 < t) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    √2 * exp (-t ^ 2 / 2) / π + √2 * exp (-t ^ 2 / 2) / π * (1 - t ^ 2) * w / 12 -
        2 / 5 * ((2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π)) * w ^ 2 -
          4 / π * exp (-(t ^ 2 / (4 * w))) ≤
      (noiseStability (1 - w) (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability (1 - w) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √w := by
  rw [rayUnionInterval_deficit_eq_integral_inv_sqrt ht hw0 hw1]
  have hw := hw0.le
  have hpi := pi_pos
  obtain ⟨a, ha⟩ : ∃ a, a = √2 * exp (-t ^ 2 / 2) / π / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a * ((1 - t ^ 2) / 4) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 32 / (π * t ^ 4) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set G₁ : ℝ → ℝ := fun v ↦ exp (-t ^ 2 / (2 - v)) / (π * √(2 - v))
  set G₂ : ℝ → ℝ := fun v ↦
    (2 * exp (-t ^ 2 / (2 * v * (2 - v))) - exp (-t ^ 2 / v)) / (π * √(2 - v))
  have hR : ∀ v ∈ Ioc 0 w, |G₁ v - a - b * v| ≤ C * v ^ 2 := by
    intro v hv
    have := rayUnionInterval_first_term_taylor t hv.1.le (hv.2.trans hw1)
    rw [hb, ha, hC]
    convert this using 2
  have hG : ∀ v ∈ Ioc 0 w, 0 ≤ G₂ v ∧ G₂ v ≤ K * v ^ 2 := fun v hv ↦ by
    rw [hK]
    exact rayUnionInterval_second_term_bounds ht hv.1 (hv.2.trans hw1)
  have hmR : Measurable fun v ↦ G₁ v - a - b * v := by fun_prop
  have hmG : Measurable G₂ := by fun_prop
  have hv2 : ∀ v ∈ Ioc 0 w, v ^ 2 ≤ 1 := fun v hv ↦ by
    nlinarith [hv.1, hv.2.trans hw1]
  have i1 := intervalIntegrable_inv_sqrt_mul hw measurable_const (M := 1)
    (φ := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by norm_num
  have i2 := intervalIntegrable_inv_sqrt_mul hw measurable_id (M := w) (φ := fun v ↦ v)
    fun v hv ↦ by rw [abs_of_pos hv.1]; exact hv.2
  have i3 := intervalIntegrable_inv_sqrt_mul hw hmR (M := C) fun v hv ↦
    (hR v hv).trans (by nlinarith [hv2 v hv])
  have i4 := intervalIntegrable_inv_sqrt_mul hw hmG (M := K) fun v hv ↦ by
    rw [abs_of_nonneg (hG v hv).1]
    nlinarith [(hG v hv).2, hv2 v hv]
  have i5 := intervalIntegrable_inv_sqrt_mul hw (measurable_id.pow_const 2) (M := w ^ 2)
    (φ := fun v ↦ v ^ 2) fun v hv ↦ by
      rw [abs_of_pos (pow_pos hv.1 2)]
      exact pow_le_pow_left₀ hv.1.le hv.2 2
  have hsplit : ∫ v in (0 : ℝ)..w, 1 / √v * (G₁ v - G₂ v) =
      a * (∫ v in (0 : ℝ)..w, 1 / √v * 1) + b * (∫ v in (0 : ℝ)..w, 1 / √v * v) +
        (∫ v in (0 : ℝ)..w, 1 / √v * (G₁ v - a - b * v)) -
          ∫ v in (0 : ℝ)..w, 1 / √v * G₂ v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul a) (i2.const_mul b),
      ← intervalIntegral.integral_add ((i1.const_mul a).add (i2.const_mul b)) i3,
      ← intervalIntegral.integral_sub (((i1.const_mul a).add (i2.const_mul b)).add i3) i4]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    ring
  have hX : |∫ v in (0 : ℝ)..w, 1 / √v * (G₁ v - a - b * v)| ≤ C * (2 / 5 * (w ^ 2 * √w)) := by
    rw [← Real.norm_eq_abs, ← integral_inv_sqrt_mul_pow_two hw,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hw (ae_of_all _ fun v hv ↦ ?_)
      (i5.const_mul C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc 1 / √v * |G₁ v - a - b * v| ≤ 1 / √v * (C * v ^ 2) :=
          mul_le_mul_of_nonneg_left (hR v hv) (by positivity)
      _ = C * (1 / √v * v ^ 2) := by ring
  have hY0 : 0 ≤ ∫ v in (0 : ℝ)..w, 1 / √v * G₂ v := by
    refine intervalIntegral.integral_nonneg hw fun v hv ↦ ?_
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h]
      simp
    · exact mul_nonneg (by positivity) (hG v ⟨h, hv.2⟩).1
  have hE : ∀ v ∈ Ioc 0 w, G₂ v ≤ 2 / π * exp (-(t ^ 2 / (4 * w))) := by
    intro v hv
    refine (rayUnionInterval_second_term_le_exp hv.1 (hv.2.trans hw1)).trans ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by linarith [hv.1]) (by linarith [hv.2])
  have hY2 : ∫ v in (0 : ℝ)..w, 1 / √v * G₂ v ≤
      2 / π * exp (-(t ^ 2 / (4 * w))) * (2 * √w) := by
    rw [← integral_inv_sqrt_mul_pow_zero hw, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hw i4 (i1.const_mul _) fun v hv ↦ ?_
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h]
      simp
    · calc 1 / √v * G₂ v ≤ 1 / √v * (2 / π * exp (-(t ^ 2 / (4 * w)))) :=
          mul_le_mul_of_nonneg_left (hE v ⟨h, hv.2⟩) (by positivity)
        _ = 2 / π * exp (-(t ^ 2 / (4 * w))) * (1 / √v * 1) := by ring
  rw [hsplit, integral_inv_sqrt_mul_pow_zero hw, integral_inv_sqrt_mul_pow_one hw, ← hC]
  set X := ∫ v in (0 : ℝ)..w, 1 / √v * (G₁ v - a - b * v)
  set Y := ∫ v in (0 : ℝ)..w, 1 / √v * G₂ v
  have hs := Real.sqrt_pos.2 hw0
  have hss : √w * √w = w := Real.mul_self_sqrt hw
  have e : (a * (2 * √w) + b * (2 / 3 * (w * √w)) + X - Y) / √w =
      √2 * exp (-t ^ 2 / 2) / π + √2 * exp (-t ^ 2 / 2) / π * (1 - t ^ 2) * w / 12 +
        (X - Y) / √w := by
    rw [hb, ha]
    field_simp
    ring
  rw [e]
  have h1 : -(2 / 5 * C * w ^ 2) - 4 / π * exp (-(t ^ 2 / (4 * w))) ≤ (X - Y) / √w := by
    rw [le_div_iff₀ hs]
    have := (abs_le.1 hX).1
    have k : (-(2 / 5 * C * w ^ 2) - 4 / π * exp (-(t ^ 2 / (4 * w)))) * √w =
        -(C * (2 / 5 * (w ^ 2 * √w))) - 2 / π * exp (-(t ^ 2 / (4 * w))) * (2 * √w) := by ring
    rw [k]
    linarith
  linarith

end B0129
