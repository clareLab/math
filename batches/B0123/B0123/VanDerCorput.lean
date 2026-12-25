module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace B0123

open Complex Set MeasureTheory intervalIntegral

theorem norm_integral_exp_le_of_deriv_ge {f f' f'' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hm : 0 < m) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') (h0 : ∀ x ∈ Icc a b, 0 ≤ f'' x) (hm' : ∀ x ∈ Icc a b, m ≤ f' x) :
    ‖∫ x in a..b, cexp (f x * I)‖ ≤ 2 / m := by
  have hpos : ∀ x ∈ Icc a b, 0 < f' x := fun x hx => hm.trans_le (hm' x hx)
  have hcf' : Continuous f' := continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hne : ∀ x ∈ Icc a b, ((f' x : ℂ) * I) ≠ 0 := fun x hx =>
    mul_ne_zero (ofReal_ne_zero.mpr (hpos x hx).ne') I_ne_zero
  have hI : ∀ x ∈ uIcc a b, x ∈ Icc a b := fun x hx => by rwa [uIcc_of_le hab] at hx
  set u : ℝ → ℂ := fun x => ((f' x : ℂ) * I)⁻¹ with hu_def
  set u' : ℝ → ℂ := fun x => -((f'' x : ℂ) * I) / ((f' x : ℂ) * I) ^ 2 with hu'_def
  set v : ℝ → ℂ := fun x => cexp (f x * I) with hv_def
  set v' : ℝ → ℂ := fun x => cexp (f x * I) * ((f' x : ℂ) * I) with hv'_def
  have hu : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x := fun x hx =>
    HasDerivAt.inv (((hf' x).ofReal_comp).mul_const I) (hne x (hI x hx))
  have hv : ∀ x ∈ uIcc a b, HasDerivAt v (v' x) x := fun x _ =>
    (((hf x).ofReal_comp).mul_const I).cexp
  have hu'c : ContinuousOn u' (uIcc a b) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact pow_ne_zero 2 (hne x (hI x hx))
  have hv'c : Continuous v' := by fun_prop
  have hparts := integral_mul_deriv_eq_deriv_mul hu hv hu'c.intervalIntegrable
    (hv'c.intervalIntegrable a b)
  have heq : ∫ x in a..b, u x * v' x = ∫ x in a..b, cexp (f x * I) := by
    apply integral_congr
    intro x hx
    change ((f' x : ℂ) * I)⁻¹ * (cexp (f x * I) * ((f' x : ℂ) * I)) = cexp (f x * I)
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ (hne x (hI x hx)), mul_one]
  have hnu : ∀ x ∈ Icc a b, ‖u x‖ = 1 / f' x := fun x hx => by
    simp only [u, norm_inv, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (hpos x hx), one_div]
  have hnv : ∀ x, ‖v x‖ = 1 := fun x => norm_exp_ofReal_mul_I (f x)
  have hnuv : ∀ x ∈ Icc a b, ‖u' x * v x‖ = f'' x / f' x ^ 2 := fun x hx => by
    rw [norm_mul, hnv, mul_one]
    simp only [u', norm_div, norm_neg, norm_mul, norm_pow, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_nonneg (h0 x hx), abs_of_pos (hpos x hx)]
  have hint : ∫ x in a..b, f'' x / f' x ^ 2 = 1 / f' a - 1 / f' b := by
    have := integral_eq_sub_of_hasDerivAt (f := fun x => -(f' x)⁻¹)
      (f' := fun x => f'' x / f' x ^ 2) (a := a) (b := b) (fun x hx => by
        have h := (HasDerivAt.inv (hf' x) (hpos x (hI x hx)).ne').neg
        convert h using 1
        ring) (by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.div hc.continuousOn (by fun_prop)
        intro x hx
        exact pow_ne_zero 2 (hpos x (hI x hx)).ne')
    rw [this]
    ring
  have hbound : ‖∫ x in a..b, u' x * v x‖ ≤ 1 / f' a - 1 / f' b := by
    rw [← hint]
    apply norm_integral_le_of_norm_le hab
    · exact Filter.Eventually.of_forall fun x hx => (hnuv x (Ioc_subset_Icc_self hx)).le
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div hc.continuousOn (by fun_prop)
      intro x hx
      exact pow_ne_zero 2 (hpos x (hI x hx)).ne'
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  rw [← heq, hparts]
  calc ‖u b * v b - u a * v a - ∫ x in a..b, u' x * v x‖
      ≤ ‖u b * v b‖ + ‖u a * v a‖ + ‖∫ x in a..b, u' x * v x‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ 1 / f' b + 1 / f' a + (1 / f' a - 1 / f' b) := by
        rw [norm_mul, norm_mul, hnv, hnv, mul_one, mul_one, hnu b hb, hnu a ha]
        gcongr
    _ = 2 / f' a := by ring
    _ ≤ 2 / m := by
        gcongr
        exact hm' a ha

theorem sub_le_deriv_sub_of_deriv2_ge {f' f'' : ℝ → ℝ} {c b r : ℝ}
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hr : ∀ x ∈ Icc c b, r ≤ f'' x) {x : ℝ}
    (hx : x ∈ Icc c b) : r * (x - c) ≤ f' x - f' c := by
  have hmono : MonotoneOn (fun y => f' y - r * y) (Icc c b) := by
    have hd : ∀ y, HasDerivAt (fun y => f' y - r * y) (f'' y - r) y := fun y => by
      have h := (hf' y).sub ((hasDerivAt_id y).const_mul r)
      rw [mul_one] at h
      exact h
    apply monotoneOn_of_deriv_nonneg (convex_Icc c b)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      exact sub_nonneg.mpr (hr y (interior_subset hy))
  have := hmono (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  simp only at this
  linarith

theorem norm_integral_exp_le_of_deriv2_ge_of_deriv_nonneg {f f' f'' : ℝ → ℝ} {c b r : ℝ}
    (hcb : c ≤ b) (hr : 0 < r) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'') (hr' : ∀ x ∈ Icc c b, r ≤ f'' x)
    (h0 : 0 ≤ f' c) : ‖∫ x in c..b, cexp (f x * I)‖ ≤ 3 / √r := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hs : 0 < √r := Real.sqrt_pos.mpr hr
  have hsr : √r / r = 1 / √r := by
    rw [div_eq_div_iff hr.ne' hs.ne', one_mul, Real.mul_self_sqrt hr.le]
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun x => cexp (f x * I)) volume p q :=
    fun p q => (by fun_prop : Continuous fun x => cexp (f x * I)).intervalIntegrable p q
  have hconst : ∀ p q : ℝ, ‖∫ x in p..q, cexp (f x * I)‖ ≤ |q - p| := fun p q => by
    have := norm_integral_le_of_norm_le_const (a := p) (b := q) (C := 1)
      (f := fun x => cexp (f x * I)) (fun x _ => (norm_exp_ofReal_mul_I (f x)).le)
    simpa using this
  by_cases hd : c + √r / r ≤ b
  · rw [← integral_add_adjacent_intervals (hint c (c + √r / r)) (hint (c + √r / r) b)]
    have h1 : ‖∫ x in c..c + √r / r, cexp (f x * I)‖ ≤ 1 / √r := by
      refine (hconst _ _).trans_eq ?_
      rw [add_sub_cancel_left, abs_of_pos (div_pos hs hr), hsr]
    have h2 : ‖∫ x in c + √r / r..b, cexp (f x * I)‖ ≤ 2 / √r := by
      apply norm_integral_exp_le_of_deriv_ge hd hs hf hf' hc
      · intro x hx
        exact hr.le.trans (hr' x ⟨le_trans (by linarith [div_pos hs hr]) hx.1, hx.2⟩)
      · intro x hx
        have hx' : x ∈ Icc c b := ⟨le_trans (by linarith [div_pos hs hr]) hx.1, hx.2⟩
        have := sub_le_deriv_sub_of_deriv2_ge hf' hr' hx'
        have h3 : r * (√r / r) ≤ r * (x - c) := by
          apply mul_le_mul_of_nonneg_left _ hr.le
          linarith [hx.1]
        rw [mul_div_cancel₀ _ hr.ne'] at h3
        linarith
    calc _ ≤ ‖∫ x in c..c + √r / r, cexp (f x * I)‖ + ‖∫ x in c + √r / r..b, cexp (f x * I)‖ :=
          norm_add_le _ _
      _ ≤ 1 / √r + 2 / √r := add_le_add h1 h2
      _ = 3 / √r := by ring
  · rw [not_le] at hd
    refine (hconst c b).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hcb)]
    calc b - c ≤ √r / r := by linarith
      _ = 1 / √r := hsr
      _ ≤ 3 / √r := by gcongr; norm_num

theorem norm_integral_exp_le_of_deriv2_ge {f f' f'' : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hr : 0 < r) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') (hr' : ∀ x ∈ Icc a b, r ≤ f'' x) :
    ‖∫ x in a..b, cexp (f x * I)‖ ≤ 6 / √r := by
  have hcf' : Continuous f' := continuous_iff_continuousAt.mpr fun x => (hf' x).continuousAt
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hs : 0 < √r := Real.sqrt_pos.mpr hr
  have hleft : ∀ c ∈ Icc a b, f' c ≤ 0 → ‖∫ x in a..c, cexp (f x * I)‖ ≤ 3 / √r := by
    intro c hc' hc0
    have hg : ∀ x, HasDerivAt (fun y => f (-y)) (-f' (-x)) x := fun x => by
      have h := (hf (-x)).comp x (hasDerivAt_neg x)
      rw [mul_neg_one] at h
      exact h
    have hg' : ∀ x, HasDerivAt (fun y => -f' (-y)) (f'' (-x)) x := fun x => by
      have h := ((hf' (-x)).comp x (hasDerivAt_neg x)).neg
      rw [mul_neg_one, neg_neg] at h
      exact h
    have h := norm_integral_exp_le_of_deriv2_ge_of_deriv_nonneg (f := fun y => f (-y))
      (f' := fun y => -f' (-y)) (f'' := fun y => f'' (-y)) (c := -c) (b := -a) (r := r)
      (neg_le_neg hc'.1) hr hg hg' (hc.comp continuous_neg)
      (fun x hx => hr' (-x) ⟨by linarith [hx.2], by linarith [hx.1, hc'.2]⟩)
      (by simpa using hc0)
    have he : ∫ x in -c..-a, cexp (f (-x) * I) = ∫ x in a..c, cexp (f x * I) := by
      simpa using integral_comp_neg (a := -c) (b := -a) (fun x => cexp (f x * I))
    rwa [he] at h
  have hright : ∀ c ∈ Icc a b, 0 ≤ f' c → ‖∫ x in c..b, cexp (f x * I)‖ ≤ 3 / √r :=
    fun c hc' hc0 => norm_integral_exp_le_of_deriv2_ge_of_deriv_nonneg hc'.2 hr hf hf' hc
      (fun x hx => hr' x ⟨hc'.1.trans hx.1, hx.2⟩) hc0
  have h36 : 3 / √r ≤ 6 / √r := by gcongr; norm_num
  by_cases ha : 0 ≤ f' a
  · exact (hright a (left_mem_Icc.mpr hab) ha).trans h36
  by_cases hb : f' b ≤ 0
  · exact (hleft b (right_mem_Icc.mpr hab) hb).trans h36
  rw [not_le] at ha hb
  obtain ⟨c, hc', hc0⟩ := intermediate_value_Icc hab hcf'.continuousOn ⟨ha.le, hb.le⟩
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun x => cexp (f x * I)) volume p q :=
    fun p q => (by fun_prop : Continuous fun x => cexp (f x * I)).intervalIntegrable p q
  rw [← integral_add_adjacent_intervals (hint a c) (hint c b)]
  calc _ ≤ ‖∫ x in a..c, cexp (f x * I)‖ + ‖∫ x in c..b, cexp (f x * I)‖ := norm_add_le _ _
    _ ≤ 3 / √r + 3 / √r := add_le_add (hleft c hc' hc0.le) (hright c hc' hc0.ge)
    _ = 6 / √r := by ring

end B0123
