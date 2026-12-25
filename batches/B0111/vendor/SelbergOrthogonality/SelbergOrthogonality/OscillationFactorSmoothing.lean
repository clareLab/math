module

public import SelbergOrthogonality.OscillationGaussianSmoothing
public import SelbergOrthogonality.OscillationEstimate
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

open Finset MeasureTheory Real Set

namespace Selberg

theorem gaussianSmoothedContinuation_integrable {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g) (ha : a 1 = 1)
    {σ t u x : ℝ} (hx : x ≠ 0) (hσx : σ+x ≠ 1) :
    Integrable (fun v => (g (line σ t+line x v)/(line σ t-1)^m) *
      gaussianSmoothingKernel u (line x v) / line x v) := by
  obtain ⟨j,C,hC,hj⟩ := h.vertical_polynomial ha hσx
  let B := C * (2+|σ+x|+|t|)^m * (1+|t|)^j * ‖((line σ t-1)^m)⁻¹‖ *
    (exp (x^2+u*x)/|x|)
  refine ((integrable_polynomial_gaussian (m+j)).const_mul B).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hl : Continuous (line x) := by unfold line; fun_prop
    have hg : Continuous (fun v => g (line σ t + line x v)/(line σ t-1)^m) :=
      (h.entire.continuous.comp ((continuous_const (y := line σ t)).add hl)).div_const _
    have hG := (gaussianSmoothingKernel_differentiable u).continuous.comp hl
    exact (hg.mul hG).div hl (fun v he => hx (by simpa using congrArg Complex.re he))
  · refine ae_of_all _ fun v => ?_
    have hline : line σ t+line x v = line (σ+x) (t+v) := by
      unfold line
      push_cast
      ring
    have hne : line (σ+x) (t+v)-1 ≠ 0 :=
      sub_ne_zero.mpr fun he => hσx (by simpa using congrArg Complex.re he)
    have hquot : g (line (σ+x) (t+v)) =
        value m g (line (σ+x) (t+v))*(line (σ+x) (t+v)-1)^m := by
      unfold value
      exact (div_mul_cancel₀ _ (pow_ne_zero _ hne)).symm
    have hv : 1+|t+v| ≤ (1+|t|)*(1+|v|) := by
      linarith [abs_add_le t v, mul_nonneg (abs_nonneg t) (abs_nonneg v)]
    have hn : ‖line (σ+x) (t+v)-1‖ ≤ (2+|σ+x|+|t|)*(1+|v|) := by
      have hn₁ := norm_sub_le (line (σ+x) (t+v)) (1 : ℂ)
      rw [norm_one] at hn₁
      have hn₂ := norm_add_le ((σ+x:ℝ):ℂ) (((t+v:ℝ):ℂ)*Complex.I)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at hn₂
      change ‖line (σ+x) (t+v)‖ ≤ _ at hn₂
      have hp : 0 ≤ (1+|σ+x|+|t|)*|v| := by positivity
      nlinarith [abs_add_le t v, hn₁, hn₂]
    have hleft' : (‖line x v‖)⁻¹ ≤ |x|⁻¹ := by
      apply inv_anti₀ (abs_pos.mpr hx)
      simpa using Complex.abs_re_le_norm (line x v)
    have hg := (hj (t+v))
    rw [rpow_natCast] at hg
    have hG := hg.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hv j) hC.le)
    rw [hline,hquot,norm_div,norm_mul,norm_div,norm_mul,norm_pow, gaussianSmoothingKernel_vertical_norm]
    simp_rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hleft' (by positivity)).trans ?_
    have hV : ‖value m g (line (σ+x) (t+v))‖ * ‖line (σ+x) (t+v)-1‖ ^ m ≤
        C * ((1+|t|)*(1+|v|))^j * ((2+|σ+x|+|t|)*(1+|v|))^m :=
      mul_le_mul hG (pow_le_pow_left₀ (norm_nonneg _) hn m) (by positivity) (by positivity)
    refine ((mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hV (by positivity))) (by positivity))) (by positivity)).trans_eq ?_)
    change _ = B * ((1+|v|)^(m+j)*exp (-v^2))
    dsimp [B]
    rw [norm_inv, pow_add, mul_pow, mul_pow]
    ring

def gaussianSmoothedWeight (m : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  ∫ v : ℝ, ((s+line 1 v-1)/(s-1))^m * gaussianSmoothingKernel u (line 1 v) / line 1 v

private theorem gaussianSmoothedWeight_integrable (m : ℕ) (s : ℂ) (u : ℝ) :
    Integrable (fun v => ((s+line 1 v-1)/(s-1))^m *
      gaussianSmoothingKernel u (line 1 v) / line 1 v) := by
  let C := ((‖s‖+2)*‖(s-1)⁻¹‖)^m*exp (1+u)
  refine ((integrable_polynomial_gaussian m).const_mul C).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    exact Continuous.div (by unfold gaussianSmoothingKernel line; fun_prop) (by unfold line; fun_prop)
      (fun v hv => by have he := congrArg Complex.re hv; simp at he)
  · refine ae_of_all _ fun v => ?_
    have hn : ‖s+line 1 v-1‖ ≤ (‖s‖+2)*(1+|v|) := by
      have h₁ := norm_sub_le (s+line 1 v) (1 : ℂ)
      rw [norm_one] at h₁
      have h₂ := norm_add_le s (line 1 v)
      have h₃ := line_norm_le (by norm_num : |(1:ℝ)| ≤ 1) v
      nlinarith [mul_nonneg (show 0 ≤ ‖s‖+1 by positivity) (abs_nonneg v)]
    have hw : (1:ℝ) ≤ ‖line 1 v‖ := by simpa using Complex.re_le_norm (line 1 v)
    have hi := pow_le_pow_left₀ (mul_nonneg (norm_nonneg (s+line 1 v-1)) (norm_nonneg ((s-1)⁻¹)))
      (mul_le_mul_of_nonneg_right hn (norm_nonneg ((s-1)⁻¹))) m
    rw [norm_div, norm_mul, norm_pow, gaussianSmoothingKernel_vertical_norm, one_pow, mul_one]
    refine (div_le_self (by positivity) hw).trans ?_
    rw [norm_div, div_eq_mul_inv, ← norm_inv]
    exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by
      dsimp [C]; rw [mul_right_comm (‖s‖+2), mul_pow, mul_assoc]; ring)

theorem series_term_shift {a : Coeff} (s w : ℂ) (n : ℕ) :
    LSeries.term a (s+w) n = LSeries.term a s n *
      Complex.exp (-((log (n:ℝ)):ℂ)*w) := by
  by_cases hn : n = 0
  · simp [hn, LSeries.term_zero]
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hne : ((n:ℕ):ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_def₀ (show a 0 = 0 from ArithmeticFunction.map_zero),
    LSeries.term_def₀ (show a 0 = 0 from ArithmeticFunction.map_zero),
    neg_add, Complex.cpow_add _ _ hne, mul_assoc]
  congr 2
  rw [← Complex.ofReal_natCast n,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn'.ne'),
    ← Complex.ofReal_log hn'.le, mul_neg, neg_mul]

theorem Continuation.gaussian_smoothing_coefficients {a : Coeff} {A : Archimedean}
    {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g)
    {σ t u : ℝ} (hσ₀ : 0 < σ) (_hσ₁ : σ < 1) :
    let s := line σ t
    (∫ v : ℝ, (g (s+line 1 v)/(s-1)^m) *
      gaussianSmoothingKernel u (line 1 v) / line 1 v) =
      ∑' n : ℕ, LSeries.term a s n * gaussianSmoothedWeight m s (u-log (n:ℝ)) := by
  let s := line σ t
  let K (v : ℝ) := ((s+line 1 v-1)/(s-1))^m * gaussianSmoothingKernel u (line 1 v) / line 1 v
  let U (n : ℕ) (v : ℝ) := LSeries.term a (s+line 1 v) n * K v
  have hK := gaussianSmoothedWeight_integrable m s u
  have hs₁ (v : ℝ) : 1 < (s+line 1 v).re := by simp [s, Complex.add_re]; linarith
  have hn₀ (v : ℝ) : s+line 1 v-1 ≠ 0 := sub_ne_zero.mpr fun hh => by
    have he := hs₁ v
    simp [hh] at he
  have hnorm (n : ℕ) (v : ℝ) : ‖U n v‖ = ‖LSeries.term a (s+line 1 0) n‖ * ‖K v‖ := by
    unfold U
    rw [norm_mul, LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp [s, Complex.add_re]
  have hUi (n : ℕ) : Integrable (U n) := by
    refine (hK.norm.const_mul ‖LSeries.term a (s+line 1 0) n‖).mono' ?_
      (ae_of_all _ fun v => (hnorm n v).le)
    unfold U
    simp_rw [series_term_shift]
    exact ((by unfold line; fun_prop : Continuous (fun v : ℝ =>
      LSeries.term a s n * Complex.exp (-((log (n:ℝ)):ℂ)*line 1 v))).aestronglyMeasurable).mul
      hK.aestronglyMeasurable
  have hsum : Summable (fun n => ∫ v : ℝ, ‖U n v‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact ((h.series (s+line 1 0) (hs₁ 0)).summable.norm).mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hUi hsum
  have htsum (v : ℝ) : (∑' n : ℕ, U n v) =
      (g (s+line 1 v)/(s-1)^m)*gaussianSmoothingKernel u (line 1 v)/line 1 v := by
    calc
      _ = value m g (s+line 1 v) * K v := (HasSum.mul_right _ (h.series _ (hs₁ v))).tsum_eq
      _ = _ := by
        unfold K value
        rw [div_pow]
        field_simp [hn₀ v]
  change (∫ v : ℝ, g (s+line 1 v)/(s-1)^m * gaussianSmoothingKernel u (line 1 v)/line 1 v) = _
  simp_rw [htsum] at hswap
  rw [← hswap]
  apply tsum_congr
  intro n
  unfold gaussianSmoothedWeight
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  have hga : Complex.exp (-((log (n:ℝ)):ℂ)*line 1 v) *
      gaussianSmoothingKernel u (line 1 v) =
      gaussianSmoothingKernel (u-log (n:ℝ)) (line 1 v) := by
    unfold gaussianSmoothingKernel
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold U K
  dsimp only
  rw [series_term_shift, ← hga]
  ring

def gaussianSmoothingCoefficient (j : ℕ) (u : ℝ) : ℂ :=
  if j = 0 then gaussianSmoothingMass u 1 else gaussianSmoothingPowerMass (j-1) u 1

theorem gaussianSmoothingCoefficient_bound (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ u, ‖gaussianSmoothingCoefficient j u‖ ≤ C*min 1 (exp u) := by
  by_cases hj : j = 0
  · simpa only [gaussianSmoothingCoefficient, ite_eq_left hj] using gaussianSmoothingMass_right_bound
  · simpa only [gaussianSmoothingCoefficient, ite_eq_right hj] using
      gaussianSmoothingPowerMass_right_bound (j-1)

theorem gaussianSmoothedWeight_expansion {m : ℕ} {s : ℂ} (hs : s ≠ 1) (u : ℝ) :
    gaussianSmoothedWeight m s u =
      ∑ j ∈ range (m+1), ((m.choose j : ℕ):ℂ) * ((s-1)⁻¹)^j * gaussianSmoothingCoefficient j u := by
  let H (j : ℕ) (v : ℝ) := (line 1 v)^j * gaussianSmoothingKernel u (line 1 v) / line 1 v
  let C (j : ℕ) := ((m.choose j : ℕ):ℂ) * ((s-1)⁻¹)^j
  have hw (v : ℝ) : line 1 v ≠ 0 := fun h => by have hh := congrArg Complex.re h; simp at hh
  have hH (j : ℕ) :
      (fun v => H j v) =
        if j = 0 then (fun v => gaussianSmoothingKernel u (line 1 v) / line 1 v)
          else (fun v => (line 1 v)^(j-1) * gaussianSmoothingKernel u (line 1 v)) := by
    cases j with
    | zero => simp [H]
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      funext v
      unfold H
      rw [pow_succ]
      field_simp [hw v]
  have hi (j : ℕ) : Integrable (H j) := by
    change Integrable (fun v => H j v)
    rw [hH]
    split_ifs with hj
    · exact gaussianSmoothingKernel_div_integrable _ one_ne_zero
    · exact gaussianSmoothingPower_integrable _ _ (by norm_num)
  have he (j : ℕ) : gaussianSmoothingCoefficient j u = ∫ v : ℝ, H j v := by
    unfold gaussianSmoothingCoefficient
    rw [hH]
    split_ifs <;> rfl
  change gaussianSmoothedWeight m s u = ∑ j ∈ range (m+1), C j * gaussianSmoothingCoefficient j u
  simp_rw [he, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (hi j).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  change ((s+line 1 v-1)/(s-1))^m * gaussianSmoothingKernel u (line 1 v) / line 1 v = _
  rw [show (s+line 1 v-1)/(s-1) = line 1 v*(s-1)⁻¹+1 by field_simp [sub_ne_zero.mpr hs]; ring]
  rw [add_pow, sum_mul, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  simp only [one_pow, mul_one, mul_pow, C, H]
  ring

end Selberg
