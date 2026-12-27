module

public import B0142.OneDim.Normal
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def heatKernel (t x y : ℝ) : ℝ := (√(2 * π * t))⁻¹ * exp (-(y - x) ^ 2 / (2 * t))

theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) : 0 < heatKernel t x y := by
  unfold heatKernel
  have : 0 < √(2 * π * t) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem heatKernel_nonneg (t x y : ℝ) : 0 ≤ heatKernel t x y := by
  unfold heatKernel
  positivity

theorem gaussianPDFReal_eq_heatKernel {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    gaussianPDFReal x t.toNNReal y = heatKernel t x y := by
  simp [gaussianPDFReal, heatKernel, Real.coe_toNNReal _ ht]

theorem hasDerivAt_heatKernel_space {t : ℝ} (x y : ℝ) :
    HasDerivAt (fun x ↦ heatKernel t x y) ((y - x) / t * heatKernel t x y) x := by
  unfold heatKernel
  have h : HasDerivAt (fun x : ℝ ↦ -(y - x) ^ 2 / (2 * t)) ((y - x) / t) x := by
    have := ((((hasDerivAt_id' x).const_sub y).pow 2).neg).div_const (2 * t)
    refine this.congr_deriv ?_
    by_cases ht : t = 0
    · simp [ht]
    · field_simp
      ring
  refine ((h.exp).const_mul (√(2 * π * t))⁻¹).congr_deriv ?_
  ring

theorem hasDerivAt_heatKernel_space_two {t : ℝ} (x y : ℝ) :
    HasDerivAt (fun x ↦ (y - x) / t * heatKernel t x y)
      (((y - x) ^ 2 / t ^ 2 - 1 / t) * heatKernel t x y) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (y - x) / t) (-1 / t) x := by
    have := ((hasDerivAt_id' x).const_sub y).div_const t
    refine this.congr_deriv ?_
    ring
  refine (h1.mul (hasDerivAt_heatKernel_space x y)).congr_deriv ?_
  by_cases ht : t = 0
  · simp [ht]
  · field_simp
    ring

theorem hasDerivAt_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ (√(2 * π * t))⁻¹) (-(√(2 * π * t))⁻¹ / (2 * t)) t := by
  have hpos : 0 < 2 * π * t := by positivity
  have hs : 0 < √(2 * π * t) := Real.sqrt_pos.2 hpos
  have hs2 : √(2 * π * t) ^ 2 = 2 * π * t := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun t ↦ √(2 * π * t)) (2 * π / (2 * √(2 * π * t))) t := by
    have := ((hasDerivAt_id' t).const_mul (2 * π)).sqrt hpos.ne'
    simpa using this
  refine (h1.inv hs.ne').congr_deriv ?_
  field_simp
  linear_combination hs2

theorem hasDerivAt_heatKernel_time {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun t ↦ heatKernel t x y)
      (((y - x) ^ 2 / t ^ 2 - 1 / t) / 2 * heatKernel t x y) t := by
  unfold heatKernel
  have h : HasDerivAt (fun t : ℝ ↦ -(y - x) ^ 2 / (2 * t)) ((y - x) ^ 2 / (2 * t ^ 2)) t := by
    have := (hasDerivAt_inv ht.ne').const_mul (-(y - x) ^ 2 / 2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    · field_simp
    · ring
  refine ((hasDerivAt_inv_sqrt ht).mul h.exp).congr_deriv ?_
  field_simp
  ring

theorem sq_sub_le (x x₀ y : ℝ) (hx : |x - x₀| ≤ 1) : (y - x₀) ^ 2 ≤ 2 * (y - x) ^ 2 + 2 := by
  have h : (x - x₀) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x - x₀)]
  nlinarith [sq_nonneg (y - x - (x - x₀))]

theorem heatKernel_le {t₀ t x x₀ : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Icc (t₀ / 2) (2 * t₀))
    (hx : |x - x₀| ≤ 1) (y : ℝ) :
    heatKernel t x y ≤ (√(π * t₀))⁻¹ * exp (1 / t₀) * exp (-(y - x₀) ^ 2 / (8 * t₀)) := by
  unfold heatKernel
  have ht0 : 0 < t := by linarith [ht.1]
  have hpre : (√(2 * π * t))⁻¹ ≤ (√(π * t₀))⁻¹ := by
    have h1 : 0 < √(π * t₀) := Real.sqrt_pos.2 (by positivity)
    rw [inv_le_inv₀ (Real.sqrt_pos.2 (by positivity)) h1]
    exact Real.sqrt_le_sqrt (by nlinarith [ht.1, Real.pi_pos])
  have hA := sq_sub_le x x₀ y hx
  have hexp : -(y - x) ^ 2 / (2 * t) ≤ 1 / t₀ + -(y - x₀) ^ 2 / (8 * t₀) := by
    have key : -(y - x) ^ 2 / (2 * t) - (1 / t₀ + -(y - x₀) ^ 2 / (8 * t₀)) =
        -(6 * t + (y - x) ^ 2 * (4 * t₀ - 2 * t) + t * (2 * (y - x) ^ 2 + 2 - (y - x₀) ^ 2))
          / (8 * t * t₀) := by
      field_simp
      ring
    have hnum : 0 ≤ 6 * t + (y - x) ^ 2 * (4 * t₀ - 2 * t) +
        t * (2 * (y - x) ^ 2 + 2 - (y - x₀) ^ 2) := by
      have h1 : 0 ≤ (y - x) ^ 2 * (4 * t₀ - 2 * t) :=
        mul_nonneg (sq_nonneg _) (by linarith [ht.2])
      have h2 : 0 ≤ t * (2 * (y - x) ^ 2 + 2 - (y - x₀) ^ 2) :=
        mul_nonneg ht0.le (by linarith)
      linarith
    have : -(y - x) ^ 2 / (2 * t) - (1 / t₀ + -(y - x₀) ^ 2 / (8 * t₀)) ≤ 0 := by
      rw [key, neg_div]
      exact neg_nonpos.2 (div_nonneg hnum (by positivity))
    linarith
  calc (√(2 * π * t))⁻¹ * exp (-(y - x) ^ 2 / (2 * t))
      ≤ (√(π * t₀))⁻¹ * exp (1 / t₀ + -(y - x₀) ^ 2 / (8 * t₀)) := by
        gcongr
    _ = (√(π * t₀))⁻¹ * exp (1 / t₀) * exp (-(y - x₀) ^ 2 / (8 * t₀)) := by
        rw [exp_add]
        ring

theorem integrable_one_add_sq_mul_exp (x₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ (1 + (y - x₀) ^ 2) * exp (-(y - x₀) ^ 2 / c)) := by
  have h0 := integrable_exp_neg_mul_sq (b := 1 / c) (by positivity)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / c) (by positivity) (s := 2)
    (by norm_num)
  have h := (h0.add h2).comp_sub_right x₀
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  have : -(1 / c) * (y - x₀) ^ 2 = -(y - x₀) ^ 2 / c := by ring
  simp only [Pi.add_apply, Real.rpow_two, this]
  ring

theorem abs_sub_le_one_add_sq {x x₀ y : ℝ} (hx : |x - x₀| ≤ 1) :
    |y - x| ≤ 2 * (1 + (y - x₀) ^ 2) := by
  have h1 : |y - x| ≤ |y - x₀| + |x - x₀| := by
    have := abs_sub_le y x₀ x
    rwa [abs_sub_comm x₀ x] at this
  have h2 : |y - x₀| ≤ 1 + (y - x₀) ^ 2 := by
    nlinarith [sq_abs (y - x₀), abs_nonneg (y - x₀), sq_nonneg (|y - x₀| - 1)]
  nlinarith [sq_nonneg (y - x₀)]

theorem sq_sub_le_one_add_sq {x x₀ y : ℝ} (hx : |x - x₀| ≤ 1) :
    (y - x) ^ 2 ≤ 4 * (1 + (y - x₀) ^ 2) := by
  have h : (x - x₀) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x - x₀)]
  nlinarith [sq_nonneg (y - x₀ + (x - x₀)), sq_nonneg (y - x₀ - (x - x₀))]

end B0142
