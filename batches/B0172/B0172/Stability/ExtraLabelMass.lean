module

public import B0172.Stability.MarginConsequence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem exp_le_two_of_le {c : ℝ} (hc : c ≤ 1 / 8) : exp c ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc exp c ≤ exp (log 2) := exp_le_exp.2 (by linarith)
    _ = 2 := exp_log (by norm_num)

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

omit hu hv huv in
theorem measurable_planeNormSq :
    Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ planeNormSq u v x := by
  unfold planeNormSq; fun_prop

theorem measureReal_planeNormSq_le (t : ℝ) (ht : 0 ≤ t) :
    (γ).real {x | planeNormSq u v x ≤ 4 * t ^ 2} ≤ 3 * t ^ 2 := by
  have hD : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by rw [hu, hv, huv]; norm_num
  have h := measureReal_inner_sq_add_inner_sq_le hD (v := 2 * t) (by positivity)
  have hset : {x : EuclideanSpace ℝ (Fin n) | planeNormSq u v x ≤ 4 * t ^ 2} =
      {x | ⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2 ≤ (2 * t) ^ 2} := by
    ext x
    simp only [planeNormSq, mem_ofPred_eq]
    ring_nf
  rw [hset]
  refine h.trans ?_
  rw [hu, hv, huv]
  have hπ := pi_gt_three
  rw [show (1 : ℝ) ^ 2 * 1 ^ 2 - 0 ^ 2 = 1 by norm_num, Real.sqrt_one, mul_one,
    div_le_iff₀ pi_pos]
  nlinarith [sq_nonneg t]

theorem measureReal_cube_le {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ γ) (hℓ0 : ∀ᵐ x ∂γ, 0 ≤ ℓ x)
    {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 8)
    (hlow : ∀ᵐ x ∂γ, x ∈ S → κ * √(planeNormSq u v x) * exp (-c * planeNormSq u v x) ≤ ℓ x) :
    (γ).real S ^ 3 ≤ 40 * ((∫ x, ℓ x ∂γ) / κ) ^ 2 := by
  set α := (γ).real S with hα
  have hα0 : 0 ≤ α := measureReal_nonneg
  rcases eq_or_lt_of_le hα0 with h0 | hpos
  · rw [← h0]
    nlinarith [sq_nonneg ((∫ x, ℓ x ∂γ) / κ)]
  have hm := measurable_planeNormSq (u := u) (v := v)
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ √(planeNormSq u v x) * exp (-c * planeNormSq u v x) with hg
  have hgm : Measurable g := (Real.continuous_sqrt.measurable.comp hm).mul
    (Continuous.measurable continuous_exp |>.comp (hm.const_mul (-c)))
  set t := √(α / 10) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = α / 10 := Real.sq_sqrt (by positivity)
  have hc2 : 2 * c < 1 / 2 := by linarith
  have hY0 : ∀ x, 0 ≤ planeNormSq u v x := planeNormSq_nonneg u v
  have hsmall : ∀ x, {x | g x ≤ t}.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤
      {x | planeNormSq u v x ≤ 4 * t ^ 2}.indicator 1 x +
        t ^ 2 * exp (2 * c * planeNormSq u v x) := by
    intro x
    have hb0 : 0 ≤ {x | planeNormSq u v x ≤ 4 * t ^ 2}.indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      by_cases h : x ∈ {x | planeNormSq u v x ≤ 4 * t ^ 2} <;> simp [h]
    have he0 := exp_pos (2 * c * planeNormSq u v x)
    by_cases hx : g x ≤ t
    · rw [indicator_of_mem (show x ∈ {x | g x ≤ t} from hx), Pi.one_apply]
      rcases le_or_gt (planeNormSq u v x) 1 with h1 | h1
      · have he : 1 / 2 ≤ exp (-c * planeNormSq u v x) := by
          have h2 := exp_le_two_of_le hc
          have h3 : exp (-c) ≤ exp (-c * planeNormSq u v x) :=
            exp_le_exp.2 (by nlinarith [hY0 x])
          have h4 : exp (-c) * exp c = 1 := by rw [← exp_add]; simp
          nlinarith [exp_pos (-c), exp_pos c]
        have hsq : √(planeNormSq u v x) ≤ 2 * t := by
          have : √(planeNormSq u v x) * (1 / 2) ≤ t :=
            le_trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)) hx
          linarith
        have hY : planeNormSq u v x ≤ 4 * t ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
          rw [Real.sq_sqrt (hY0 x)] at this
          linarith
        rw [indicator_of_mem (show x ∈ {x | planeNormSq u v x ≤ 4 * t ^ 2} from hY),
          Pi.one_apply]
        nlinarith
      · have hs1 : 1 ≤ √(planeNormSq u v x) := by
          rw [show (1 : ℝ) = √1 by simp]
          exact Real.sqrt_le_sqrt h1.le
        have hle : exp (-c * planeNormSq u v x) ≤ t := by
          have := mul_le_mul_of_nonneg_right hs1 (exp_pos (-c * planeNormSq u v x)).le
          simp only [hg] at hx
          linarith
        have h1' : 1 ≤ t * exp (c * planeNormSq u v x) := by
          have h4 : exp (-c * planeNormSq u v x) * exp (c * planeNormSq u v x) = 1 := by
            rw [← exp_add]; simp
          nlinarith [exp_pos (c * planeNormSq u v x)]
        have h2 : 1 ≤ t ^ 2 * exp (2 * c * planeNormSq u v x) := by
          have he2 : exp (2 * c * planeNormSq u v x) = exp (c * planeNormSq u v x) ^ 2 := by
            rw [← exp_nat_mul]; ring_nf
          rw [he2]
          nlinarith
        linarith
    · rw [indicator_of_notMem (show x ∉ {x | g x ≤ t} from hx)]
      positivity
  have hset_m : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | g x ≤ t} :=
    measurableSet_le hgm measurable_const
  have hsetY : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | planeNormSq u v x ≤ 4 * t ^ 2} :=
    measurableSet_le hm measurable_const
  have hexpi := integrable_exp_planeNormSq hu hv huv hc2
  have iY : Integrable ({x | planeNormSq u v x ≤ 4 * t ^ 2}.indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ)) γ := (integrable_const 1).indicator hsetY
  have iG : Integrable ({x | g x ≤ t}.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) γ :=
    (integrable_const 1).indicator hset_m
  have iS : Integrable (S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) γ :=
    (integrable_const 1).indicator hS
  have hsmall_int : (γ).real {x | g x ≤ t} ≤ 5 * t ^ 2 := by
    rw [← integral_indicator_one hset_m]
    have h1 := measureReal_planeNormSq_le hu hv huv t ht0.le
    have h2 : ∫ x, t ^ 2 * exp (2 * c * planeNormSq u v x) ∂γ ≤ 2 * t ^ 2 := by
      have hs : √(1 - 2 * (2 * c)) ^ 2 = 1 - 2 * (2 * c) := Real.sq_sqrt (by linarith)
      rw [integral_const_mul, integral_exp_planeNormSq hu hv huv hc2, hs]
      have : (1 - 2 * (2 * c))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc t ^ 2 * (1 - 2 * (2 * c))⁻¹ ≤ t ^ 2 * 2 := mul_le_mul_of_nonneg_left this (sq_nonneg t)
        _ = 2 * t ^ 2 := by ring
    calc ∫ x, {x | g x ≤ t}.indicator 1 x ∂γ ≤
        ∫ x, ({x | planeNormSq u v x ≤ 4 * t ^ 2}.indicator 1 x +
          t ^ 2 * exp (2 * c * planeNormSq u v x)) ∂γ :=
          integral_mono iG (iY.add (hexpi.const_mul _)) hsmall
      _ = (γ).real {x | planeNormSq u v x ≤ 4 * t ^ 2} +
          ∫ x, t ^ 2 * exp (2 * c * planeNormSq u v x) ∂γ := by
          rw [integral_add iY (hexpi.const_mul _),
            integral_indicator_one hsetY]
      _ ≤ 5 * t ^ 2 := by linarith
  have hgS : ∀ x, t * S.indicator 1 x - t * {x | g x ≤ t}.indicator 1 x ≤
      S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * g x := by
    intro x
    have hg0 : 0 ≤ g x := mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, Pi.one_apply, one_mul, mul_one]
      by_cases hx : g x ≤ t
      · rw [indicator_of_mem (show x ∈ {x | g x ≤ t} from hx), Pi.one_apply]
        linarith
      · rw [indicator_of_notMem (show x ∉ {x | g x ≤ t} from hx)]
        linarith [not_le.1 hx]
    · rw [indicator_of_notMem hxS, zero_mul, mul_zero, zero_sub]
      have : 0 ≤ {x | g x ≤ t}.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x := by
        by_cases hx : x ∈ {x | g x ≤ t} <;> simp [hx]
      nlinarith
  have hℓS : ∀ᵐ x ∂γ, S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * g x ≤ ℓ x / κ := by
    filter_upwards [hℓ0, hlow] with x hx0 hxl
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, Pi.one_apply, one_mul, le_div_iff₀ hκ]
      have := hxl hxS
      simp only [hg]
      linarith
    · rw [indicator_of_notMem hxS, zero_mul]
      exact div_nonneg hx0 hκ.le
  have hgint : Integrable (fun x ↦ S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * g x) γ := by
    refine ((integrable_exp_planeNormSq hu hv huv (β := 1 / 4) (by norm_num)).const_mul 2).mono'
      ((measurable_one.indicator hS).mul hgm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hg0 : 0 ≤ g x := mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le
    have hgle : g x ≤ 2 * exp (1 / 4 * planeNormSq u v x) := by
      simp only [hg]
      have h1 : √(planeNormSq u v x) ≤ 1 / 4 * planeNormSq u v x + 1 := by
        nlinarith [Real.sq_sqrt (hY0 x), Real.sqrt_nonneg (planeNormSq u v x),
          sq_nonneg (√(planeNormSq u v x) - 2)]
      have h2 : 1 / 4 * planeNormSq u v x + 1 ≤ 2 * exp (1 / 4 * planeNormSq u v x) := by
        have := add_one_le_exp (1 / 4 * planeNormSq u v x)
        linarith [exp_pos (1 / 4 * planeNormSq u v x)]
      have h3 : exp (-c * planeNormSq u v x) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hY0 x])
      calc √(planeNormSq u v x) * exp (-c * planeNormSq u v x) ≤ √(planeNormSq u v x) * 1 :=
            mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ ≤ _ := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, Pi.one_apply, abs_one, one_mul]
      exact hgle
    · rw [indicator_of_notMem hxS, abs_zero, zero_mul]
      positivity
  have hmain : t * α - t * (5 * t ^ 2) ≤ (∫ x, ℓ x ∂γ) / κ := by
    have hi1 : Integrable (fun x ↦ t * S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        t * {x | g x ≤ t}.indicator 1 x) γ :=
      (iS.const_mul t).sub (iG.const_mul t)
    have e1 : ∫ x, (t * S.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        t * {x | g x ≤ t}.indicator 1 x) ∂γ = t * α - t * (γ).real {x | g x ≤ t} := by
      rw [integral_sub (iS.const_mul t) (iG.const_mul t), integral_const_mul,
        integral_const_mul, integral_indicator_one hS, integral_indicator_one hset_m]
    have e2 : ∫ x, ℓ x / κ ∂γ = (∫ x, ℓ x ∂γ) / κ := integral_div _ _
    have h1 := integral_mono hi1 hgint hgS
    have h2 := integral_mono_ae hgint (hℓ.div_const κ) hℓS
    rw [e1] at h1
    rw [e2] at h2
    have h3 := mul_le_mul_of_nonneg_left hsmall_int ht0.le
    linarith
  have hfin : t * (α / 2) ≤ (∫ x, ℓ x ∂γ) / κ := by
    rw [ht2] at hmain
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hfin 2
  rw [mul_pow, ht2] at hsq
  nlinarith

end Orthonormal

end B0172
