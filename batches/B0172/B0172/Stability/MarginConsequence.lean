module

public import B0172.Stability.MarginBound

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem integrable_exp_mul_indicator {cV : ℝ} (hcV : cV < 1 / 2)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    Integrable (fun x ↦ exp (cV * planeNormSq u v x) * S.indicator 1 x) γ := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ planeNormSq u v x := by
    unfold planeNormSq; fun_prop
  refine (integrable_exp_planeNormSq hu hv huv hcV).mono'
    ((Continuous.measurable continuous_exp |>.comp (hm.const_mul cV)).mul
      (measurable_one.indicator hS)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one, abs_of_pos (exp_pos _)]
  · rw [indicator_of_notMem hx, mul_zero, abs_zero]
    exact (exp_pos _).le

theorem integral_exp_mul_indicator_margin_le {cV cH θ : ℝ} (hcV : 0 ≤ cV) (hcH : 0 ≤ cH)
    (hc : cV + cH ≤ 1 / 8) (hθ : 0 < θ) :
    ∫ x, exp (cV * planeNormSq u v x) *
      {x | propellerMargin u v x < θ * exp (cH * planeNormSq u v x)}.indicator 1 x ∂γ ≤
        15 * θ := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ planeNormSq u v x := by
    unfold planeNormSq; fun_prop
  have hmeas : ∀ i j : Fin 3, MeasurableSet
      {x : EuclideanSpace ℝ (Fin n) |
        √3 * |⟪cellNormal u v i j, x⟫| < θ * exp (cH * planeNormSq u v x)} := fun i j ↦
    measurableSet_lt (by fun_prop) ((Continuous.measurable continuous_exp |>.comp
      (hm.const_mul cH)).const_mul θ)
  have hmM : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
      propellerMargin u v x < θ * exp (cH * planeNormSq u v x)} := by
    refine measurableSet_lt ?_ ((Continuous.measurable continuous_exp |>.comp
      (hm.const_mul cH)).const_mul θ)
    unfold propellerMargin
    fun_prop
  have hcV' : cV < 1 / 2 := by linarith
  have i01 := integrable_exp_mul_indicator hu hv huv hcV' (hmeas 0 1)
  have i12 := integrable_exp_mul_indicator hu hv huv hcV' (hmeas 1 2)
  have i20 := integrable_exp_mul_indicator hu hv huv hcV' (hmeas 2 0)
  have hpt : ∀ x, exp (cV * planeNormSq u v x) *
      {x | propellerMargin u v x < θ * exp (cH * planeNormSq u v x)}.indicator 1 x ≤
      exp (cV * planeNormSq u v x) * {x | √3 * |⟪cellNormal u v 0 1, x⟫| <
        θ * exp (cH * planeNormSq u v x)}.indicator 1 x +
      exp (cV * planeNormSq u v x) * {x | √3 * |⟪cellNormal u v 1 2, x⟫| <
        θ * exp (cH * planeNormSq u v x)}.indicator 1 x +
      exp (cV * planeNormSq u v x) * {x | √3 * |⟪cellNormal u v 2 0, x⟫| <
        θ * exp (cH * planeNormSq u v x)}.indicator 1 x := by
    intro x
    have he := (exp_pos (cV * planeNormSq u v x)).le
    have hnn : ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        0 ≤ exp (cV * planeNormSq u v x) * S.indicator 1 x := fun S ↦
      mul_nonneg he (by by_cases hx : x ∈ S <;> simp [hx])
    by_cases hx : propellerMargin u v x < θ * exp (cH * planeNormSq u v x)
    · rw [indicator_of_mem (show x ∈ {x | propellerMargin u v x <
        θ * exp (cH * planeNormSq u v x)} from hx), Pi.one_apply, mul_one]
      rcases propellerMargin_lt_cases (u := u) (v := v) hx with h | h | h
      · rw [indicator_of_mem (show x ∈ {x | √3 * |⟪cellNormal u v 0 1, x⟫| <
          θ * exp (cH * planeNormSq u v x)} from h), Pi.one_apply, mul_one]
        linarith [hnn {x | √3 * |⟪cellNormal u v 1 2, x⟫| < θ * exp (cH * planeNormSq u v x)},
          hnn {x | √3 * |⟪cellNormal u v 2 0, x⟫| < θ * exp (cH * planeNormSq u v x)}]
      · rw [indicator_of_mem (show x ∈ {x | √3 * |⟪cellNormal u v 1 2, x⟫| <
          θ * exp (cH * planeNormSq u v x)} from h), Pi.one_apply, mul_one]
        linarith [hnn {x | √3 * |⟪cellNormal u v 0 1, x⟫| < θ * exp (cH * planeNormSq u v x)},
          hnn {x | √3 * |⟪cellNormal u v 2 0, x⟫| < θ * exp (cH * planeNormSq u v x)}]
      · rw [indicator_of_mem (show x ∈ {x | √3 * |⟪cellNormal u v 2 0, x⟫| <
          θ * exp (cH * planeNormSq u v x)} from h), Pi.one_apply, mul_one]
        linarith [hnn {x | √3 * |⟪cellNormal u v 0 1, x⟫| < θ * exp (cH * planeNormSq u v x)},
          hnn {x | √3 * |⟪cellNormal u v 1 2, x⟫| < θ * exp (cH * planeNormSq u v x)}]
    · rw [indicator_of_notMem (show x ∉ {x | propellerMargin u v x <
        θ * exp (cH * planeNormSq u v x)} from hx), mul_zero]
      linarith [hnn {x | √3 * |⟪cellNormal u v 0 1, x⟫| < θ * exp (cH * planeNormSq u v x)},
        hnn {x | √3 * |⟪cellNormal u v 1 2, x⟫| < θ * exp (cH * planeNormSq u v x)},
        hnn {x | √3 * |⟪cellNormal u v 2 0, x⟫| < θ * exp (cH * planeNormSq u v x)}]
  have b01 := integral_exp_mul_indicator_pair_le hu hv huv (by decide : (0 : Fin 3) ≠ 1)
    hcV hcH hc hθ
  have b12 := integral_exp_mul_indicator_pair_le hu hv huv (by decide : (1 : Fin 3) ≠ 2)
    hcV hcH hc hθ
  have b20 := integral_exp_mul_indicator_pair_le hu hv huv (by decide : (2 : Fin 3) ≠ 0)
    hcV hcH hc hθ
  set fA := fun x ↦ exp (cV * planeNormSq u v x) * {x | √3 * |⟪cellNormal u v 0 1, x⟫| <
    θ * exp (cH * planeNormSq u v x)}.indicator 1 x with hfA
  set fB := fun x ↦ exp (cV * planeNormSq u v x) * {x | √3 * |⟪cellNormal u v 1 2, x⟫| <
    θ * exp (cH * planeNormSq u v x)}.indicator 1 x with hfB
  set fC := fun x ↦ exp (cV * planeNormSq u v x) * {x | √3 * |⟪cellNormal u v 2 0, x⟫| <
    θ * exp (cH * planeNormSq u v x)}.indicator 1 x with hfC
  have j1 : Integrable (fun x ↦ fA x + fB x) γ := i01.add i12
  have j2 : Integrable (fun x ↦ fA x + fB x + fC x) γ := j1.add i20
  calc _ ≤ ∫ x, (fA x + fB x + fC x) ∂γ :=
        integral_mono (integrable_exp_mul_indicator hu hv huv hcV' hmM) j2 hpt
    _ = ∫ x, fA x ∂γ + ∫ x, fB x ∂γ + ∫ x, fC x ∂γ := by
        rw [integral_add j1 i20, integral_add i01 i12]
    _ ≤ 15 * θ := by linarith

theorem sq_setIntegral_exp_le {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ γ) (hℓ0 : ∀ᵐ x ∂γ, 0 ≤ ℓ x)
    {κ c cV : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (hcV : 0 ≤ cV) (hcc : 2 * cV + c ≤ 1 / 8)
    (hlow : ∀ᵐ x ∂γ, x ∈ S →
      κ * propellerMargin u v x * exp (-c * planeNormSq u v x) ≤ ℓ x) :
    (∫ x in S, exp (cV * planeNormSq u v x) ∂γ) ^ 2 ≤ 63 / κ * ∫ x, ℓ x ∂γ := by
  have hcV' : cV < 1 / 2 := by linarith
  have hA : ∫ x in S, exp (cV * planeNormSq u v x) ∂γ ≤ 4 / 3 := by
    have h1 : ∫ x in S, exp (cV * planeNormSq u v x) ∂γ ≤ ∫ x, exp (cV * planeNormSq u v x) ∂γ :=
      setIntegral_le_integral (integrable_exp_planeNormSq hu hv huv hcV')
        (ae_of_all _ fun x ↦ (exp_pos _).le)
    rw [integral_exp_planeNormSq hu hv huv hcV', Real.sq_sqrt (by linarith)] at h1
    have h2 : (1 - 2 * cV)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have ha0 : 0 ≤ ∫ x in S, exp (cV * planeNormSq u v x) ∂γ :=
    setIntegral_nonneg hS fun x _ ↦ (exp_pos _).le
  have hΛ : 0 ≤ (∫ x, ℓ x ∂γ) / κ := div_nonneg (integral_nonneg_of_ae hℓ0) hκ.le
  have hkey : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∫ x in S, exp (cV * planeNormSq u v x) ∂γ ≤
      (∫ x, ℓ x ∂γ) / κ / θ + 15 * θ := by
    intro θ hθ _
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ planeNormSq u v x := by
      unfold planeNormSq; fun_prop
    have hmM : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
        propellerMargin u v x < θ * exp ((cV + c) * planeNormSq u v x)} := by
      refine measurableSet_lt ?_ ((Continuous.measurable continuous_exp |>.comp
        (hm.const_mul (cV + c))).const_mul θ)
      unfold propellerMargin
      fun_prop
    have hint := integrable_exp_mul_indicator hu hv huv hcV' hmM
    have hℓθ : Integrable (fun x ↦ ℓ x / κ / θ) γ := (hℓ.div_const κ).div_const θ
    have hstrip := integral_exp_mul_indicator_margin_le hu hv huv (cH := cV + c) hcV
      (by linarith) (by linarith) hθ
    have hpt : ∀ᵐ x ∂γ, S.indicator (fun x ↦ exp (cV * planeNormSq u v x)) x ≤
        ℓ x / κ / θ + exp (cV * planeNormSq u v x) * {x | propellerMargin u v x <
          θ * exp ((cV + c) * planeNormSq u v x)}.indicator 1 x := by
      filter_upwards [hℓ0, hlow] with x hx0 hxl
      have he := exp_pos (cV * planeNormSq u v x)
      have hq : 0 ≤ ℓ x / κ / θ := div_nonneg (div_nonneg hx0 hκ.le) hθ.le
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        by_cases hm' : propellerMargin u v x < θ * exp ((cV + c) * planeNormSq u v x)
        · rw [indicator_of_mem (show x ∈ {x | propellerMargin u v x <
            θ * exp ((cV + c) * planeNormSq u v x)} from hm'), Pi.one_apply, mul_one]
          linarith
        · rw [indicator_of_notMem (show x ∉ {x | propellerMargin u v x <
            θ * exp ((cV + c) * planeNormSq u v x)} from hm'), mul_zero, add_zero]
          rw [not_lt] at hm'
          have h1 := hxl hxS
          have h2 : κ * (θ * exp ((cV + c) * planeNormSq u v x)) *
              exp (-c * planeNormSq u v x) ≤ ℓ x :=
            le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hκ.le)
              (exp_pos _).le) h1
          have h3 : exp ((cV + c) * planeNormSq u v x) * exp (-c * planeNormSq u v x) =
              exp (cV * planeNormSq u v x) := by
            rw [← exp_add]; ring_nf
          have h4 : κ * θ * exp (cV * planeNormSq u v x) ≤ ℓ x := by
            calc κ * θ * exp (cV * planeNormSq u v x) =
                κ * (θ * exp ((cV + c) * planeNormSq u v x)) *
                  exp (-c * planeNormSq u v x) := by rw [← h3]; ring
              _ ≤ ℓ x := h2
          rw [div_div, le_div_iff₀ (by positivity)]
          linarith
      · rw [indicator_of_notMem hxS]
        have : 0 ≤ exp (cV * planeNormSq u v x) * {x | propellerMargin u v x <
            θ * exp ((cV + c) * planeNormSq u v x)}.indicator 1 x :=
          mul_nonneg he.le (by
            by_cases h' : x ∈ {x | propellerMargin u v x <
              θ * exp ((cV + c) * planeNormSq u v x)} <;> simp [h'])
        linarith
    rw [← integral_indicator hS]
    calc ∫ x, S.indicator (fun x ↦ exp (cV * planeNormSq u v x)) x ∂γ ≤
        ∫ x, (ℓ x / κ / θ + exp (cV * planeNormSq u v x) * {x | propellerMargin u v x <
          θ * exp ((cV + c) * planeNormSq u v x)}.indicator 1 x) ∂γ :=
          integral_mono_ae ((integrable_exp_planeNormSq hu hv huv hcV').indicator hS)
            (hℓθ.add hint) hpt
      _ = (∫ x, ℓ x ∂γ) / κ / θ + ∫ x, exp (cV * planeNormSq u v x) *
          {x | propellerMargin u v x < θ * exp ((cV + c) * planeNormSq u v x)}.indicator 1 x
            ∂γ := by
          rw [integral_add hℓθ hint, integral_div, integral_div]
      _ ≤ _ := by linarith
  have h := sq_le_of_forall_le_div_add ha0 hΛ (by norm_num : (0 : ℝ) < 15) hA hkey
  calc _ ≤ (4 * 15 + 2 * (4 / 3)) * ((∫ x, ℓ x ∂γ) / κ) := h
    _ ≤ 63 * ((∫ x, ℓ x ∂γ) / κ) := by nlinarith
    _ = 63 / κ * ∫ x, ℓ x ∂γ := by ring

end Orthonormal

end B0172
