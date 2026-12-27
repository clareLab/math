module

public import B0172.Stability.StripBound
public import B0172.Stability.CellDifference

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))
local notation "γ₂" => stdGaussian (EuclideanSpace ℝ (Fin 2))

noncomputable def propellerMargin (u v x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min |⟪propellerPoint u v ((0 : Fin 3) : ℕ), x⟫ - ⟪propellerPoint u v ((1 : Fin 3) : ℕ), x⟫|
    (min |⟪propellerPoint u v ((1 : Fin 3) : ℕ), x⟫ - ⟪propellerPoint u v ((2 : Fin 3) : ℕ), x⟫|
      |⟪propellerPoint u v ((2 : Fin 3) : ℕ), x⟫ - ⟪propellerPoint u v ((0 : Fin 3) : ℕ), x⟫|)

theorem sq_le_of_forall_le_div_add {a Λ K A₀ : ℝ} (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (hK : 0 < K)
    (hA : a ≤ A₀) (h : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → a ≤ Λ / θ + K * θ) :
    a ^ 2 ≤ (4 * K + 2 * A₀) * Λ := by
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · rw [← ha0]
    have : 0 ≤ 4 * K + 2 * A₀ := by linarith
    nlinarith
  rcases le_or_gt (a / (2 * K)) 1 with h1 | h1
  · have hθ : 0 < a / (2 * K) := by positivity
    have := h _ hθ h1
    rw [div_div_eq_mul_div] at this
    have e : K * (a / (2 * K)) = a / 2 := by field_simp
    rw [e] at this
    have h2 : a / 2 ≤ Λ * (2 * K) / a := by linarith
    rw [le_div_iff₀ ha0] at h2
    nlinarith
  · have := h 1 one_pos le_rfl
    rw [div_one, mul_one] at this
    rw [lt_div_iff₀ (by positivity)] at h1
    have hΛa : a ≤ 2 * Λ := by linarith
    nlinarith

theorem one_le_sqrt_three : (1 : ℝ) ≤ √3 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_le_sqrt (by norm_num)

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

omit hu hv huv in
theorem sqrt_three_mul_abs_inner_cellNormal {i j : Fin 3} (x : EuclideanSpace ℝ (Fin n)) :
    √3 * |⟪cellNormal u v i j, x⟫| =
      |⟪propellerPoint u v i, x⟫ - ⟪propellerPoint u v j, x⟫| := by
  rw [inner_cellNormal (u := u) (v := v), abs_mul, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < √3), ← mul_assoc, mul_inv_cancel₀ (by positivity),
    one_mul]

omit hu hv huv in
theorem exists_pair_of_propellerMargin_lt {x : EuclideanSpace ℝ (Fin n)} {h : ℝ}
    (hx : propellerMargin u v x < h) :
    ∃ i j : Fin 3, i ≠ j ∧ √3 * |⟪cellNormal u v i j, x⟫| < h := by
  unfold propellerMargin at hx
  rcases min_lt_iff.1 hx with h0 | h0
  · exact ⟨0, 1, by decide, by rw [sqrt_three_mul_abs_inner_cellNormal (u := u) (v := v)]; exact h0⟩
  rcases min_lt_iff.1 h0 with h1 | h1
  · exact ⟨1, 2, by decide, by rw [sqrt_three_mul_abs_inner_cellNormal (u := u) (v := v)]; exact h1⟩
  · exact ⟨2, 0, by decide, by rw [sqrt_three_mul_abs_inner_cellNormal (u := u) (v := v)]; exact h1⟩

omit hu hv huv in
theorem propellerMargin_le_abs {i j : Fin 3} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    propellerMargin u v x ≤ |⟪propellerPoint u v i, x⟫ - ⟪propellerPoint u v j, x⟫| := by
  rcases fin_three_cases i with rfl | rfl | rfl <;> rcases fin_three_cases j with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact min_le_left _ _
  · rw [abs_sub_comm]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [abs_sub_comm]
    exact min_le_left _ _
  · exact absurd rfl hij
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [abs_sub_comm]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · exact absurd rfl hij

omit hu hv huv in
theorem propellerMargin_le_sub {i j : Fin 3} (hij : i ≠ j) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ propellerCell u v i) :
    propellerMargin u v x ≤ ⟪propellerPoint u v i, x⟫ - ⟪propellerPoint u v j, x⟫ := by
  have hle := mem_propellerCell.1 hx j
  rw [← abs_of_nonneg (sub_nonneg.2 hle)]
  exact propellerMargin_le_abs hij x

omit hu hv huv in
theorem propellerMargin_le_sqrt (x : EuclideanSpace ℝ (Fin n)) :
    propellerMargin u v x ≤ √3 * √(planeNormSq u v x) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hY := planeNormSq_eq (u := u) (v := v) h01 x
  have h1 : propellerMargin u v x ≤ √3 * |⟪cellNormal u v 0 1, x⟫| := by
    rw [sqrt_three_mul_abs_inner_cellNormal (u := u) (v := v)]
    exact min_le_left _ _
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3))
  rw [← Real.sqrt_sq_eq_abs]
  have h2 := sq_nonneg ⟪propellerPoint u v ((0 : Fin 3) : ℕ) +
    propellerPoint u v ((1 : Fin 3) : ℕ), x⟫
  exact Real.sqrt_le_sqrt (by rw [hY]; linarith)

theorem integral_exp_planeNormSq {β : ℝ} (hβ : β < 1 / 2) :
    ∫ x, exp (β * planeNormSq u v x) ∂γ = ((√(1 - 2 * β)) ^ 2)⁻¹ := by
  set P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![u, v] i))
  have hmap := map_stdGaussian_orthonormal_two hu hv huv
  have hP : ∀ x, planeNormSq u v x = ‖P x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  simp_rw [hP]
  have hval := integral_exp_inner_add_sq (n := 2) hβ 0
  simp only [inner_zero_left, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, exp_zero, mul_one] at hval
  rw [← hval, ← hmap, integral_map P.continuous.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]

theorem integrable_exp_planeNormSq {β : ℝ} (hβ : β < 1 / 2) :
    Integrable (fun x ↦ exp (β * planeNormSq u v x)) γ := by
  set P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![u, v] i))
  have hmap := map_stdGaussian_orthonormal_two hu hv huv
  have hP : ∀ x, planeNormSq u v x = ‖P x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  simp_rw [hP]
  have hi := integrable_exp_mul_sq_norm (n := 2) hβ
  rw [← hmap] at hi
  exact (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
    P.continuous.aemeasurable).1 hi
omit hu hv huv in
theorem propellerMargin_lt_cases {x : EuclideanSpace ℝ (Fin n)} {h : ℝ}
    (hx : propellerMargin u v x < h) :
    √3 * |⟪cellNormal u v 0 1, x⟫| < h ∨ √3 * |⟪cellNormal u v 1 2, x⟫| < h ∨
      √3 * |⟪cellNormal u v 2 0, x⟫| < h := by
  simp only [sqrt_three_mul_abs_inner_cellNormal (u := u) (v := v)]
  unfold propellerMargin at hx
  rcases min_lt_iff.1 hx with h0 | h0
  · exact Or.inl h0
  rcases min_lt_iff.1 h0 with h1 | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

theorem integral_exp_mul_indicator_pair_le {i j : Fin 3} (hij : i ≠ j) {cV cH θ : ℝ}
    (hcV : 0 ≤ cV) (hcH : 0 ≤ cH) (hc : cV + cH ≤ 1 / 8) (hθ : 0 < θ) :
    ∫ x, exp (cV * planeNormSq u v x) *
      {x | √3 * |⟪cellNormal u v i j, x⟫| < θ * exp (cH * planeNormSq u v x)}.indicator 1 x
        ∂γ ≤ 5 * θ := by
  set N := cellNormal u v i j
  set e := propellerPoint u v i + propellerPoint u v j
  have hN : ‖N‖ = 1 := norm_cellNormal hu hv huv hij
  have he : ‖e‖ = 1 := norm_propellerPoint_add hu hv huv hij
  have hNe : ⟪N, e⟫ = 0 := inner_cellNormal_add hu hv huv hij
  have heN : ⟪e, N⟫ = 0 := by rw [real_inner_comm]; exact hNe
  set P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (![e, N] i))
  have hmap := map_stdGaussian_orthonormal_two he hN heN
  have hY : ∀ x, planeNormSq u v x = ‖P x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, planeNormSq_eq (u := u) (v := v) hij x]
    change ⟪N, x⟫ ^ 2 + ⟪e, x⟫ ^ 2 = ⟪e, x⟫ ^ 2 + ⟪N, x⟫ ^ 2
    ring
  have hP1 : ∀ x, P x 1 = ⟪N, x⟫ := fun x ↦ rfl
  set S := {y : EuclideanSpace ℝ (Fin 2) | √3 * |y 1| < θ * exp (cH * ‖y‖ ^ 2)}
  have hSm : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ exp (cV * ‖y‖ ^ 2) * S.indicator 1 y
  have hFm : Measurable F := (Continuous.measurable (by fun_prop)).mul
    (measurable_one.indicator hSm)
  have hcomp : ∀ x, exp (cV * planeNormSq u v x) *
      {x | √3 * |⟪N, x⟫| < θ * exp (cH * planeNormSq u v x)}.indicator 1 x = F (P x) := by
    intro x
    simp only [F, hY x]
    congr 1
    by_cases hx : √3 * |⟪N, x⟫| < θ * exp (cH * ‖P x‖ ^ 2)
    · rw [indicator_of_mem (show x ∈ {x | √3 * |⟪N, x⟫| < θ * exp (cH * planeNormSq u v x)} by
        simp only [mem_ofPred_eq, hY x]; exact hx),
        indicator_of_mem (show P x ∈ S by simp only [S, mem_ofPred_eq, hP1]; exact hx)]
      rfl
    · rw [indicator_of_notMem (show x ∉ {x | √3 * |⟪N, x⟫| < θ * exp (cH * planeNormSq u v x)} by
        simp only [mem_ofPred_eq, hY x]; exact hx),
        indicator_of_notMem (show P x ∉ S by simp only [S, mem_ofPred_eq, hP1]; exact hx)]
  simp_rw [hcomp]
  rw [← integral_map P.continuous.aemeasurable hFm.aestronglyMeasurable, hmap]
  set T := {y : EuclideanSpace ℝ (Fin 2) | |y 1| < θ * exp cH * exp (cH * y 0 ^ 2)}
  have hTm : MeasurableSet T := measurableSet_lt (by fun_prop) (by fun_prop)
  set G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ exp cV * exp (cV * y 0 ^ 2) * T.indicator 1 y
  have hy0 : ∀ y : EuclideanSpace ℝ (Fin 2), y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := fun y ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hpt : ∀ y, F y ≤ G y + θ * exp ((cV + cH) * ‖y‖ ^ 2) := by
    intro y
    have hG0 : 0 ≤ G y := by
      simp only [G]
      by_cases hy : y ∈ T <;> simp [hy, exp_pos, (exp_pos _).le]
    simp only [F]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
      have hyS : √3 * |y 1| < θ * exp (cH * ‖y‖ ^ 2) := hy
      rcases le_or_gt |y 1| 1 with h1 | h1
      · have hy1 : y 1 ^ 2 ≤ 1 := by nlinarith [abs_nonneg (y 1), sq_abs (y 1)]
        have hlow : |y 1| < θ * exp cH * exp (cH * y 0 ^ 2) := by
          have h3 := one_le_sqrt_three
          have hb : exp (cH * ‖y‖ ^ 2) ≤ exp cH * exp (cH * y 0 ^ 2) := by
            rw [← exp_add]
            exact exp_le_exp.2 (by rw [← hy0]; nlinarith)
          have := mul_le_mul_of_nonneg_left hb hθ.le
          nlinarith [abs_nonneg (y 1)]
        have hGy : G y = exp cV * exp (cV * y 0 ^ 2) := by
          simp only [G, indicator_of_mem (show y ∈ T from hlow), Pi.one_apply, mul_one]
        have hb : exp (cV * ‖y‖ ^ 2) ≤ exp cV * exp (cV * y 0 ^ 2) := by
          rw [← exp_add]
          exact exp_le_exp.2 (by rw [← hy0]; nlinarith)
        have hpos : 0 ≤ θ * exp ((cV + cH) * ‖y‖ ^ 2) := by positivity
        linarith
      · have h3 : 1 < √3 * |y 1| := by
          have := one_le_sqrt_three
          nlinarith
        have hgt : 1 < θ * exp (cH * ‖y‖ ^ 2) := h3.trans hyS
        have : exp (cV * ‖y‖ ^ 2) ≤ θ * exp ((cV + cH) * ‖y‖ ^ 2) := by
          rw [add_mul, exp_add]
          nlinarith [exp_pos (cV * ‖y‖ ^ 2)]
        linarith
    · rw [indicator_of_notMem hy, mul_zero]
      have := exp_pos ((cV + cH) * ‖y‖ ^ 2)
      positivity
  have hGint : Integrable G γ₂ := by
    refine ((integrable_exp_mul_sq_norm (n := 2) (β := cV) (by linarith)).const_mul
      (exp cV)).mono' ((Continuous.measurable (by fun_prop)).mul
        (measurable_one.indicator hTm)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [G]
    have hb : exp (cV * y 0 ^ 2) ≤ exp (cV * ‖y‖ ^ 2) :=
      exp_le_exp.2 (by rw [← hy0]; nlinarith [sq_nonneg (y 1)])
    by_cases hy : y ∈ T
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hb (exp_pos _).le
    · rw [indicator_of_notMem hy, mul_zero, abs_zero]
      positivity
  have hEint : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ θ * exp ((cV + cH) * ‖y‖ ^ 2)) γ₂ :=
    (integrable_exp_mul_sq_norm (n := 2) (by linarith)).const_mul θ
  have hF0 : 0 ≤ᵐ[γ₂] F := ae_of_all _ fun y ↦ by
    simp only [F]
    by_cases hy : y ∈ S <;> simp [hy, (exp_pos _).le]
  have hG3 : ∫ y, G y ∂γ₂ ≤ 3 * θ := by
    have hG0 : 0 ≤ᵐ[γ₂] G := ae_of_all _ fun y ↦ by
      simp only [G]
      by_cases hy : y ∈ T <;> simp [hy, (exp_pos _).le, mul_nonneg]
    rw [integral_eq_lintegral_of_nonneg_ae hG0 hGint.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((le_of_eq ?_).trans
      (lintegral_strip_le hθ hcV hcH hc))
    refine lintegral_congr fun y ↦ ?_
    simp only [G]
    by_cases hy : y ∈ T
    · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, Pi.one_apply, mul_one, mul_one]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, mul_zero, ENNReal.ofReal_zero]
  have hE : ∫ y, θ * exp ((cV + cH) * ‖y‖ ^ 2) ∂γ₂ ≤ 4 / 3 * θ := by
    rw [integral_const_mul]
    have hval := integral_exp_inner_add_sq (n := 2) (β := cV + cH) (by linarith) 0
    simp only [inner_zero_left, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, exp_zero, mul_one] at hval
    rw [hval, Real.sq_sqrt (by linarith)]
    have h1 : (1 - 2 * (cV + cH))⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  calc ∫ y, F y ∂γ₂ ≤ ∫ y, (G y + θ * exp ((cV + cH) * ‖y‖ ^ 2)) ∂γ₂ :=
        integral_mono_of_nonneg hF0 (hGint.add hEint) (ae_of_all _ hpt)
    _ = ∫ y, G y ∂γ₂ + ∫ y, θ * exp ((cV + cH) * ‖y‖ ^ 2) ∂γ₂ := integral_add hGint hEint
    _ ≤ 5 * θ := by linarith

end Orthonormal

end B0172
