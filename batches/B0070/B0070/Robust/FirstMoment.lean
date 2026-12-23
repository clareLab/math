module

public import B0070.Robust.Deficit
public import B0070.OrnsteinUhlenbeck.SpectralGap

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem integral_indicator_sq_tail_le {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : 0 ≤ b) :
    ∫ x, {x | 8 * (1 + b) ≤ |⟪u, x⟫ - b|}.indicator (fun x ↦ (⟪u, x⟫ - b) ^ 2) x
        ∂γ[n] ≤ (2 ^ 19)⁻¹ * (1 + b) * phi b := by
  have hT : MeasurableSet {t : ℝ | 8 * (1 + b) ≤ |t - b|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hψ : StronglyMeasurable ({t : ℝ | 8 * (1 + b) ≤ |t - b|}.indicator
      (fun t ↦ (t - b) ^ 2)) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ (t - b) ^ 2).indicator hT).stronglyMeasurable
  have e1 : (fun x ↦ {x : EuclideanSpace ℝ (Fin n) | 8 * (1 + b) ≤ |⟪u, x⟫ - b|}.indicator
      (fun x ↦ (⟪u, x⟫ - b) ^ 2) x) =
      fun x ↦ {t : ℝ | 8 * (1 + b) ≤ |t - b|}.indicator (fun t ↦ (t - b) ^ 2) ⟪u, x⟫ := by
    funext x
    by_cases h : 8 * (1 + b) ≤ |⟪u, x⟫ - b| <;> simp [h]
  rw [e1, integral_comp_inner u hψ, hu, integral_gaussianReal_eq]
  have e2 : (fun t ↦ phi t • {t : ℝ | 8 * (1 + b) ≤ |t - b|}.indicator
      (fun t ↦ (t - b) ^ 2) (1 * t)) =
      {t : ℝ | 8 * (1 + b) ≤ |t - b|}.indicator (fun t ↦ (t - b) ^ 2 * phi t) := by
    funext t
    by_cases h : 8 * (1 + b) ≤ |t - b| <;> simp [indicator_apply, mul_comm]
  rw [e2, integral_indicator hT]
  exact integral_sq_tail_le b hb

theorem sq_integral_abs_mul_abs_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ} (hb : 0 ≤ b)
    (hM : ∫ x, |f x| * |⟪u, x⟫ - b| ∂γ[n] ≤ phi b) :
    (∫ x, |f x| * |⟪u, x⟫ - b| ∂γ[n]) ^ 2 ≤
      9 / 8 * phi b * ∫ x, |f x| * min |⟪u, x⟫ - b| (8 * (1 + b))
        ∂γ[n] := by
  generalize hTd : ({x | 8 * (1 + b) ≤ |⟪u, x⟫ - b|} : Set (EuclideanSpace ℝ (Fin n))) = T
  have hT : MeasurableSet T := by
    rw [← hTd]
    exact measurableSet_le measurable_const (by fun_prop)
  have hmem : ∀ x, x ∈ T ↔ 8 * (1 + b) ≤ |⟪u, x⟫ - b| := fun x ↦ by rw [← hTd]; rfl
  have hfm : Measurable fun x ↦ |f x| := continuous_abs.measurable.comp hf
  have hfl : LinearGrowth (fun x ↦ |f x|) :=
    linearGrowth_of_abs_le hfm (fun x ↦ by rw [abs_abs]; exact hf1 x)
  have hal := linearGrowth_abs_inner_sub u b
  have hml : LinearGrowth (fun x ↦ min |⟪u, x⟫ - b| (8 * (1 + b))) := by
    refine linearGrowth_of_abs_le (by fun_prop) (C := 8 * (1 + b)) fun x ↦ ?_
    rw [abs_of_nonneg (le_min (abs_nonneg _) (by linarith))]
    exact min_le_right _ _
  have ig := hfl.integrable_mul hal
  have iD := hfl.integrable_mul hml
  have igT := ig.indicator hT
  have hMt0 : 0 ≤ ∫ x, T.indicator (fun x ↦ |f x| * |⟪u, x⟫ - b|) x
      ∂γ[n] :=
    integral_nonneg fun x ↦ indicator_nonneg (fun x _ ↦ mul_nonneg (abs_nonneg _)
      (abs_nonneg _)) x
  have i3 : Integrable (fun x ↦ |f x| * |⟪u, x⟫ - b| -
      T.indicator (fun x ↦ |f x| * |⟪u, x⟫ - b|) x) (γ[n]) :=
    ig.sub igT
  have hsub := integral_sub ig igT
  have hpt1 : ∀ x, 0 ≤ |f x| * |⟪u, x⟫ - b| - T.indicator (fun x ↦ |f x| * |⟪u, x⟫ - b|) x := by
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, sub_self]
    · rw [indicator_of_notMem hx, sub_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hpt2 : ∀ x, |f x| * |⟪u, x⟫ - b| - T.indicator (fun x ↦ |f x| * |⟪u, x⟫ - b|) x ≤
      |f x| * min |⟪u, x⟫ - b| (8 * (1 + b)) := by
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, sub_self]
      exact mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by linarith))
    · rw [indicator_of_notMem hx, sub_zero]
      have : |⟪u, x⟫ - b| < 8 * (1 + b) := not_le.1 fun h ↦ hx ((hmem x).2 h)
      rw [min_eq_left this.le]
  have hMc0 : 0 ≤ ∫ x, (|f x| * |⟪u, x⟫ - b| - T.indicator (fun x ↦ |f x| * |⟪u, x⟫ - b|) x)
      ∂γ[n] := integral_nonneg hpt1
  have hMcD := integral_mono i3 iD hpt2
  rw [hsub] at hMc0 hMcD
  have hF2 : ∀ x, T.indicator (fun x ↦ |f x|) x ^ 2 ≤ 1 := by
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      have := hf1 x
      nlinarith [abs_nonneg (f x)]
    · rw [indicator_of_notMem hx]
      norm_num
  have iF2 : Integrable (fun x ↦ T.indicator (fun x ↦ |f x|) x ^ 2)
      (γ[n]) :=
    (linearGrowth_of_abs_le ((hfm.indicator hT).pow_const 2) (C := 1) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hF2 x).integrable
  have pG2 : ∀ x, T.indicator (fun x ↦ |⟪u, x⟫ - b|) x ^ 2 =
      T.indicator (fun x ↦ (⟪u, x⟫ - b) ^ 2) x := by
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, indicator_of_mem hx, sq_abs]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      norm_num
  have iG2 : Integrable (fun x ↦ T.indicator (fun x ↦ |⟪u, x⟫ - b|) x ^ 2)
      (γ[n]) := by
    have h0 : Integrable (fun x ↦ (⟪u, x⟫ - b) ^ 2) (γ[n]) :=
      (hal.integrable_mul hal).congr (ae_of_all _ fun x ↦ by
        beta_reduce
        rw [← sq, sq_abs])
    exact (h0.indicator hT).congr (ae_of_all _ fun x ↦ (pG2 x).symm)
  have pFG : ∀ x, T.indicator (fun x ↦ |f x|) x * T.indicator (fun x ↦ |⟪u, x⟫ - b|) x =
      T.indicator (fun x ↦ |f x| * |⟪u, x⟫ - b|) x := by
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have iFG : Integrable (fun x ↦ T.indicator (fun x ↦ |f x|) x *
      T.indicator (fun x ↦ |⟪u, x⟫ - b|) x) (γ[n]) :=
    igT.congr (ae_of_all _ fun x ↦ (pFG x).symm)
  have hCS := sq_integral_mul_le iF2 iG2 iFG
  simp_rw [pFG, pG2] at hCS
  have hI1 : 8 * (1 + b) * ∫ x, T.indicator (fun x ↦ |f x|) x ^ 2
      ∂γ[n] ≤
      ∫ x, |f x| * min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] := by
    rw [← integral_const_mul]
    refine integral_mono (iF2.const_mul _) iD fun x ↦ ?_
    by_cases hx : x ∈ T
    · beta_reduce
      rw [indicator_of_mem hx, min_eq_right ((hmem x).1 hx)]
      have := hf1 x
      have := abs_nonneg (f x)
      have h5 : |f x| ^ 2 ≤ |f x| := by nlinarith
      have := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 8 * (1 + b) by linarith)
      linarith
    · beta_reduce
      rw [indicator_of_notMem hx]
      have : 0 ≤ |f x| * min |⟪u, x⟫ - b| (8 * (1 + b)) :=
        mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by linarith))
      norm_num
      exact this
  have hI2 := integral_indicator_sq_tail_le hu hb (n := n)
  rw [hTd] at hI2
  have hI10 : 0 ≤ ∫ x, T.indicator (fun x ↦ |f x|) x ^ 2 ∂γ[n] :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hφ := phi_pos b
  generalize ∫ x, |f x| * |⟪u, x⟫ - b| ∂γ[n] = M at hM hMc0 hMcD ⊢
  generalize ∫ x, T.indicator (fun x ↦ |f x| * |⟪u, x⟫ - b|) x
    ∂γ[n] = Mt at hMc0 hMcD hMt0 hCS
  generalize ∫ x, |f x| * min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] = D at hMcD hI1 ⊢
  generalize ∫ x, T.indicator (fun x ↦ |f x|) x ^ 2 ∂γ[n] = I1 at hCS hI1 hI10
  generalize ∫ x, T.indicator (fun x ↦ (⟪u, x⟫ - b) ^ 2) x ∂γ[n] = I2 at hCS hI2
  have hD0 : 0 ≤ D := by linarith
  have hK0 : 0 ≤ (2 ^ 19)⁻¹ * (1 + b) * phi b := by
    have : 0 ≤ 1 + b := by linarith
    positivity
  have h1 : Mt ^ 2 ≤ I1 * ((2 ^ 19)⁻¹ * (1 + b) * phi b) :=
    hCS.trans (mul_le_mul_of_nonneg_left hI2 hI10)
  have h2 := mul_le_mul_of_nonneg_right hI1 hK0
  have h3 : Mt ^ 2 * (8 * (1 + b)) ≤ (2 ^ 22)⁻¹ * phi b * D * (8 * (1 + b)) := by
    have e : (2 ^ 22 : ℝ)⁻¹ * phi b * D * (8 * (1 + b)) =
        D * ((2 ^ 19)⁻¹ * (1 + b) * phi b) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 8 * (1 + b))]
  have hMt2 : Mt ^ 2 ≤ (2 ^ 22)⁻¹ * phi b * D :=
    le_of_mul_le_mul_right h3 (by linarith)
  have hMc2 : (M - Mt) ^ 2 ≤ phi b * D := by
    rw [sq]
    exact mul_le_mul (by linarith) hMcD hMc0 hφ.le
  have hsq : M ^ 2 ≤ (1 + 1 / 1024) * (M - Mt) ^ 2 + 1025 * Mt ^ 2 := by
    nlinarith [sq_nonneg ((M - Mt) / 32 - 32 * Mt)]
  have hφD : 0 ≤ phi b * D := mul_nonneg hφ.le hD0
  nlinarith

end B0070
