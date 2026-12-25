module

public import B0124.Gaussian.Projection
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Set Function
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_add_sub_inner_smul {u : E} (hu : ‖u‖ = 1) (x : E) (t : ℝ) :
    ⟪u, x + (t - ⟪u, x⟫) • u⟫ = t := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smul_add_sub_inner_smul_add (u x y : E) (t t' a c : ℝ) :
    a • (x + (t - ⟪u, x⟫) • u) + c • (y + (t' - ⟪u, y⟫) • u) =
      (a • x + c • y) + (a * t + c * t' - ⟪u, a • x + c • y⟫) • u := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_sub_inner_smul_sq {u : E} (hu : ‖u‖ = 1) (ξ : E) :
    ‖ξ - ⟪u, ξ⟫ • u‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪u, ξ⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, real_inner_comm u ξ, Real.norm_eq_abs,
    mul_one, sq_abs]
  ring

theorem map_add_sub_inner_smul_stdGaussian {u : E} (hu : ‖u‖ = 1) :
    ((stdGaussian E).prod (gaussianReal 0 1)).map
      (fun p : E × ℝ ↦ p.1 + (p.2 - ⟪u, p.1⟫) • u) = stdGaussian E := by
  have hm : Measurable (fun p : E × ℝ ↦ p.1 + (p.2 - ⟪u, p.1⟫) • u) := by fun_prop
  have : IsProbabilityMeasure (((stdGaussian E).prod (gaussianReal 0 1)).map
      (fun p : E × ℝ ↦ p.1 + (p.2 - ⟪u, p.1⟫) • u)) :=
    inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have key : ∀ p : E × ℝ, Complex.exp (⟪p.1 + (p.2 - ⟪u, p.1⟫) • u, ξ⟫ * Complex.I) =
      Complex.exp (⟪p.1, ξ - ⟪u, ξ⟫ • u⟫ * Complex.I) *
        Complex.exp (⟪u, ξ⟫ * p.2 * Complex.I) := by
    intro p
    have h : ⟪p.1 + (p.2 - ⟪u, p.1⟫) • u, ξ⟫ = ⟪p.1, ξ - ⟪u, ξ⟫ • u⟫ + ⟪u, ξ⟫ * p.2 := by
      rw [inner_add_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_comm p.1 u]
      ring
    rw [← Complex.exp_add, h]
    push_cast
    ring_nf
  simp_rw [key]
  rw [integral_prod_mul (fun x : E ↦ Complex.exp (⟪x, ξ - ⟪u, ξ⟫ • u⟫ * Complex.I))
    (fun t : ℝ ↦ Complex.exp (⟪u, ξ⟫ * t * Complex.I)), ← charFun_apply, ← charFun_apply_real,
    charFun_gaussianReal, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h1 := norm_sub_inner_smul_sq hu ξ
  have h3 : ((‖ξ - ⟪u, ξ⟫ • u‖ : ℝ) : ℂ) ^ 2 = ((‖ξ‖ : ℝ) : ℂ) ^ 2 - ((⟪u, ξ⟫ : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast h1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub]
  linear_combination (-1 / 2 : ℂ) * h3

theorem integral_eq_integral_add_sub_inner_smul {u : E} (hu : ‖u‖ = 1) {F : E → ℝ}
    (hF : Integrable F (stdGaussian E)) :
    ∫ x, F x ∂stdGaussian E =
      ∫ x, ∫ t, F (x + (t - ⟪u, x⟫) • u) ∂gaussianReal 0 1 ∂stdGaussian E := by
  have hm : Measurable (fun p : E × ℝ ↦ p.1 + (p.2 - ⟪u, p.1⟫) • u) := by fun_prop
  rw [← map_add_sub_inner_smul_stdGaussian hu] at hF
  have hF' := (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1 hF
  conv_lhs => rw [← map_add_sub_inner_smul_stdGaussian hu]
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ hF'

theorem integrable_of_abs_le_of_measurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    Integrable F μ :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

theorem abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ} {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    |∫ x, F x ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := C)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h

theorem measurable_integral_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {F : α → β → ℝ} (hF : Measurable (uncurry F)) :
    Measurable fun x ↦ ∫ y, F x y ∂ν :=
  (hF.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

theorem integral_integral_eq_integral_add_sub_inner_smul {u : E} (hu : ‖u‖ = 1)
    {F : E → E → ℝ} (hF : Measurable (uncurry F)) {C : ℝ} (hC : ∀ x y, |F x y| ≤ C) :
    ∫ x, ∫ y, F x y ∂stdGaussian E ∂stdGaussian E =
      ∫ x, ∫ y, ∫ t, ∫ t', F (x + (t - ⟪u, x⟫) • u) (y + (t' - ⟪u, y⟫) • u)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 ∂stdGaussian E ∂stdGaussian E := by
  have hD : Measurable (fun p : E × ℝ ↦ p.1 + (p.2 - ⟪u, p.1⟫) • u) := by fun_prop
  have h1 : ∀ x, ∫ y, F x y ∂stdGaussian E =
      ∫ y, ∫ t', F x (y + (t' - ⟪u, y⟫) • u) ∂gaussianReal 0 1 ∂stdGaussian E := by
    intro x
    refine integral_eq_integral_add_sub_inner_smul hu ?_
    exact integrable_of_abs_le_of_measurable (hF.comp (measurable_const.prodMk measurable_id))
      (hC x)
  simp_rw [h1]
  set K : E → E → ℝ := fun x y ↦ ∫ t', F x (y + (t' - ⟪u, y⟫) • u) ∂gaussianReal 0 1
  have hKm : Measurable (uncurry K) := by
    refine measurable_integral_of_measurable (F := fun p : E × E ↦ fun t' : ℝ ↦
      F p.1 (p.2 + (t' - ⟪u, p.2⟫) • u)) ?_
    exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
      (hD.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hKC : ∀ x y, |K x y| ≤ C := fun x y ↦ abs_integral_le_of_abs_le (fun _ ↦ hC _ _)
  have hI : Integrable (fun x ↦ ∫ y, K x y ∂stdGaussian E) (stdGaussian E) :=
    integrable_of_abs_le_of_measurable (measurable_integral_of_measurable hKm)
      (fun x ↦ abs_integral_le_of_abs_le (hKC x))
  rw [integral_eq_integral_add_sub_inner_smul hu hI]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  refine integral_integral_swap ?_
  refine integrable_of_abs_le_of_measurable ?_ (fun p ↦ hKC _ _)
  exact hKm.comp ((hD.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem apply_add_sub_inner_smul {u : E} {w : E → ℝ} (hw : ∀ x (τ : ℝ), w (x + τ • u) = w x)
    (x : E) (t : ℝ) : w (x + (t - ⟪u, x⟫) • u) = w x :=
  hw x _

theorem ornsteinUhlenbeck_add_smul {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x (τ : ℝ), f (x + τ • u) = f x) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ornsteinUhlenbeck s f (x + τ • u) = ornsteinUhlenbeck s f x := by
  unfold ornsteinUhlenbeck
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have : s • (x + τ • u) + √(1 - s ^ 2) • y = s • x + √(1 - s ^ 2) • y + (s * τ) • u := by
    module
  simp only [this, hf]

end B0124
