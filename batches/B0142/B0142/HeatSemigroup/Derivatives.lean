module

public import B0142.HeatSemigroup.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem integrable_of_abs_le_gaussian {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume)
    {c t₀ : ℝ} (x₀ : ℝ) (ht₀ : 0 < t₀)
    (h : ∀ y, |g y| ≤ c * ((1 + (y - x₀) ^ 2) * exp (-(y - x₀) ^ 2 / (8 * t₀)))) :
    Integrable g :=
  Integrable.mono'
    ((integrable_one_add_sq_mul_exp x₀ (c := 8 * t₀) (by positivity)).const_mul c) hg
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact h y)

theorem integrable_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y ↦ heatKernel t x y) :=
  (integrable_gaussianPDFReal x t.toNNReal).congr
    (ae_of_all _ fun y ↦ gaussianPDFReal_eq_heatKernel ht.le x y)

theorem integrable_heatKernel_mul {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (x : ℝ) : Integrable (fun y ↦ heatKernel t x y * f y) := by
  refine Integrable.mono' ((integrable_heatKernel ht x).mul_const M)
    ((continuous_heatKernel t x).measurable.mul hf).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (hb y) (heatKernel_nonneg _ _ _)

theorem hasDerivAt_heatSemigroup_space {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ x, |f x| ≤ M) (x₀ : ℝ) :
    HasDerivAt (heatSemigroup t f) (∫ y, (y - x₀) / t * heatKernel t x₀ y * f y) x₀ := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  have heq : heatSemigroup t f = fun x ↦ ∫ y, heatKernel t x y * f y :=
    funext (heatSemigroup_eq_integral ht hf)
  rw [heq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x₀)
    (F := fun x y ↦ heatKernel t x y * f y)
    (F' := fun x y ↦ (y - x) / t * heatKernel t x y * f y)
    (bound := fun y ↦ (2 / t * ((√(π * t))⁻¹ * exp (1 / t)) * M) *
      ((1 + (y - x₀) ^ 2) * exp (-(y - x₀) ^ 2 / (8 * t))))
    (Metric.closedBall_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x ↦
      ((continuous_heatKernel t x).measurable.mul hf).aestronglyMeasurable)
    (integrable_heatKernel_mul ht hf hb x₀)
    ((((by fun_prop : Continuous fun y : ℝ ↦ (y - x₀) / t).mul
      (continuous_heatKernel t x₀)).measurable.mul hf).aestronglyMeasurable)
    (ae_of_all _ fun y x hx ↦ ?_)
    ((integrable_one_add_sq_mul_exp x₀ (by positivity)).const_mul _)
    (ae_of_all _ fun y x _ ↦ (hasDerivAt_heatKernel_space x y).mul_const (f y))).2
  have hx' : |x - x₀| ≤ 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    exact hx
  have h1 := abs_sub_le_one_add_sq (y := y) hx'
  have h2 := heatKernel_le ht (show t ∈ Icc (t / 2) (2 * t) from ⟨by linarith, by linarith⟩) hx' y
  have h3 := hb y
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos ht,
    abs_of_nonneg (heatKernel_nonneg _ _ _)]
  calc |y - x| / t * heatKernel t x y * |f y|
      ≤ 2 * (1 + (y - x₀) ^ 2) / t * ((√(π * t))⁻¹ * exp (1 / t) *
          exp (-(y - x₀) ^ 2 / (8 * t))) * M := by
        gcongr
        exact heatKernel_nonneg _ _ _
    _ = 2 / t * ((√(π * t))⁻¹ * exp (1 / t)) * M *
          ((1 + (y - x₀) ^ 2) * exp (-(y - x₀) ^ 2 / (8 * t))) := by
        ring

theorem hasDerivAt_heatSemigroup_space_two {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ y, (y - x) / t * heatKernel t x y * f y)
      (∫ y, ((y - x₀) ^ 2 / t ^ 2 - 1 / t) * heatKernel t x₀ y * f y) x₀ := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  have hmeas : ∀ x, AEStronglyMeasurable (fun y ↦ (y - x) / t * heatKernel t x y * f y) := by
    intro x
    exact (((by fun_prop : Continuous fun y : ℝ ↦ (y - x) / t).mul
      (continuous_heatKernel t x)).measurable.mul hf).aestronglyMeasurable
  have hint : Integrable (fun y ↦ (y - x₀) / t * heatKernel t x₀ y * f y) := by
    refine integrable_of_abs_le_gaussian (hmeas x₀) x₀ ht
      (c := 2 / t * ((√(π * t))⁻¹ * exp (1 / t)) * M) fun y ↦ ?_
    have hx' : |x₀ - x₀| ≤ 1 := by simp
    have h1 := abs_sub_le_one_add_sq (y := y) hx'
    have h2 := heatKernel_le ht (show t ∈ Icc (t / 2) (2 * t) from ⟨by linarith, by linarith⟩) hx' y
    have h3 := hb y
    rw [abs_mul, abs_mul, abs_div, abs_of_pos ht, abs_of_nonneg (heatKernel_nonneg _ _ _)]
    calc |y - x₀| / t * heatKernel t x₀ y * |f y|
        ≤ 2 * (1 + (y - x₀) ^ 2) / t * ((√(π * t))⁻¹ * exp (1 / t) *
            exp (-(y - x₀) ^ 2 / (8 * t))) * M := by
          gcongr
          exact heatKernel_nonneg _ _ _
      _ = 2 / t * ((√(π * t))⁻¹ * exp (1 / t)) * M *
            ((1 + (y - x₀) ^ 2) * exp (-(y - x₀) ^ 2 / (8 * t))) := by
          ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x₀)
    (F := fun x y ↦ (y - x) / t * heatKernel t x y * f y)
    (F' := fun x y ↦ ((y - x) ^ 2 / t ^ 2 - 1 / t) * heatKernel t x y * f y)
    (bound := fun y ↦ ((4 / t ^ 2 + 1 / t) * ((√(π * t))⁻¹ * exp (1 / t)) * M) *
      ((1 + (y - x₀) ^ 2) * exp (-(y - x₀) ^ 2 / (8 * t))))
    (Metric.closedBall_mem_nhds x₀ one_pos)
    (Eventually.of_forall hmeas) hint
    ((((by fun_prop : Continuous fun y : ℝ ↦ (y - x₀) ^ 2 / t ^ 2 - 1 / t).mul
      (continuous_heatKernel t x₀)).measurable.mul hf).aestronglyMeasurable)
    (ae_of_all _ fun y x hx ↦ ?_)
    ((integrable_one_add_sq_mul_exp x₀ (by positivity)).const_mul _)
    (ae_of_all _ fun y x _ ↦ (hasDerivAt_heatKernel_space_two x y).mul_const (f y))).2
  have hx' : |x - x₀| ≤ 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    exact hx
  have h1 := sq_sub_le_one_add_sq (y := y) hx'
  have h2 := heatKernel_le ht (show t ∈ Icc (t / 2) (2 * t) from ⟨by linarith, by linarith⟩) hx' y
  have h3 := hb y
  have h4 : |(y - x) ^ 2 / t ^ 2 - 1 / t| ≤ (4 / t ^ 2 + 1 / t) * (1 + (y - x₀) ^ 2) := by
    have hq : 0 ≤ (y - x) ^ 2 / t ^ 2 := by positivity
    have hr : 0 ≤ 1 / t := by positivity
    have hs : (y - x) ^ 2 / t ^ 2 ≤ 4 * (1 + (y - x₀) ^ 2) / t ^ 2 := by gcongr
    have hu : 1 / t ≤ (1 + (y - x₀) ^ 2) / t := by
      gcongr
      nlinarith [sq_nonneg (y - x₀)]
    have hv : 0 ≤ 4 / t ^ 2 * (1 + (y - x₀) ^ 2) := by positivity
    have he : (4 / t ^ 2 + 1 / t) * (1 + (y - x₀) ^ 2) =
        4 / t ^ 2 * (1 + (y - x₀) ^ 2) + (1 + (y - x₀) ^ 2) / t := by ring
    rw [abs_le]
    constructor
    · linarith
    · calc (y - x) ^ 2 / t ^ 2 - 1 / t ≤ 4 * (1 + (y - x₀) ^ 2) / t ^ 2 + 1 / t := by linarith
        _ ≤ 4 * (1 + (y - x₀) ^ 2) / t ^ 2 + (1 + (y - x₀) ^ 2) / t := by linarith
        _ = (4 / t ^ 2 + 1 / t) * (1 + (y - x₀) ^ 2) := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
  calc |(y - x) ^ 2 / t ^ 2 - 1 / t| * heatKernel t x y * |f y|
      ≤ (4 / t ^ 2 + 1 / t) * (1 + (y - x₀) ^ 2) * ((√(π * t))⁻¹ * exp (1 / t) *
          exp (-(y - x₀) ^ 2 / (8 * t))) * M := by
        gcongr
        exact heatKernel_nonneg _ _ _
    _ = (4 / t ^ 2 + 1 / t) * ((√(π * t))⁻¹ * exp (1 / t)) * M *
          ((1 + (y - x₀) ^ 2) * exp (-(y - x₀) ^ 2 / (8 * t))) := by
        ring

theorem hasDerivAt_heatSemigroup_time {t₀ : ℝ} (ht₀ : 0 < t₀) {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ x, |f x| ≤ M) (x : ℝ) :
    HasDerivAt (fun t ↦ heatSemigroup t f x)
      ((∫ y, ((y - x) ^ 2 / t₀ ^ 2 - 1 / t₀) * heatKernel t₀ x y * f y) / 2) t₀ := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  have hev : (fun t ↦ ∫ y, heatKernel t x y * f y) =ᶠ[𝓝 t₀] (fun t ↦ heatSemigroup t f x) := by
    filter_upwards [lt_mem_nhds ht₀] with t ht
    exact (heatSemigroup_eq_integral ht hf x).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have hdiv : (∫ y, ((y - x) ^ 2 / t₀ ^ 2 - 1 / t₀) * heatKernel t₀ x y * f y) / 2 =
      ∫ y, ((y - x) ^ 2 / t₀ ^ 2 - 1 / t₀) / 2 * heatKernel t₀ x y * f y := by
    rw [← integral_div]
    congr 1
    ext y
    ring
  rw [hdiv]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t₀)
    (F := fun t y ↦ heatKernel t x y * f y)
    (F' := fun t y ↦ ((y - x) ^ 2 / t ^ 2 - 1 / t) / 2 * heatKernel t x y * f y)
    (bound := fun y ↦ ((4 / t₀ ^ 2 + 2 / t₀) * ((√(π * t₀))⁻¹ * exp (1 / t₀)) * M) *
      ((1 + (y - x) ^ 2) * exp (-(y - x) ^ 2 / (8 * t₀))))
    (Icc_mem_nhds (by linarith : t₀ / 2 < t₀) (by linarith : t₀ < 2 * t₀))
    (Eventually.of_forall fun t ↦
      ((continuous_heatKernel t x).measurable.mul hf).aestronglyMeasurable)
    (integrable_heatKernel_mul ht₀ hf hb x)
    ((((by fun_prop : Continuous fun y : ℝ ↦ ((y - x) ^ 2 / t₀ ^ 2 - 1 / t₀) / 2).mul
      (continuous_heatKernel t₀ x)).measurable.mul hf).aestronglyMeasurable)
    (ae_of_all _ fun y t ht ↦ ?_)
    ((integrable_one_add_sq_mul_exp x (by positivity)).const_mul _)
    (ae_of_all _ fun y t ht ↦
      (hasDerivAt_heatKernel_time (by linarith [ht.1]) x y).mul_const (f y))).2
  have htpos : 0 < t := by linarith [ht.1]
  have hx' : |x - x| ≤ 1 := by simp
  have h2 := heatKernel_le ht₀ ht hx' y
  have h3 := hb y
  have hinv : 1 / t ≤ 2 / t₀ := by
    rw [div_le_div_iff₀ htpos ht₀]
    linarith [ht.1]
  have hinv2 : 1 / t ^ 2 ≤ 4 / t₀ ^ 2 := by
    have : 1 / t ^ 2 = (1 / t) ^ 2 := by ring
    have h' : 4 / t₀ ^ 2 = (2 / t₀) ^ 2 := by ring
    rw [this, h']
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have h4 : |((y - x) ^ 2 / t ^ 2 - 1 / t) / 2| ≤ (4 / t₀ ^ 2 + 2 / t₀) * (1 + (y - x) ^ 2) := by
    have hq : 0 ≤ (y - x) ^ 2 / t ^ 2 := by positivity
    have hr : 0 ≤ 1 / t := by positivity
    have hs : (y - x) ^ 2 / t ^ 2 ≤ (y - x) ^ 2 * (4 / t₀ ^ 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv2 (sq_nonneg _)
    have hsq := sq_nonneg (y - x)
    have hp : 0 ≤ 4 / t₀ ^ 2 := by positivity
    have hp' : 0 ≤ 2 / t₀ := by positivity
    have f1 : 0 ≤ 4 / t₀ ^ 2 * (1 + (y - x) ^ 2) := by positivity
    have f2 : 0 ≤ 2 / t₀ * (y - x) ^ 2 := by positivity
    have f3 : 0 ≤ (y - x) ^ 2 * (4 / t₀ ^ 2) := by positivity
    have f4 : 0 ≤ 2 / t₀ * (1 + (y - x) ^ 2) := by positivity
    rw [abs_le]
    constructor
    · linarith
    · linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
  calc |((y - x) ^ 2 / t ^ 2 - 1 / t) / 2| * heatKernel t x y * |f y|
      ≤ (4 / t₀ ^ 2 + 2 / t₀) * (1 + (y - x) ^ 2) * ((√(π * t₀))⁻¹ * exp (1 / t₀) *
          exp (-(y - x) ^ 2 / (8 * t₀))) * M := by
        gcongr
        exact heatKernel_nonneg _ _ _
    _ = (4 / t₀ ^ 2 + 2 / t₀) * ((√(π * t₀))⁻¹ * exp (1 / t₀)) * M *
          ((1 + (y - x) ^ 2) * exp (-(y - x) ^ 2 / (8 * t₀))) := by
        ring

theorem deriv_heatSemigroup {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) :
    deriv (heatSemigroup t f) = fun x ↦ ∫ y, (y - x) / t * heatKernel t x y * f y :=
  funext fun x ↦ (hasDerivAt_heatSemigroup_space ht hf hb x).deriv

theorem hasDerivAt_deriv_heatSemigroup {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ x, |f x| ≤ M) (x : ℝ) :
    HasDerivAt (deriv (heatSemigroup t f)) (deriv (deriv (heatSemigroup t f)) x) x := by
  rw [deriv_heatSemigroup ht hf hb]
  exact (hasDerivAt_heatSemigroup_space_two ht hf hb x).differentiableAt.hasDerivAt

theorem heat_equation {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (x : ℝ) :
    HasDerivAt (fun s ↦ heatSemigroup s f x) (deriv (deriv (heatSemigroup t f)) x / 2) t := by
  have h := hasDerivAt_heatSemigroup_time ht hf hb x
  rw [deriv_heatSemigroup ht hf hb, (hasDerivAt_heatSemigroup_space_two ht hf hb x).deriv]
  exact h

theorem abs_deriv_heatSemigroup_le {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (t x : ℝ) : |deriv (heatSemigroup t f) x| ≤ L := by
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitz (lipschitzWith_heatSemigroup hf hb t)

end B0142
