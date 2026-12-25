module

public import B0124.OrnsteinUhlenbeck.Derivatives
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def reverseHypercontractiveInterpolation (α r : ℝ)
    (F G : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) : ℝ :=
  ∫ y, ornsteinUhlenbeck s F y ^ α *
    ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))

theorem linearGrowth_of_abs_le_one {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Measurable F)
    (hF1 : ∀ z, |F z| ≤ 1) : LinearGrowth F :=
  ⟨hF, 1, fun x ↦ (hF1 x).trans (by linarith [norm_nonneg x])⟩

theorem abs_le_one_of_mem_Icc {F : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hFc : ∀ z, F z ∈ Icc c 1) (z : EuclideanSpace ℝ (Fin n)) : |F z| ≤ 1 :=
  abs_le.2 ⟨by linarith [(hFc z).1], (hFc z).2⟩

theorem ornsteinUhlenbeck_mem_Icc_of_mem_Icc {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) {c : ℝ} (hc : 0 ≤ c) (hFc : ∀ z, F z ∈ Icc c 1) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ornsteinUhlenbeck s F y ∈ Icc c 1 := by
  have hlin := linearGrowth_of_abs_le_one hF (abs_le_one_of_mem_Icc hc hFc)
  refine ⟨?_, ?_⟩
  · have := ornsteinUhlenbeck_mono (linearGrowth_const c) hlin (fun z ↦ (hFc z).1) s y
    rwa [ornsteinUhlenbeck_const] at this
  · have := ornsteinUhlenbeck_mono hlin (linearGrowth_const 1) (fun z ↦ (hFc z).2) s y
    rwa [ornsteinUhlenbeck_const] at this

theorem rpow_ornsteinUhlenbeck_le {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Measurable F)
    (hF0 : ∀ z, F z ∈ Icc 0 1) {α : ℝ} (hα : 1 ≤ α) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s F y ^ α ≤ ornsteinUhlenbeck s (fun z ↦ F z ^ α) y := by
  have hm : Measurable fun w : EuclideanSpace ℝ (Fin n) ↦ F (s • y + √(1 - s ^ 2) • w) :=
    hF.comp (by fun_prop)
  have hi : Integrable (fun w ↦ F (s • y + √(1 - s ^ 2) • w))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_Icc le_rfl hF0 _)
  have hi' : Integrable ((fun x : ℝ ↦ x ^ α) ∘ fun w ↦ F (s • y + √(1 - s ^ 2) • w))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine (integrable_const (1 : ℝ)).mono' (hm.pow_const α).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    have h := hF0 (s • y + √(1 - s ^ 2) • w)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h.1 _)]
    exact Real.rpow_le_one h.1 h.2 (by linarith)
  exact (convexOn_rpow hα).map_integral_le
    (fun x _ ↦ (Real.continuousAt_rpow_const x α (Or.inr (by linarith))).continuousWithinAt)
    isClosed_Ici (ae_of_all _ fun w ↦ (hF0 _).1) hi hi'

theorem hasDerivAt_ornsteinUhlenbeck_line_at {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : Measurable G) (hG1 : ∀ z, |G z| ≤ 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x v : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ornsteinUhlenbeck s G (x + t • v))
      (ornsteinUhlenbeckGradient s G (x + θ • v) v) θ := by
  have h := hasDerivAt_ornsteinUhlenbeck_line_of_abs_le_one hG hG1 hs (x + θ • v) v
  have h' : HasDerivAt (fun t : ℝ ↦ ornsteinUhlenbeck s G (x + θ • v + t • v))
      (ornsteinUhlenbeckGradient s G (x + θ • v) v) (θ + -θ) := by
    rw [add_neg_cancel]
    exact h
  refine (h'.comp_add_const θ (-θ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  change ornsteinUhlenbeck s G (x + t • v) = ornsteinUhlenbeck s G (x + θ • v + (t + -θ) • v)
  congr 1
  module

theorem ornsteinUhlenbeckGradient_smul (s : ℝ) (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (x e : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ornsteinUhlenbeckGradient s G x (r • e) = r * ornsteinUhlenbeckGradient s G x e := by
  unfold ornsteinUhlenbeckGradient
  rw [← integral_const_mul]
  congr 1
  ext z
  rw [inner_smul_right]
  ring

theorem hasDerivAt_ornsteinUhlenbeck_rpow_line {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : Measurable G) (hG0 : ∀ z, G z ∈ Icc 0 1) {α : ℝ} (hα : 1 ≤ α) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (r : ℝ) (y : EuclideanSpace ℝ (Fin n))
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    HasDerivAt (fun θ : ℝ ↦ ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α)
        (y + θ • e))
      (r * ornsteinUhlenbeck r (fun x ↦ α * ornsteinUhlenbeck s G x ^ (α - 1) *
        ornsteinUhlenbeckGradient s G x e) y) 0 := by
  have hG1 : ∀ z, |G z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hG0
  have hV : ∀ x, ornsteinUhlenbeck s G x ∈ Icc 0 1 :=
    ornsteinUhlenbeck_mem_Icc_of_mem_Icc hG le_rfl hG0 s
  have hVm : Measurable (ornsteinUhlenbeck s G) := measurable_ornsteinUhlenbeck hG s
  set B := α * (|r| * (|s| / √(1 - s ^ 2)))
  have hpt : ∀ (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ), HasDerivAt
      (fun θ : ℝ ↦ ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ α)
      (α * ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ (α - 1) *
        (r * ornsteinUhlenbeckGradient s G (r • (y + θ • e) + √(1 - r ^ 2) • z) e)) θ := by
    intro z θ
    have hl := hasDerivAt_ornsteinUhlenbeck_line_at hG hG1 hs (r • y + √(1 - r ^ 2) • z) (r • e) θ
    have heq : ∀ t : ℝ, r • (y + t • e) + √(1 - r ^ 2) • z =
        r • y + √(1 - r ^ 2) • z + t • (r • e) := by
      intro t
      module
    have hl' : HasDerivAt (fun t : ℝ ↦ ornsteinUhlenbeck s G (r • (y + t • e) + √(1 - r ^ 2) • z))
        (ornsteinUhlenbeckGradient s G (r • (y + θ • e) + √(1 - r ^ 2) • z) (r • e)) θ := by
      simp_rw [heq]
      exact hl
    have h := (Real.hasDerivAt_rpow_const (p := α) (x := ornsteinUhlenbeck s G
      (r • (y + θ • e) + √(1 - r ^ 2) • z)) (Or.inr hα)).comp θ hl'
    rw [ornsteinUhlenbeckGradient_smul] at h
    exact h
  have hbd : ∀ (z : EuclideanSpace ℝ (Fin n)) (θ : ℝ),
      ‖α * ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ (α - 1) *
        (r * ornsteinUhlenbeckGradient s G (r • (y + θ • e) + √(1 - r ^ 2) • z) e)‖ ≤ B := by
    intro z θ
    have h1 := hV (r • (y + θ • e) + √(1 - r ^ 2) • z)
    have h2 : ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one h1.1 h1.2 (by linarith)
    have h3 : 0 ≤ ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ (α - 1) :=
      Real.rpow_nonneg h1.1 _
    have h4 := abs_ornsteinUhlenbeckGradient_le hG1 hs (r • (y + θ • e) + √(1 - r ^ 2) • z) he
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ α),
      abs_of_nonneg h3]
    have h5 : 0 ≤ |s| / √(1 - s ^ 2) := by positivity
    calc α * ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ (α - 1) *
          (|r| * |ornsteinUhlenbeckGradient s G (r • (y + θ • e) + √(1 - r ^ 2) • z) e|)
        ≤ α * 1 * (|r| * (|s| / √(1 - s ^ 2))) := by
          gcongr
      _ = B := by simp only [B]; ring
  have hmeas : ∀ θ : ℝ, Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ α :=
    fun θ ↦ (hVm.comp (by fun_prop)).pow_const α
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) (x₀ := (0 : ℝ))
    (F := fun θ z ↦ ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ α)
    (F' := fun θ z ↦ α * ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ (α - 1) *
      (r * ornsteinUhlenbeckGradient s G (r • (y + θ • e) + √(1 - r ^ 2) • z) e))
    (bound := fun _ ↦ B) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun θ ↦ (hmeas θ).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).mono' (hmeas 0).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      have h1 := hV (r • (y + (0 : ℝ) • e) + √(1 - r ^ 2) • z)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1.1 _)]
      exact Real.rpow_le_one h1.1 h1.2 (by linarith)))
    (by
      refine Measurable.aestronglyMeasurable ?_
      exact (((hVm.comp (by fun_prop)).pow_const _).const_mul _).mul
        (((measurable_ornsteinUhlenbeckGradient hG s e).comp (by fun_prop)).const_mul _))
    (ae_of_all _ fun z θ _ ↦ hbd z θ) (integrable_const B)
    (ae_of_all _ fun z θ _ ↦ hpt z θ)
  have e1 : (fun θ : ℝ ↦ ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α)
      (y + θ • e)) = fun θ ↦ ∫ z, ornsteinUhlenbeck s G (r • (y + θ • e) + √(1 - r ^ 2) • z) ^ α
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := rfl
  rw [e1]
  convert key.2 using 1
  show r * ∫ z, α * ornsteinUhlenbeck s G (r • y + √(1 - r ^ 2) • z) ^ (α - 1) *
      ornsteinUhlenbeckGradient s G (r • y + √(1 - r ^ 2) • z) e
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = _
  rw [← integral_const_mul]
  congr 1
  ext z
  simp only [zero_smul, add_zero]
  ring


theorem norm_smul_add_smul_le {r : ℝ} (hr : |r| ≤ 1) (y z : EuclideanSpace ℝ (Fin n)) :
    ‖r • y + √(1 - r ^ 2) • z‖ ≤ ‖y‖ + ‖z‖ := by
  have hc : √(1 - r ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg r]
  calc ‖r • y + √(1 - r ^ 2) • z‖ ≤ ‖r • y‖ + ‖√(1 - r ^ 2) • z‖ := norm_add_le _ _
    _ = |r| * ‖y‖ + √(1 - r ^ 2) * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ 1 * ‖y‖ + 1 * ‖z‖ := by gcongr
    _ = ‖y‖ + ‖z‖ := by ring

theorem abs_ornsteinUhlenbeck_le_of_abs_le {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x, |φ x| ≤ a + b * ‖x‖) {r : ℝ}
    (hr : |r| ≤ 1) (y : EuclideanSpace ℝ (Fin n)) :
    |ornsteinUhlenbeck r φ y| ≤
      a + b * ‖y‖ + b * ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hn : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := IsGaussian.integrable_id.norm
  have hpt : ∀ z, |φ (r • y + √(1 - r ^ 2) • z)| ≤ a + b * ‖y‖ + b * ‖z‖ := by
    intro z
    refine (h _).trans ?_
    have := norm_smul_add_smul_le hr y z
    nlinarith
  have hint : Integrable (fun z ↦ a + b * ‖y‖ + b * ‖z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_const _).add (hn.const_mul b)
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ z, |φ (r • y + √(1 - r ^ 2) • z)| ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ ∫ z, (a + b * ‖y‖ + b * ‖z‖) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        integral_mono_of_nonneg (ae_of_all _ fun z ↦ abs_nonneg _) hint (ae_of_all _ hpt)
    _ = a + b * ‖y‖ + b * ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        rw [integral_add (integrable_const _) (hn.const_mul b), integral_const,
          integral_const_mul]
        simp

theorem abs_ornsteinUhlenbeckTimeDerivative_le_of_le {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : Measurable G) (hG1 : ∀ z, |G z| ≤ 1) {s σ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hsσ : s ≤ σ) (hσ : σ < 1) (x : EuclideanSpace ℝ (Fin n)) :
    |ornsteinUhlenbeckTimeDerivative s G x| ≤
      2 * n / (1 - σ ^ 2) + n / √(1 - σ ^ 2) * ‖x‖ := by
  have h1 : 0 < 1 - σ ^ 2 := by nlinarith [hs.1]
  have h2 : 1 - σ ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs.1]
  have hc : √(1 - σ ^ 2) ≤ √(1 - s ^ 2) := Real.sqrt_le_sqrt h2
  have hcp : 0 < √(1 - σ ^ 2) := Real.sqrt_pos.2 h1
  refine (abs_ornsteinUhlenbeckTimeDerivative_le hG hG1 hs x).trans ?_
  have e1 : n * ‖x‖ / √(1 - s ^ 2) ≤ n / √(1 - σ ^ 2) * ‖x‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hcp hc
  have e2 : 2 * n * s / (1 - s ^ 2) ≤ 2 * n / (1 - σ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) h1]
    have h3 : s * (1 - σ ^ 2) ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have : (0 : ℝ) ≤ 2 * n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 this]
  linarith

theorem rpow_mem_Icc {x α : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hα : 0 ≤ α) : x ^ α ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 hα⟩

theorem hasDerivAt_ornsteinUhlenbeck_rpow_time {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : Measurable G) (hG0 : ∀ z, G z ∈ Icc 0 1) {α : ℝ} (hα : 1 ≤ α) {r : ℝ}
    (hr : |r| ≤ 1) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y)
      (ornsteinUhlenbeck r (fun x ↦ α * ornsteinUhlenbeck s₀ G x ^ (α - 1) *
        ornsteinUhlenbeckTimeDerivative s₀ G x) y) s₀ := by
  have hG1 : ∀ z, |G z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hG0
  set ε := min s₀ ((1 - s₀) / 2)
  have hε : 0 < ε := lt_min hs₀.1 (by linarith [hs₀.2])
  set σ := (1 + s₀) / 2
  have hσ : σ < 1 := by simp only [σ]; linarith [hs₀.2]
  have hσ0 : 0 ≤ σ := by simp only [σ]; linarith [hs₀.1]
  have hσ1 : 0 < 1 - σ ^ 2 := by nlinarith
  have hball : ∀ s ∈ Metric.ball s₀ ε, s ∈ Ioo (0 : ℝ) 1 ∧ s ≤ σ := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have h1 := min_le_left s₀ ((1 - s₀) / 2)
    have h2 := min_le_right s₀ ((1 - s₀) / 2)
    exact ⟨⟨by linarith, by linarith⟩, by simp only [σ]; linarith⟩
  have hV : ∀ s x, ornsteinUhlenbeck s G x ∈ Icc 0 1 :=
    fun s ↦ ornsteinUhlenbeck_mem_Icc_of_mem_Icc hG le_rfl hG0 s
  set K := α * (2 * n / (1 - σ ^ 2) + n / √(1 - σ ^ 2) * ‖y‖)
  set L := α * (n / √(1 - σ ^ 2))
  have hK : 0 ≤ L := by
    have := hσ1
    have := hs₀.1
    simp only [L]
    have : (0 : ℝ) ≤ α := by linarith
    positivity
  have hn : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := IsGaussian.integrable_id.norm
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) (x₀ := s₀)
    (F := fun s z ↦ ornsteinUhlenbeck s G (r • y + √(1 - r ^ 2) • z) ^ α)
    (F' := fun s z ↦ α * ornsteinUhlenbeck s G (r • y + √(1 - r ^ 2) • z) ^ (α - 1) *
      ornsteinUhlenbeckTimeDerivative s G (r • y + √(1 - r ^ 2) • z))
    (bound := fun z ↦ K + L * ‖z‖) (Metric.ball_mem_nhds s₀ hε)
    (Eventually.of_forall fun s ↦
      (((measurable_ornsteinUhlenbeck hG s).comp (by fun_prop)).pow_const α).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).mono'
      (((measurable_ornsteinUhlenbeck hG s₀).comp (by fun_prop)).pow_const α).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        have h := rpow_mem_Icc (hV s₀ (r • y + √(1 - r ^ 2) • z)) (by linarith : (0 : ℝ) ≤ α)
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2))
    (by
      refine Measurable.aestronglyMeasurable ?_
      exact ((((measurable_ornsteinUhlenbeck hG s₀).comp (by fun_prop)).pow_const _).const_mul
        _).mul ((measurable_ornsteinUhlenbeckTimeDerivative hG s₀).comp (by fun_prop)))
    (ae_of_all _ fun z s hs ↦ ?_) ((integrable_const K).add (hn.const_mul L))
    (ae_of_all _ fun z s hs ↦ ?_)
  · exact key.2
  · obtain ⟨hs1, hsσ⟩ := hball s hs
    have hT := abs_ornsteinUhlenbeckTimeDerivative_le_of_le hG hG1 hs1 hsσ hσ
      (r • y + √(1 - r ^ 2) • z)
    have hx := norm_smul_add_smul_le hr y z
    have h1 := rpow_mem_Icc (hV s (r • y + √(1 - r ^ 2) • z)) (by linarith : (0 : ℝ) ≤ α - 1)
    have hσ2 := hσ1
    have hc : 0 ≤ n / √(1 - σ ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ α),
      abs_of_nonneg h1.1]
    have hT' : |ornsteinUhlenbeckTimeDerivative s G (r • y + √(1 - r ^ 2) • z)| ≤
        2 * n / (1 - σ ^ 2) + n / √(1 - σ ^ 2) * ‖y‖ + n / √(1 - σ ^ 2) * ‖z‖ := by
      refine hT.trans ?_
      nlinarith
    calc α * ornsteinUhlenbeck s G (r • y + √(1 - r ^ 2) • z) ^ (α - 1) *
          |ornsteinUhlenbeckTimeDerivative s G (r • y + √(1 - r ^ 2) • z)|
        ≤ α * 1 * (2 * n / (1 - σ ^ 2) + n / √(1 - σ ^ 2) * ‖y‖ +
          n / √(1 - σ ^ 2) * ‖z‖) := by
          gcongr
          exact h1.2
      _ = K + L * ‖z‖ := by simp only [K, L]; ring
  · have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [(hball s hs).1.1], (hball s hs).1.2⟩
    exact (Real.hasDerivAt_rpow_const (Or.inr hα)).comp s
      (hasDerivAt_ornsteinUhlenbeck_time_of_abs_le_one hG hG1 hs' (r • y + √(1 - r ^ 2) • z))

theorem hasDerivAt_reverseHypercontractiveInterpolation {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hF0 : ∀ z, F z ∈ Icc 0 1) (hG : Measurable G)
    (hG0 : ∀ z, G z ∈ Icc 0 1) {α : ℝ} (hα : 1 ≤ α) {r : ℝ} (hr : |r| ≤ 1) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (reverseHypercontractiveInterpolation α r F G)
      (∫ y, (α * ornsteinUhlenbeck s₀ F y ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s₀ F y *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s₀ G x ^ α) y +
        ornsteinUhlenbeck s₀ F y ^ α * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s₀ G x ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s₀ G x) y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) s₀ := by
  have hF1 : ∀ z, |F z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hF0
  have hG1 : ∀ z, |G z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hG0
  set ε := min s₀ ((1 - s₀) / 2)
  have hε : 0 < ε := lt_min hs₀.1 (by linarith [hs₀.2])
  set σ := (1 + s₀) / 2
  have hσ : σ < 1 := by simp only [σ]; linarith [hs₀.2]
  have hσ0 : 0 ≤ σ := by simp only [σ]; linarith [hs₀.1]
  have hσ1 : 0 < 1 - σ ^ 2 := by nlinarith
  have hball : ∀ s ∈ Metric.ball s₀ ε, s ∈ Ioo (0 : ℝ) 1 ∧ s ≤ σ := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have h1 := min_le_left s₀ ((1 - s₀) / 2)
    have h2 := min_le_right s₀ ((1 - s₀) / 2)
    exact ⟨⟨by linarith, by linarith⟩, by simp only [σ]; linarith⟩
  have hU : ∀ s y, ornsteinUhlenbeck s F y ∈ Icc 0 1 :=
    fun s ↦ ornsteinUhlenbeck_mem_Icc_of_mem_Icc hF le_rfl hF0 s
  have hV : ∀ s x, ornsteinUhlenbeck s G x ∈ Icc 0 1 :=
    fun s ↦ ornsteinUhlenbeck_mem_Icc_of_mem_Icc hG le_rfl hG0 s
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hW : ∀ s y, ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y ∈ Icc 0 1 :=
    fun s ↦ ornsteinUhlenbeck_mem_Icc_of_mem_Icc
      ((measurable_ornsteinUhlenbeck hG s).pow_const α) le_rfl
      (fun x ↦ rpow_mem_Icc (hV s x) hα0) r
  set a := α * (2 * n / (1 - σ ^ 2))
  set b := α * (n / √(1 - σ ^ 2))
  have hb : 0 ≤ b := by simp only [b]; positivity
  have ha : 0 ≤ a := by simp only [a]; positivity
  set m := ∫ z, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n))
  have hm : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hφ : ∀ s ∈ Metric.ball s₀ ε, ∀ x, |α * ornsteinUhlenbeck s G x ^ (α - 1) *
      ornsteinUhlenbeckTimeDerivative s G x| ≤ a + b * ‖x‖ := by
    intro s hs x
    obtain ⟨hs1, hsσ⟩ := hball s hs
    have hT := abs_ornsteinUhlenbeckTimeDerivative_le_of_le hG hG1 hs1 hsσ hσ x
    have h1 := rpow_mem_Icc (hV s x) (by linarith : (0 : ℝ) ≤ α - 1)
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg h1.1]
    calc α * ornsteinUhlenbeck s G x ^ (α - 1) * |ornsteinUhlenbeckTimeDerivative s G x|
        ≤ α * 1 * (2 * n / (1 - σ ^ 2) + n / √(1 - σ ^ 2) * ‖x‖) := by
          gcongr
          exact h1.2
      _ = a + b * ‖x‖ := by simp only [a, b]; ring
  have hψ : ∀ s ∈ Metric.ball s₀ ε, ∀ y, |α * ornsteinUhlenbeck s F y ^ (α - 1) *
      ornsteinUhlenbeckTimeDerivative s F y| ≤ a + b * ‖y‖ := by
    intro s hs y
    obtain ⟨hs1, hsσ⟩ := hball s hs
    have hT := abs_ornsteinUhlenbeckTimeDerivative_le_of_le hF hF1 hs1 hsσ hσ y
    have h1 := rpow_mem_Icc (hU s y) (by linarith : (0 : ℝ) ≤ α - 1)
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg h1.1]
    calc α * ornsteinUhlenbeck s F y ^ (α - 1) * |ornsteinUhlenbeckTimeDerivative s F y|
        ≤ α * 1 * (2 * n / (1 - σ ^ 2) + n / √(1 - σ ^ 2) * ‖y‖) := by
          gcongr
          exact h1.2
      _ = a + b * ‖y‖ := by simp only [a, b]; ring
  have hn : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := IsGaussian.integrable_id.norm
  have hmeasΛ : ∀ s, Measurable fun y ↦ ornsteinUhlenbeck s F y ^ α *
      ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y := fun s ↦
    ((measurable_ornsteinUhlenbeck hF s).pow_const α).mul
      (measurable_ornsteinUhlenbeck ((measurable_ornsteinUhlenbeck hG s).pow_const α) r)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) (x₀ := s₀)
    (F := fun s y ↦ ornsteinUhlenbeck s F y ^ α *
      ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y)
    (F' := fun s y ↦ α * ornsteinUhlenbeck s F y ^ (α - 1) *
        ornsteinUhlenbeckTimeDerivative s F y *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        ornsteinUhlenbeck s F y ^ α * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s G x) y)
    (bound := fun y ↦ (a + b * ‖y‖) + (a + b * ‖y‖ + b * m)) (Metric.ball_mem_nhds s₀ hε)
    (Eventually.of_forall fun s ↦ (hmeasΛ s).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).mono' (hmeasΛ s₀).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        have h1 := rpow_mem_Icc (hU s₀ y) hα0
        have h2 := hW s₀ y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
        nlinarith [h1.2, h2.2, h1.1, h2.1]))
    (by
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.add (Measurable.mul (Measurable.mul (Measurable.const_mul
        ((measurable_ornsteinUhlenbeck hF s₀).pow_const _) _)
        (measurable_ornsteinUhlenbeckTimeDerivative hF s₀))
        (measurable_ornsteinUhlenbeck ((measurable_ornsteinUhlenbeck hG s₀).pow_const α) r))
        (Measurable.mul ((measurable_ornsteinUhlenbeck hF s₀).pow_const α)
          (measurable_ornsteinUhlenbeck (Measurable.mul (Measurable.const_mul
            ((measurable_ornsteinUhlenbeck hG s₀).pow_const _) _)
            (measurable_ornsteinUhlenbeckTimeDerivative hG s₀)) r)))
    (ae_of_all _ fun y s hs ↦ ?_)
    (((integrable_const a).add (hn.const_mul b)).add
      (((integrable_const a).add (hn.const_mul b)).add (integrable_const (b * m))))
    (ae_of_all _ fun y s hs ↦ ?_)
  · exact key.2
  · have h1 := rpow_mem_Icc (hU s y) hα0
    have h2 := hW s y
    have h3 := abs_ornsteinUhlenbeck_le_of_abs_le hb (hφ s hs) hr y
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg h2.1]
      calc |α * ornsteinUhlenbeck s F y ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s F y| *
            ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y
          ≤ (a + b * ‖y‖) * 1 :=
            mul_le_mul (hψ s hs y) h2.2 h2.1 (by have := norm_nonneg y; positivity)
        _ = a + b * ‖y‖ := mul_one _
    · rw [abs_mul, abs_of_nonneg h1.1]
      calc ornsteinUhlenbeck s F y ^ α * |ornsteinUhlenbeck r (fun x ↦ α *
            ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s G x) y|
          ≤ 1 * (a + b * ‖y‖ + b * m) :=
            mul_le_mul h1.2 h3 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  · obtain ⟨hs1, _⟩ := hball s hs
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs1.1], hs1.2⟩
    have hd1 := (Real.hasDerivAt_rpow_const (Or.inr hα)).comp s
      (hasDerivAt_ornsteinUhlenbeck_time_of_abs_le_one hF hF1 hs' y)
    have hd2 := hasDerivAt_ornsteinUhlenbeck_rpow_time hG hG0 hα hr hs1 y
    exact hd1.mul hd2

theorem reverseHypercontractiveInterpolation_zero (α r : ℝ) (F G : EuclideanSpace ℝ (Fin n) → ℝ) :
    reverseHypercontractiveInterpolation α r F G 0 =
      (∫ z, F z ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ α *
        (∫ z, G z ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ α := by
  unfold reverseHypercontractiveInterpolation
  simp_rw [ornsteinUhlenbeck_zero, ornsteinUhlenbeck_const]
  simp

theorem continuousOn_reverseHypercontractiveInterpolation {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hF0 : ∀ z, F z ∈ Icc 0 1) (hG : Measurable G)
    (hG0 : ∀ z, G z ∈ Icc 0 1) {α : ℝ} (hα : 1 ≤ α) (r : ℝ) {s₁ : ℝ} (hs₁ : s₁ < 1) :
    ContinuousOn (reverseHypercontractiveInterpolation α r F G) (Icc 0 s₁) := by
  have hF1 : ∀ z, |F z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hF0
  have hG1 : ∀ z, |G z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hG0
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hU : ∀ s y, ornsteinUhlenbeck s F y ∈ Icc 0 1 :=
    fun s ↦ ornsteinUhlenbeck_mem_Icc_of_mem_Icc hF le_rfl hF0 s
  have hV : ∀ s x, ornsteinUhlenbeck s G x ∈ Icc 0 1 :=
    fun s ↦ ornsteinUhlenbeck_mem_Icc_of_mem_Icc hG le_rfl hG0 s
  have hW : ∀ s y, ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y ∈ Icc 0 1 :=
    fun s ↦ ornsteinUhlenbeck_mem_Icc_of_mem_Icc
      ((measurable_ornsteinUhlenbeck hG s).pow_const α) le_rfl
      (fun x ↦ rpow_mem_Icc (hV s x) hα0) r
  have hmem : ∀ s ∈ Icc 0 s₁, s ∈ Ioo (-1 : ℝ) 1 :=
    fun s hs ↦ ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hs₁⟩
  have hcont : ∀ (H : EuclideanSpace ℝ (Fin n) → ℝ), Measurable H → (∀ z, |H z| ≤ 1) →
      ∀ s ∈ Icc 0 s₁, ∀ x, ContinuousAt (fun s : ℝ ↦ ornsteinUhlenbeck s H x ^ α) s := by
    intro H hH hH1 s hs x
    have h := (continuousAt_ornsteinUhlenbeck_of_abs_le_one hH hH1 (p := (s, x))
      (hmem s hs)).comp (f := fun s : ℝ ↦ (s, x)) (by fun_prop)
    exact (Real.continuousAt_rpow_const _ α (Or.inr hα0)).comp (f := fun s : ℝ ↦
      ornsteinUhlenbeck s H x) h
  refine continuousOn_of_dominated (bound := fun _ ↦ 1) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
    (integrable_const 1) (ae_of_all _ fun y ↦ ?_)
  · exact (((measurable_ornsteinUhlenbeck hF s).pow_const α).mul
      (measurable_ornsteinUhlenbeck ((measurable_ornsteinUhlenbeck hG s).pow_const α)
        r)).aestronglyMeasurable
  · refine ae_of_all _ fun y ↦ ?_
    have h1 := rpow_mem_Icc (hU s y) hα0
    have h2 := hW s y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
    nlinarith [h1.2, h2.2, h1.1, h2.1]
  · intro s hs
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (hcont F hF hF1 s hs y) ?_)
    refine continuousAt_of_dominated (bound := fun _ ↦ 1) (Eventually.of_forall fun s ↦
      (((measurable_ornsteinUhlenbeck hG s).comp (by fun_prop)).pow_const α).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ae_of_all _ fun z ↦ ?_) (integrable_const 1)
      (ae_of_all _ fun z ↦ hcont G hG hG1 s hs _)
    have h := rpow_mem_Icc (hV s (r • y + √(1 - r ^ 2) • z)) hα0
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2

end B0124
