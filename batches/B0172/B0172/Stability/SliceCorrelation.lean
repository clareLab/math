module

public import B0172.Gaussian.OrthogonalDecomposition
public import B0172.OrnsteinUhlenbeck.SpectralGap
public import B0172.OrnsteinUhlenbeck.FirstChaos

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))
local notation "γ₂" => stdGaussian (EuclideanSpace ℝ (Fin 2))

noncomputable def weightedSliceMass (u v : EuclideanSpace ℝ (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, M.indicator 1 (orthogonalSum u v (x, y)) * exp (β * ‖y‖ ^ 2) ∂γ₂

theorem mehlerKernel_le_exp {m : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (x z : EuclideanSpace ℝ (Fin m)) :
    mehlerKernel s x z ≤ ((√(1 - s ^ 2)) ^ m)⁻¹ *
      exp (s / (2 * (1 - s ^ 2)) * (‖x‖ ^ 2 + ‖z‖ ^ 2)) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  unfold mehlerKernel
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have h2 : 2 * ⟪x, z⟫ ≤ ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
    nlinarith [real_inner_le_norm x z, sq_nonneg (‖x‖ - ‖z‖)]
  have h3 : s / (2 * (1 - s ^ 2)) * (‖x‖ ^ 2 + ‖z‖ ^ 2) * (2 * (1 - s ^ 2)) =
      s * (‖x‖ ^ 2 + ‖z‖ ^ 2) := by
    have h1' := h1.ne'
    field_simp
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 hs0, sq_nonneg s,
    mul_nonneg (sq_nonneg s) (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖z‖))]

theorem orthogonalSum_add (u v : EuclideanSpace ℝ (Fin n)) (a b : ℝ)
    (p q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    a • orthogonalSum u v p + b • orthogonalSum u v q =
      orthogonalSum u v (a • p.1 + b • q.1, a • p.2 + b • q.2) := by
  simp only [orthogonalSum, complementProjection, inner_add_right, real_inner_smul_right,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  module

theorem integral_mul_ornsteinUhlenbeck_le_integral_sq {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∫ x, h x * ornsteinUhlenbeck σ h x ∂γ ≤ ∫ x, h x ^ 2 ∂γ := by
  set a := ∫ x, h x ∂γ with ha
  set w := ∫ x, h x • x ∂γ with hw
  have hr : LinearGrowth (fun x ↦ h x - a - ⟪w, x⟫) :=
    (hh.sub (linearGrowth_const a)).sub (linearGrowth_inner w)
  have hσ' : σ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], hσ.2⟩
  have h1 := integral_mul_ornsteinUhlenbeck_eq_add hh ha.symm hw.symm hσ'
  have h2 := integral_mul_ornsteinUhlenbeck_eq_add hh ha.symm hw.symm
    (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
  simp only [ornsteinUhlenbeck_one] at h2
  have hle := integral_mul_ornsteinUhlenbeck_le_of_orthogonal hr
    (integral_sub_sub_inner_eq_zero hh ha.symm w)
    (integral_inner_mul_sub_sub_inner_eq_zero hh hw.symm a) hσ
  have hr2 : ∫ x, (h x - a - ⟪w, x⟫) ^ 2 ∂γ = ∫ x, (h x - a - ⟪w, x⟫) * (h x - a - ⟪w, x⟫) ∂γ := by
    simp_rw [sq]
  have hh2 : ∫ x, h x ^ 2 ∂γ = ∫ x, h x * h x ∂γ := by simp_rw [sq]
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
  have hr0 : 0 ≤ ∫ x, (h x - a - ⟪w, x⟫) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [h1, hh2, h2, ← hr2]
  nlinarith [sq_nonneg ‖w‖, hσ.2, mul_le_mul_of_nonneg_right hσ2 hr0]

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

omit hu hv huv in
theorem measurable_weightedSliceMass {M : Set (EuclideanSpace ℝ (Fin n))} (hM : MeasurableSet M)
    (β : ℝ) : Measurable (weightedSliceMass u v M β) := by
  have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) ↦
      M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v p) *
        exp (β * ‖p.2‖ ^ 2)) :=
    (((measurable_one.indicator hM).comp (measurable_orthogonalSum u v)).mul
      (Continuous.measurable (by fun_prop))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

omit hu hv huv in
theorem weightedSliceMass_nonneg (M : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ weightedSliceMass u v M β x :=
  integral_nonneg fun y ↦ mul_nonneg (by
    by_cases hy : orthogonalSum u v (x, y) ∈ M <;> simp [hy]) (exp_pos _).le

omit hu hv huv in
theorem weightedSliceMass_le (M : Set (EuclideanSpace ℝ (Fin n))) {β : ℝ} (hβ : β < 1 / 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedSliceMass u v M β x ≤ ((√(1 - 2 * β)) ^ 2)⁻¹ := by
  have hi := integrable_exp_mul_sq_norm (n := 2) hβ
  have hval := integral_exp_inner_add_sq (n := 2) hβ 0
  simp only [inner_zero_left, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, exp_zero, mul_one] at hval
  rw [← hval]
  refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg (by
    by_cases hy : orthogonalSum u v (x, y) ∈ M <;> simp [hy]) (exp_pos _).le) hi
    (ae_of_all _ fun y ↦ ?_)
  have : M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x, y)) ≤ 1 := by
    by_cases hy : orthogonalSum u v (x, y) ∈ M <;> simp [hy]
  nlinarith [exp_pos (β * ‖y‖ ^ 2)]

omit hu hv huv in
theorem linearGrowth_weightedSliceMass {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : MeasurableSet M) {β : ℝ} (hβ : β < 1 / 2) :
    LinearGrowth (weightedSliceMass u v M β) := by
  refine ⟨measurable_weightedSliceMass (u := u) (v := v) hM β, ((√(1 - 2 * β)) ^ 2)⁻¹, fun x ↦ ?_⟩
  rw [abs_of_nonneg (weightedSliceMass_nonneg (u := u) (v := v) M β x)]
  have h := weightedSliceMass_le (u := u) (v := v) M hβ x
  have h0 : 0 ≤ ((√(1 - 2 * β)) ^ 2)⁻¹ := by positivity
  nlinarith [norm_nonneg x]

theorem ornsteinUhlenbeck_indicator_orthogonalSum_le {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : MeasurableSet M) (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin 2)) :
    ornsteinUhlenbeck (1 / 16) (M.indicator 1) (orthogonalSum u v (x₀, y₀)) ≤
      256 / 255 * exp (8 / 255 * ‖y₀‖ ^ 2) *
        ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x₀ := by
  have hσ : (1 / 16 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hs : √(1 - (1 / 16 : ℝ) ^ 2) ^ 2 = 255 / 256 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hK : ∀ y z : EuclideanSpace ℝ (Fin 2), mehlerKernel (1 / 16) y z ≤
      256 / 255 * exp (8 / 255 * (‖y‖ ^ 2 + ‖z‖ ^ 2)) := by
    intro y z
    have := mehlerKernel_le_exp (m := 2) (s := 1 / 16) (by norm_num) (by norm_num) y z
    rw [hs, show (1 / 16 : ℝ) / (2 * (1 - (1 / 16) ^ 2)) = 8 / 255 by norm_num] at this
    calc mehlerKernel (1 / 16) y z ≤ (255 / 256)⁻¹ * exp (8 / 255 * (‖y‖ ^ 2 + ‖z‖ ^ 2)) := this
      _ = _ := by norm_num
  have hind : ∀ z : EuclideanSpace ℝ (Fin n),
      0 ≤ M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z ∧
      M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z ≤ 1 := fun z ↦ by
    by_cases hz : z ∈ M <;> simp [hz]
  obtain ⟨s, hs_def⟩ : ∃ s, s = √(1 - (1 / 16 : ℝ) ^ 2) := ⟨_, rfl⟩
  have hF : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
        ((1 / 16 : ℝ) • orthogonalSum u v (x₀, y₀) + s • g)) γ :=
    integrable_comp_affine (linearGrowth_indicator hM) _ _ _
  have hlhs : ornsteinUhlenbeck (1 / 16) (M.indicator 1) (orthogonalSum u v (x₀, y₀)) =
      ∫ x', ∫ y, M.indicator 1 (orthogonalSum u v ((1 / 16 : ℝ) • x₀ + s • x',
        (1 / 16 : ℝ) • y₀ + s • y)) ∂γ₂ ∂γ := by
    unfold ornsteinUhlenbeck
    rw [← hs_def, integral_eq_integral_slices hu hv huv hF]
    refine integral_congr_ae (ae_of_all _ fun x' ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    beta_reduce
    rw [orthogonalSum_add]
  rw [hlhs]
  have hinner : ∀ x' : EuclideanSpace ℝ (Fin n),
      ∫ y, M.indicator 1 (orthogonalSum u v ((1 / 16 : ℝ) • x₀ + s • x',
        (1 / 16 : ℝ) • y₀ + s • y)) ∂γ₂ ≤
      256 / 255 * exp (8 / 255 * ‖y₀‖ ^ 2) *
        weightedSliceMass u v M (8 / 255) ((1 / 16 : ℝ) • x₀ + s • x') := by
    intro x'
    set w := (1 / 16 : ℝ) • x₀ + s • x'
    have hGm : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦
        M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (w, y)) :=
      (measurable_one.indicator hM).comp ((measurable_orthogonalSum u v).comp
        (measurable_const.prodMk measurable_id))
    rw [hs_def, integral_comp_eq_integral_mul_mehlerKernel hσ y₀
      (fun y ↦ M.indicator 1 (orthogonalSum u v (w, y)))]
    have hi1 := integrable_mehlerKernel hσ y₀ hGm (C := 1) (m := 0)
      (fun z ↦ by rw [pow_zero, mul_one, abs_of_nonneg (hind _).1]; exact (hind _).2)
    have hi2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (w, y)) *
          (256 / 255 * exp (8 / 255 * (‖y₀‖ ^ 2 + ‖y‖ ^ 2)))) γ₂ := by
      have := (integrable_exp_mul_sq_norm (n := 2) (β := 8 / 255) (by norm_num)).const_mul
        (256 / 255 * exp (8 / 255 * ‖y₀‖ ^ 2))
      refine this.mono' (hGm.mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hind _).1, abs_of_pos (by positivity)]
      have he : exp (8 / 255 * (‖y₀‖ ^ 2 + ‖y‖ ^ 2)) =
          exp (8 / 255 * ‖y₀‖ ^ 2) * exp (8 / 255 * ‖y‖ ^ 2) := by
        rw [← exp_add]; ring_nf
      rw [he]
      have := (hind (orthogonalSum u v (w, y))).2
      have hp : 0 ≤ 256 / 255 * (exp (8 / 255 * ‖y₀‖ ^ 2) * exp (8 / 255 * ‖y‖ ^ 2)) := by
        positivity
      nlinarith
    calc ∫ y, M.indicator 1 (orthogonalSum u v (w, y)) * mehlerKernel (1 / 16) y₀ y ∂γ₂ ≤
        ∫ y, M.indicator 1 (orthogonalSum u v (w, y)) *
          (256 / 255 * exp (8 / 255 * (‖y₀‖ ^ 2 + ‖y‖ ^ 2))) ∂γ₂ :=
          integral_mono hi1 hi2 fun y ↦ mul_le_mul_of_nonneg_left (hK y₀ y) (hind _).1
      _ = 256 / 255 * exp (8 / 255 * ‖y₀‖ ^ 2) * weightedSliceMass u v M (8 / 255) w := by
          rw [weightedSliceMass, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          beta_reduce
          rw [show 8 / 255 * (‖y₀‖ ^ 2 + ‖y‖ ^ 2) = 8 / 255 * ‖y₀‖ ^ 2 + 8 / 255 * ‖y‖ ^ 2 by ring,
            exp_add]
          ring
  have hmG := linearGrowth_weightedSliceMass (u := u) (v := v) hM (β := 8 / 255) (by norm_num)
  rw [ornsteinUhlenbeck, ← hs_def, ← integral_const_mul]
  have hR : Integrable (fun x' ↦ 256 / 255 * exp (8 / 255 * ‖y₀‖ ^ 2) *
      weightedSliceMass u v M (8 / 255) ((1 / 16 : ℝ) • x₀ + s • x')) γ :=
    (integrable_comp_affine hmG _ _ _).const_mul _
  have hLm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) ↦
      M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v
        ((1 / 16 : ℝ) • x₀ + s • p.1, (1 / 16 : ℝ) • y₀ + s • p.2))) :=
    ((measurable_one.indicator hM).comp ((measurable_orthogonalSum u v).comp
      (by fun_prop))).stronglyMeasurable
  have hL : Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦ ∫ y,
      M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
      (orthogonalSum u v ((1 / 16 : ℝ) • x₀ + s • x', (1 / 16 : ℝ) • y₀ + s • y)) ∂γ₂) γ := by
    refine (integrable_const (1 : ℝ)).mono' hLm.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x' ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ y, |M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v
          ((1 / 16 : ℝ) • x₀ + s • x', (1 / 16 : ℝ) • y₀ + s • y))| ∂γ₂ ≤ ∫ _y, (1 : ℝ) ∂γ₂ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const 1)
            (ae_of_all _ fun y ↦ by
              beta_reduce
              rw [abs_of_nonneg (hind _).1]
              exact (hind _).2)
      _ = 1 := by simp
  exact integral_mono hL hR hinner

theorem integral_indicator_mul_ornsteinUhlenbeck_le {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : MeasurableSet M) :
    ∫ x, M.indicator 1 x * ornsteinUhlenbeck (1 / 16) (M.indicator 1) x ∂γ ≤
      256 / 255 * ∫ x, weightedSliceMass u v M (8 / 255) x ^ 2 ∂γ := by
  have hσ : |(1 / 16 : ℝ)| ≤ 1 := by norm_num
  have hTM := linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hM) hσ
  have hmG := linearGrowth_weightedSliceMass (u := u) (v := v) hM (β := 8 / 255) (by norm_num)
  have hTm := linearGrowth_ornsteinUhlenbeck hmG hσ
  have hind : ∀ z : EuclideanSpace ℝ (Fin n),
      0 ≤ M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z ∧
      M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z ≤ 1 := fun z ↦ by
    by_cases hz : z ∈ M <;> simp [hz]
  have hTm0 : ∀ x, 0 ≤ ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x :=
    fun x ↦ ornsteinUhlenbeck_nonneg (weightedSliceMass_nonneg (u := u) (v := v) M _) _ x
  rw [integral_eq_integral_slices hu hv huv ((linearGrowth_indicator hM).integrable_mul hTM)]
  have hpt : ∀ x' : EuclideanSpace ℝ (Fin n),
      ∫ y, M.indicator 1 (orthogonalSum u v (x', y)) *
        ornsteinUhlenbeck (1 / 16) (M.indicator 1) (orthogonalSum u v (x', y)) ∂γ₂ ≤
      256 / 255 * (weightedSliceMass u v M (8 / 255) x' *
        ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x') := by
    intro x'
    have hGm : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦
        M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x', y)) :=
      (measurable_one.indicator hM).comp ((measurable_orthogonalSum u v).comp
        (measurable_const.prodMk measurable_id))
    have hi1 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x', y)) *
          ornsteinUhlenbeck (1 / 16) (M.indicator 1) (orthogonalSum u v (x', y))) γ₂ := by
      have hTm' : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦
          ornsteinUhlenbeck (1 / 16) (M.indicator 1) (orthogonalSum u v (x', y)) :=
        hTM.1.comp ((measurable_orthogonalSum u v).comp (measurable_const.prodMk measurable_id))
      refine (integrable_const (1 : ℝ)).mono' (hGm.mul hTm').aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have h1 := ornsteinUhlenbeck_indicator_mem_Icc hM (1 / 16) (orthogonalSum u v (x', y))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hind _).1, abs_of_nonneg h1.1]
      exact (mul_le_of_le_one_left h1.1 (hind _).2).trans h1.2
    have hi2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        M.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (orthogonalSum u v (x', y)) *
          (256 / 255 * exp (8 / 255 * ‖y‖ ^ 2) *
            ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x')) γ₂ := by
      have := (integrable_exp_mul_sq_norm (n := 2) (β := 8 / 255) (by norm_num)).const_mul
        (256 / 255 * ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x')
      refine this.mono' (hGm.mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hind _).1,
        abs_of_nonneg (by have := hTm0 x'; positivity)]
      have := (hind (orthogonalSum u v (x', y))).2
      have hp : 0 ≤ 256 / 255 * exp (8 / 255 * ‖y‖ ^ 2) *
          ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x' := by
        have := hTm0 x'; positivity
      nlinarith
    calc ∫ y, M.indicator 1 (orthogonalSum u v (x', y)) *
          ornsteinUhlenbeck (1 / 16) (M.indicator 1) (orthogonalSum u v (x', y)) ∂γ₂ ≤
        ∫ y, M.indicator 1 (orthogonalSum u v (x', y)) *
          (256 / 255 * exp (8 / 255 * ‖y‖ ^ 2) *
            ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x') ∂γ₂ :=
          integral_mono hi1 hi2 fun y ↦ mul_le_mul_of_nonneg_left
            (ornsteinUhlenbeck_indicator_orthogonalSum_le hu hv huv hM x' y) (hind _).1
      _ = 256 / 255 * (weightedSliceMass u v M (8 / 255) x' *
          ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x') := by
          rw [weightedSliceMass, ← integral_mul_const, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          beta_reduce
          ring
  have hiL : Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦ ∫ y, M.indicator 1
      (orthogonalSum u v (x', y)) * ornsteinUhlenbeck (1 / 16) (M.indicator 1)
        (orthogonalSum u v (x', y)) ∂γ₂) γ :=
    (integrable_slices hu hv huv
      ((linearGrowth_indicator hM).integrable_mul hTM)).integral_prod_left
  calc ∫ x', ∫ y, M.indicator 1 (orthogonalSum u v (x', y)) *
        ornsteinUhlenbeck (1 / 16) (M.indicator 1) (orthogonalSum u v (x', y)) ∂γ₂ ∂γ ≤
      ∫ x', 256 / 255 * (weightedSliceMass u v M (8 / 255) x' *
        ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x') ∂γ :=
        integral_mono hiL ((hmG.integrable_mul hTm).const_mul _) hpt
    _ = 256 / 255 * ∫ x', weightedSliceMass u v M (8 / 255) x' *
        ornsteinUhlenbeck (1 / 16) (weightedSliceMass u v M (8 / 255)) x' ∂γ :=
        integral_const_mul _ _
    _ ≤ 256 / 255 * ∫ x, weightedSliceMass u v M (8 / 255) x ^ 2 ∂γ :=
        mul_le_mul_of_nonneg_left (integral_mul_ornsteinUhlenbeck_le_integral_sq hmG
          (by norm_num)) (by norm_num)

end Orthonormal

end B0172
