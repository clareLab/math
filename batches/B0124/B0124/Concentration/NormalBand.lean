module

public import B0124.ReverseHypercontractivity.HolderDualDensity
public import B0124.Gaussian.WeightedThresholds
public import B0124.Simplex.Substitution

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def tiltedFiberIntegral (ρ b : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ t, A.indicator 1 (x + (t - ⟪u, x⟫) • u) * exp (ρ / (1 + ρ) * (b * (t - b)))
    ∂gaussianReal 0 1) / gaussianTail b

theorem integral_mul_integral_mul_le {f g w : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hw : Measurable w) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1) (hg0 : ∀ t, 0 ≤ g t)
    (hg1 : ∀ t, g t ≤ 1) (hw0 : ∀ t, 0 ≤ w t) {α₁ β₁ α₂ β₂ W : ℝ}
    (hfs : ∀ t ∉ Icc α₁ β₁, f t = 0) (hgs : ∀ t ∉ Icc α₂ β₂, g t = 0)
    (hfw : ∀ t, f t * w t ≤ W) (hgw : ∀ t, g t * w t ≤ W) {c σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 ≤ κ)
    (hM : ∀ t ∈ Icc α₁ β₁, ∀ y ∈ Icc α₂ β₂,
      κ * w t * (w y * phi y) ≤ phi ((y - c * t) / σ) / σ) :
    κ * ((∫ t, f t * w t ∂gaussianReal 0 1) * ∫ t, g t * w t ∂gaussianReal 0 1) ≤
      ∫ t, f t * ∫ b, g (c * t + σ * b) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hgwi : Integrable (fun y ↦ phi y * (g y * w y)) := by
    refine (integrable_phi.mul_const W).mono'
      (measurable_phi.mul (hg.mul hw)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg y) (mul_nonneg (hg0 y) (hw0 y)))]
    exact mul_le_mul_of_nonneg_left (hgw y) (phi_nonneg y)
  have hIg : ∫ t, g t * w t ∂gaussianReal 0 1 = ∫ y, phi y * (g y * w y) := by
    rw [integral_gaussianReal_eq]
    simp only [smul_eq_mul]
  have hIg0 : 0 ≤ ∫ y, phi y * (g y * w y) :=
    integral_nonneg fun y ↦ mul_nonneg (phi_nonneg y) (mul_nonneg (hg0 y) (hw0 y))
  rw [hIg, mul_comm κ, mul_assoc, ← integral_mul_const]
  have hW : 0 ≤ W := (mul_nonneg (hf0 0) (hw0 0)).trans (hfw 0)
  have hinner : ∀ t, ∫ b, g (c * t + σ * b) ∂gaussianReal 0 1 ∈ Icc 0 1 := fun t ↦
    integral_mem_Icc_of_forall_mem_Icc (hg.comp (by fun_prop)) fun b ↦ ⟨hg0 _, hg1 _⟩
  have hinm : Measurable fun t ↦ ∫ b, g (c * t + σ * b) ∂gaussianReal 0 1 :=
    measurable_integral_of_measurable (F := fun t b ↦ g (c * t + σ * b)) (hg.comp (by fun_prop))
  refine integral_mono (integrable_of_abs_le_of_measurable (C := W * ((∫ y, phi y *
    (g y * w y)) * κ)) ((hf.mul hw).mul_const _) fun t ↦ ?_) (integrable_of_abs_le_of_measurable
      (C := 1) (hf.mul hinm) fun t ↦ ?_) fun t ↦ ?_
  · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hf0 t) (hw0 t)) (mul_nonneg hIg0 hκ))]
    exact mul_le_mul_of_nonneg_right (hfw t) (mul_nonneg hIg0 hκ)
  · rw [abs_of_nonneg (mul_nonneg (hf0 t) (hinner t).1)]
    exact mul_le_one_of_le_one (hf1 t) (hinner t).1 (hinner t).2
  · dsimp only
    by_cases ht : t ∈ Icc α₁ β₁
    · rw [integral_comp_affine_gaussianReal g hσ (c * t), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hf0 t)
      rw [← integral_mul_const, ← integral_const_mul]
      have hφi : Integrable fun y ↦ phi ((y - c * t) / σ) / σ :=
        ((integrable_phi.comp_div hσ.ne').comp_sub_right (c * t)).div_const σ
      refine integral_mono ((hgwi.mul_const κ).const_mul (w t))
        (hφi.mono' (((measurable_phi.comp ((measurable_id.sub_const _).div_const σ)).div_const
          σ).mul hg).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)) fun y ↦ ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (phi_nonneg _) hσ.le)
          (hg0 y))]
        exact mul_le_of_le_one_right (div_nonneg (phi_nonneg _) hσ.le) (hg1 y)
      · by_cases hy : y ∈ Icc α₂ β₂
        · have h := mul_le_mul_of_nonneg_right (hM t ht y hy) (hg0 y)
          calc w t * (phi y * (g y * w y) * κ) = κ * w t * (w y * phi y) * g y := by ring
            _ ≤ phi ((y - c * t) / σ) / σ * g y := h
        · simp [hgs y hy]
    · simp [hfs t ht]

theorem band_exponent_le {ρ b L v w : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hb : 0 < b)
    (hv : |v| ≤ L) (hw : |w| ≤ L) :
    -((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2)) + ρ / (1 + ρ) * v + (-v - v ^ 2 / b ^ 2 / 2) +
        ρ / (1 + ρ) * w + (-w - w ^ 2 / b ^ 2 / 2) ≤
      -(1 / (1 + ρ) * (v + w)) - (v ^ 2 - 2 * ρ * v * w + w ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have h2ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hD : 0 < (1 - ρ ^ 2) * b ^ 2 := mul_pos h2ρ (pow_pos hb 2)
  have hL : 0 ≤ L := (abs_nonneg v).trans hv
  have hv2 : v ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hw2 : w ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs w]
    exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hvw : v * w ≤ L ^ 2 := by
    have := mul_le_mul hv hw (abs_nonneg w) hL
    rw [← abs_mul] at this
    nlinarith [le_abs_self (v * w)]
  have key : ρ ^ 2 * (v ^ 2 + w ^ 2) - 2 * ρ * v * w ≤ 2 * (ρ ^ 2 - ρ) * L ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_left (add_le_add hv2 hw2) (sq_nonneg ρ)
    have a2 := mul_le_mul_of_nonneg_left hvw (by linarith : 0 ≤ -2 * ρ)
    nlinarith
  have e : -((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2)) + ρ / (1 + ρ) * v +
        (-v - v ^ 2 / b ^ 2 / 2) + ρ / (1 + ρ) * w + (-w - w ^ 2 / b ^ 2 / 2) -
      (-(1 / (1 + ρ) * (v + w)) - (v ^ 2 - 2 * ρ * v * w + w ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) =
      (ρ ^ 2 * (v ^ 2 + w ^ 2) - 2 * ρ * v * w - 2 * (ρ ^ 2 - ρ) * L ^ 2) /
        (2 * ((1 - ρ ^ 2) * b ^ 2)) := by
    field_simp
    ring
  have h : (ρ ^ 2 * (v ^ 2 + w ^ 2) - 2 * ρ * v * w - 2 * (ρ ^ 2 - ρ) * L ^ 2) /
      (2 * ((1 - ρ ^ 2) * b ^ 2)) ≤ 0 := by
    rw [div_le_iff₀ (by linarith), zero_mul]
    linarith
  linarith

theorem mul_exp_mul_phi_le_of_band {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hb : 0 < b)
    {v w : ℝ} (hv : |v| ≤ L) (hw : |w| ≤ L) :
    exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) * exp (ρ / (1 + ρ) * v) *
        (exp (ρ / (1 + ρ) * w) * phi (b + w / b)) ≤
      phi ((b + w / b - ρ * (b + v / b)) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) := by
  have hσ : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hφ : ∀ s, phi (b + s / b) = phi b * exp (-s - s ^ 2 / b ^ 2 / 2) := fun s ↦ by
    rw [← phi_div_sq_eq_exp b s hb.ne', mul_div_cancel₀ _ (phi_pos b).ne']
  have key := phi_mul_phi_affine_eq (s := v) (t := w) hρ1 (by linarith) hb
  have hC : 0 ≤ phi b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) := by positivity
  refine le_of_mul_le_mul_left ?_ (phi_pos (b + v / b))
  rw [key]
  calc phi (b + v / b) * (exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) * exp (ρ / (1 + ρ) * v) *
        (exp (ρ / (1 + ρ) * w) * phi (b + w / b)))
      = phi b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
          (exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) * exp (ρ / (1 + ρ) * v) *
            exp (-v - v ^ 2 / b ^ 2 / 2) * exp (ρ / (1 + ρ) * w) *
              exp (-w - w ^ 2 / b ^ 2 / 2)) := by
        rw [hφ v, hφ w]
        ring
    _ = phi b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
          exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2)) + ρ / (1 + ρ) * v +
            (-v - v ^ 2 / b ^ 2 / 2) + ρ / (1 + ρ) * w + (-w - w ^ 2 / b ^ 2 / 2)) := by
        simp only [exp_add]
    _ ≤ phi b ^ 2 * exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
          exp (-(1 / (1 + ρ) * (v + w)) -
            (v ^ 2 - 2 * ρ * v * w + w ^ 2) / (2 * (1 - ρ ^ 2) * b ^ 2)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (band_exponent_le hρ1 hρ0 hb hv hw)) hC

theorem band_kernel_le {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hb : 0 < b) {t y : ℝ}
    (ht : t ∈ Icc (b - L / b) (b + L / b)) (hy : y ∈ Icc (b - L / b) (b + L / b)) :
    exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) * exp (ρ / (1 + ρ) * (b * (t - b))) *
        (exp (ρ / (1 + ρ) * (b * (y - b))) * phi y) ≤
      phi ((y - ρ * t) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) := by
  have hband : ∀ z ∈ Icc (b - L / b) (b + L / b), |b * (z - b)| ≤ L := fun z hz ↦ by
    have h1 : L / b * b = L := div_mul_cancel₀ L hb.ne'
    rw [abs_le]
    constructor <;> nlinarith [hz.1, hz.2]
  have h := mul_exp_mul_phi_le_of_band hρ1 hρ0 hb (hband t ht) (hband y hy)
  have e : ∀ z, b + b * (z - b) / b = z := fun z ↦ by
    field_simp
    ring
  rwa [e t, e y] at h

theorem abs_le_of_mem_normalBand {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b L : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ normalBand u b L) {x : EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (hx : x + (t - ⟪u, x⟫) • u ∈ A) : |b * (t - b)| ≤ L := by
  have := hAB hx
  simp only [normalBand, mem_ofPred_eq, inner_add_sub_inner_smul hu] at this
  exact this

theorem mem_Icc_of_abs_le {b L t : ℝ} (hb : 0 < b) (h : |b * (t - b)| ≤ L) :
    t ∈ Icc (b - L / b) (b + L / b) := by
  rw [abs_le] at h
  have h1 : L / b * b = L := div_mul_cancel₀ L hb.ne'
  constructor <;> nlinarith [h.1, h.2]

theorem indicator_mul_exp_le {α : Type*} {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {A : Set α}
    {r : α → ℝ} (hA : ∀ t ∈ A, |b * (r t - b)| ≤ L) (t : α) :
    A.indicator (1 : α → ℝ) t * exp (ρ / (1 + ρ) * (b * (r t - b))) ≤
      exp (-(ρ / (1 + ρ)) * L) := by
  by_cases ht : t ∈ A
  · rw [indicator_of_mem ht, Pi.one_apply, one_mul]
    refine exp_le_exp.2 ?_
    have hlam : ρ / (1 + ρ) < 0 := div_neg_of_neg_of_pos hρ0 (by linarith)
    have := hA t ht
    rw [abs_le] at this
    nlinarith [this.1]
  · rw [indicator_of_notMem ht, zero_mul]
    exact (exp_pos _).le
theorem add_smul_add_sub_inner_smul {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) (τ t : ℝ) :
    x + τ • u + (t - ⟪u, x + τ • u⟫) • u = x + (t - ⟪u, x⟫) • u := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  module

theorem tiltedFiberIntegral_add_smul {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (ρ b : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    tiltedFiberIntegral ρ b u A (x + τ • u) = tiltedFiberIntegral ρ b u A x := by
  unfold tiltedFiberIntegral
  simp only [add_smul_add_sub_inner_smul hu]

theorem measurable_fiber {u : EuclideanSpace ℝ (Fin n)} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (ρ b : ℝ) :
    Measurable fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (q.1 + (q.2 - ⟪u, q.1⟫) • u) *
        exp (ρ / (1 + ρ) * (b * (q.2 - b))) :=
  ((measurable_one.indicator hA).comp (by fun_prop)).mul
    (continuous_exp.comp (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ρ / (1 + ρ) * (b * (q.2 - b)))).measurable

theorem measurable_tiltedFiberIntegral (u : EuclideanSpace ℝ (Fin n))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (ρ b : ℝ) :
    Measurable (tiltedFiberIntegral ρ b u A) :=
  (measurable_integral_of_measurable (F := fun x t ↦ A.indicator
    (1 : EuclideanSpace ℝ (Fin n) → ℝ) (x + (t - ⟪u, x⟫) • u) *
      exp (ρ / (1 + ρ) * (b * (t - b)))) (measurable_fiber hA ρ b)).div_const _

theorem mul_tiltedFiberIntegral (ρ b : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianTail b * tiltedFiberIntegral ρ b u A x =
      ∫ t, A.indicator 1 (x + (t - ⟪u, x⟫) • u) * exp (ρ / (1 + ρ) * (b * (t - b)))
        ∂gaussianReal 0 1 := by
  unfold tiltedFiberIntegral
  field_simp [(gaussianTail_pos b).ne']

theorem fiber_mem_Icc {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ normalBand u b L)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (x + (t - ⟪u, x⟫) • u) *
      exp (ρ / (1 + ρ) * (b * (t - b))) ∈ Icc 0 (exp (-(ρ / (1 + ρ)) * L)) := by
  refine ⟨mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (exp_pos _).le, ?_⟩
  have h := indicator_mul_exp_le hρ1 hρ0 (A := {t : ℝ | x + (t - ⟪u, x⟫) • u ∈ A}) (r := id)
    (fun t ht ↦ abs_le_of_mem_normalBand hu hAB ht) t
  have e : A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (x + (t - ⟪u, x⟫) • u) =
      {t : ℝ | x + (t - ⟪u, x⟫) • u ∈ A}.indicator 1 t := by
    by_cases hm : x + (t - ⟪u, x⟫) • u ∈ A
    · rw [indicator_of_mem hm, indicator_of_mem (show t ∈ {t : ℝ | x + (t - ⟪u, x⟫) • u ∈ A}
        from hm)]
      rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (show t ∉ {t : ℝ | x + (t - ⟪u, x⟫) • u ∈ A}
        from hm)]
  rw [e]
  exact h

theorem mul_tiltedFiberIntegral_mem_Icc {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hAB : A ⊆ normalBand u b L) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianTail b * tiltedFiberIntegral ρ b u A x ∈ Icc 0 (exp (-(ρ / (1 + ρ)) * L)) := by
  rw [mul_tiltedFiberIntegral]
  exact integral_mem_Icc_of_forall_mem_Icc (μ := gaussianReal 0 1) ((measurable_fiber hA ρ b).comp
    (measurable_const.prodMk measurable_id)) (fiber_mem_Icc hρ1 hρ0 hu hAB x)

theorem tiltedFiberIntegral_mem_Icc {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hL : 0 < L)
    (hb : 1 ≤ b) (hbL : 2 * L ≤ b ^ 2) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAB : A ⊆ normalBand u b L)
    (x : EuclideanSpace ℝ (Fin n)) :
    tiltedFiberIntegral ρ b u A x ∈ Icc 0 (4 * exp ((1 - ρ / (1 + ρ)) * L)) := by
  have hb0 : 0 < b := by linarith
  have hp := gaussianTail_pos b
  have h0 := (mul_tiltedFiberIntegral_mem_Icc hρ1 hρ0 hu hA hAB x).1
  refine ⟨nonneg_of_mul_nonneg_right (by linarith) hp, ?_⟩
  have hpt : ∀ t, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (x + (t - ⟪u, x⟫) • u) *
      exp (ρ / (1 + ρ) * (b * (t - b))) ≤
      exp (-(ρ / (1 + ρ)) * L) * (Ici (b - L / b)).indicator 1 t := by
    intro t
    by_cases hmem : x + (t - ⟪u, x⟫) • u ∈ A
    · have habs := abs_le_of_mem_normalBand hu hAB hmem
      have hI : t ∈ Ici (b - L / b) := (mem_Icc_of_abs_le hb0 habs).1
      rw [indicator_of_mem hI, Pi.one_apply, mul_one]
      exact (fiber_mem_Icc hρ1 hρ0 hu hAB x t).2
    · rw [indicator_of_notMem hmem, zero_mul]
      exact mul_nonneg (exp_pos _).le (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hint : ∫ t, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (x + (t - ⟪u, x⟫) • u) *
      exp (ρ / (1 + ρ) * (b * (t - b))) ∂gaussianReal 0 1 ≤
      ∫ t, exp (-(ρ / (1 + ρ)) * L) * (Ici (b - L / b)).indicator 1 t ∂gaussianReal 0 1 :=
    integral_mono (integrable_of_mem_Icc
    ((measurable_fiber hA ρ b).comp
    (measurable_const.prodMk measurable_id)) (fiber_mem_Icc hρ1 hρ0 hu hAB x))
    (((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul
      (exp (-(ρ / (1 + ρ)) * L))) hpt
  rw [integral_const_mul, integral_indicator_one measurableSet_Ici, gaussianReal_real_Ici,
    ← mul_tiltedFiberIntegral] at hint
  have hLb : L * b⁻¹ ^ 2 ≤ 1 / 2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hb0 2)]
    linarith
  have hT := gaussianTail_sub_div_le hb0 (by linarith) (by
    rw [div_lt_iff₀ hb0]
    nlinarith) (abs_of_pos hL).le
  have hc : (b⁻¹ + 1) / (1 - L * b⁻¹ ^ 2) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    linarith
  have hT' : gaussianTail (b - L / b) ≤ 4 * gaussianTail b * exp L :=
    hT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le) (exp_pos _).le)
  have e : exp ((1 - ρ / (1 + ρ)) * L) = exp (-(ρ / (1 + ρ)) * L) * exp L := by
    rw [← exp_add]
    ring_nf
  have key : gaussianTail b * tiltedFiberIntegral ρ b u A x ≤
      gaussianTail b * (4 * exp ((1 - ρ / (1 + ρ)) * L)) := by
    rw [e]
    calc gaussianTail b * tiltedFiberIntegral ρ b u A x
        ≤ exp (-(ρ / (1 + ρ)) * L) * gaussianTail (b - L / b) := hint
      _ ≤ exp (-(ρ / (1 + ρ)) * L) * (4 * gaussianTail b * exp L) :=
          mul_le_mul_of_nonneg_left hT' (exp_pos _).le
      _ = gaussianTail b * (4 * (exp (-(ρ / (1 + ρ)) * L) * exp L)) := by ring
  exact le_of_mul_le_mul_left key hp

theorem integral_indicator_mul_exp_mul_eq {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hAB : A ⊆ normalBand u b L) {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hWm : Measurable W) (hWinv : ∀ x (τ : ℝ), W (x + τ • u) = W x) {C : ℝ}
    (hWC : ∀ x, |W x| ≤ C) :
    ∫ x, A.indicator 1 x * (exp (ρ / (1 + ρ) * (b * (⟪u, x⟫ - b))) * W x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      gaussianTail b * ∫ x, tiltedFiberIntegral ρ b u A x * W x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hWC 0)
  have hm : Measurable fun x ↦ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
      (exp (ρ / (1 + ρ) * (b * (⟪u, x⟫ - b))) * W x) :=
    (measurable_one.indicator hA).mul ((continuous_exp.comp (by fun_prop : Continuous fun x :
      EuclideanSpace ℝ (Fin n) ↦ ρ / (1 + ρ) * (b * (⟪u, x⟫ - b)))).measurable.mul hWm)
  have hbd : ∀ x, |A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
      (exp (ρ / (1 + ρ) * (b * (⟪u, x⟫ - b))) * W x)| ≤ exp (-(ρ / (1 + ρ)) * L) * C := by
    intro x
    have h1 := indicator_mul_exp_le hρ1 hρ0 (A := A) (r := fun x ↦ ⟪u, x⟫)
      (fun z hz ↦ by simpa only [normalBand, mem_ofPred_eq] using hAB hz) x
    have h0 : 0 ≤ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
        exp (ρ / (1 + ρ) * (b * (⟪u, x⟫ - b))) :=
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (exp_pos _).le
    rw [← mul_assoc, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h1 (hWC x) (abs_nonneg _) (exp_pos _).le
  rw [integral_eq_integral_add_sub_inner_smul hu (integrable_of_abs_le_of_measurable hm hbd),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [inner_add_sub_inner_smul hu, apply_add_sub_inner_smul hWinv]
  have e : ∀ t, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (x + (t - ⟪u, x⟫) • u) *
      (exp (ρ / (1 + ρ) * (b * (t - b))) * W x) =
      A.indicator 1 (x + (t - ⟪u, x⟫) • u) * exp (ρ / (1 + ρ) * (b * (t - b))) * W x :=
    fun t ↦ by ring
  simp only [e]
  rw [integral_mul_const, ← mul_tiltedFiberIntegral]
  ring
theorem integral_integral_mono_of_abs_le' {G K : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → ℝ} (hG : Measurable (Function.uncurry G))
    (hK : Measurable (Function.uncurry K)) {C₁ C₂ : ℝ} (hG1 : ∀ x y, |G x y| ≤ C₁)
    (hK1 : ∀ x y, |K x y| ≤ C₂) (h : ∀ x y, G x y ≤ K x y) :
    ∫ x, ∫ y, G x y ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ x, ∫ y, K x y ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  integral_mono (integrable_of_abs_le_of_measurable (measurable_integral_of_measurable hG)
    fun x ↦ abs_integral_le_of_abs_le (hG1 x)) (integrable_of_abs_le_of_measurable
      (measurable_integral_of_measurable hK) fun x ↦ abs_integral_le_of_abs_le (hK1 x))
    fun x ↦ integral_mono (integrable_of_abs_le_of_measurable (hG.comp
      (measurable_const.prodMk measurable_id)) (hG1 x)) (integrable_of_abs_le_of_measurable
        (hK.comp (measurable_const.prodMk measurable_id)) (hK1 x)) fun y ↦ h x y

theorem measurable_integral_integral_add_sub_inner_smul (u : EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun x y ↦ ∫ t, ∫ t', F (x + (t - ⟪u, x⟫) • u)
      (y + (t' - ⟪u, y⟫) • u) ∂gaussianReal 0 1 ∂gaussianReal 0 1) := by
  have hD : Measurable fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ q.1 + (q.2 - ⟪u, q.1⟫) • u := by
    fun_prop
  refine measurable_integral_of_measurable (F := fun p : EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) ↦ fun t : ℝ ↦ ∫ t', F (p.1 + (t - ⟪u, p.1⟫) • u)
      (p.2 + (t' - ⟪u, p.2⟫) • u) ∂gaussianReal 0 1) ?_
  refine measurable_integral_of_measurable (F := fun q : (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n)) × ℝ ↦ fun t' : ℝ ↦ F (q.1.1 + (q.2 - ⟪u, q.1.1⟫) • u)
      (q.1.2 + (t' - ⟪u, q.1.2⟫) • u)) ?_
  exact hF.comp ((hD.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst))).prodMk (hD.comp ((measurable_snd.comp
      (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))

theorem mul_le_integral_integral_fiber {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hb : 0 < b)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hAB : A ⊆ normalBand u b L) (x y : EuclideanSpace ℝ (Fin n)) :
    exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) *
        (gaussianTail b * tiltedFiberIntegral ρ b u A x) *
        (gaussianTail b * tiltedFiberIntegral ρ b u A (ρ • x + √(1 - ρ ^ 2) • y)) ≤
      ∫ t, ∫ t', A.indicator 1 (x + (t - ⟪u, x⟫) • u) *
        A.indicator 1 (ρ • (x + (t - ⟪u, x⟫) • u) + √(1 - ρ ^ 2) • (y + (t' - ⟪u, y⟫) • u))
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hσ0 : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hκ0 : 0 ≤ exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
      exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) :=
    mul_nonneg (div_nonneg (exp_pos _).le hσ0.le) (exp_pos _).le
  simp only [smul_add_sub_inner_smul_add, integral_const_mul]
  rw [mul_tiltedFiberIntegral, mul_tiltedFiberIntegral]
  have hfm : ∀ w : EuclideanSpace ℝ (Fin n), Measurable fun t : ℝ ↦
      A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (w + (t - ⟪u, w⟫) • u) :=
    fun w ↦ (measurable_one.indicator hA).comp (by fun_prop)
  have hf01 : ∀ (w : EuclideanSpace ℝ (Fin n)) t,
      A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (w + (t - ⟪u, w⟫) • u) ∈ Icc 0 1 :=
    fun w t ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) _,
      indicator_le_self' (fun _ _ ↦ zero_le_one) _⟩
  have hfs : ∀ (w : EuclideanSpace ℝ (Fin n)) t, t ∉ Icc (b - L / b) (b + L / b) →
      A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (w + (t - ⟪u, w⟫) • u) = 0 :=
    fun w t ht ↦ indicator_of_notMem (fun hmem ↦ ht (mem_Icc_of_abs_le hb
      (abs_le_of_mem_normalBand hu hAB hmem))) _
  have hwm : Measurable fun t : ℝ ↦ exp (ρ / (1 + ρ) * (b * (t - b))) :=
    (continuous_exp.comp (by fun_prop : Continuous fun t : ℝ ↦
      ρ / (1 + ρ) * (b * (t - b)))).measurable
  have key := integral_mul_integral_mul_le (hfm x) (hfm (ρ • x + √(1 - ρ ^ 2) • y)) hwm
    (fun t ↦ (hf01 x t).1) (fun t ↦ (hf01 x t).2) (fun t ↦ (hf01 _ t).1)
    (fun t ↦ (hf01 _ t).2) (fun t ↦ (exp_pos _).le) (hfs x) (hfs _)
    (fun t ↦ (fiber_mem_Icc hρ1 hρ0 hu hAB x t).2) (fun t ↦ (fiber_mem_Icc hρ1 hρ0 hu hAB _ t).2)
    hσ0 hκ0 (fun t ht y hy ↦ band_kernel_le hρ1 hρ0 hb ht hy)
  rw [mul_assoc]
  exact key

theorem noiseStability_ge_of_subset_normalBand {ρ b L : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0)
    (hb : 0 < b) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAB : A ⊆ normalBand u b L) :
    exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) * gaussianTail b ^ 2 *
        ∫ x, tiltedFiberIntegral ρ b u A x *
          ornsteinUhlenbeck ρ (tiltedFiberIntegral ρ b u A) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      noiseStability ρ A := by
  have hσ0 : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hκ0 : 0 ≤ exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
      exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) :=
    mul_nonneg (div_nonneg (exp_pos _).le hσ0.le) (exp_pos _).le
  have hhm := measurable_tiltedFiberIntegral u hA ρ b
  have hph := mul_tiltedFiberIntegral_mem_Icc hρ1 hρ0 hu hA hAB
  have hFm : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
      A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
        A.indicator 1 (ρ • x + √(1 - ρ ^ 2) • y)) :=
    ((measurable_one.indicator hA).comp measurable_fst).mul
      ((measurable_one.indicator hA).comp (by fun_prop))
  have hF1 : ∀ x y : EuclideanSpace ℝ (Fin n), |A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
      A.indicator 1 (ρ • x + √(1 - ρ ^ 2) • y)| ≤ 1 := fun x y ↦ abs_indicator_one_mul_le A A _ _
  have hS : noiseStability ρ A = ∫ x, ∫ y, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
      A.indicator 1 (ρ • x + √(1 - ρ ^ 2) • y) ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    unfold noiseStability ornsteinUhlenbeck
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
  have hL : exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) * gaussianTail b ^ 2 *
        ∫ x, tiltedFiberIntegral ρ b u A x *
          ornsteinUhlenbeck ρ (tiltedFiberIntegral ρ b u A) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, ∫ y, exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
        exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) *
        (gaussianTail b * tiltedFiberIntegral ρ b u A x) *
        (gaussianTail b * tiltedFiberIntegral ρ b u A (ρ • x + √(1 - ρ ^ 2) • y))
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    unfold ornsteinUhlenbeck
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    ring
  rw [hL, hS, integral_integral_eq_integral_add_sub_inner_smul hu hFm hF1]
  refine integral_integral_mono_of_abs_le' ((measurable_const.mul (measurable_const.mul
    (hhm.comp measurable_fst))).mul (measurable_const.mul (hhm.comp (by fun_prop))))
    (measurable_integral_integral_add_sub_inner_smul u hFm)
    (C₁ := exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) *
      exp (-((ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2))) * exp (-(ρ / (1 + ρ)) * L) *
        exp (-(ρ / (1 + ρ)) * L)) (C₂ := 1) (fun x y ↦ ?_) (fun x y ↦ abs_integral_le_of_abs_le
        fun t ↦ abs_integral_le_of_abs_le fun t' ↦ hF1 _ _)
    (fun x y ↦ mul_le_integral_integral_fiber hρ1 hρ0 hb hu hA hAB x y)
  have h1 := hph x
  have h2 := hph (ρ • x + √(1 - ρ ^ 2) • y)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hκ0 h1.1) h2.1)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1.2 hκ0) h2.2 h2.1
    (mul_nonneg hκ0 (exp_pos _).le)
theorem exists_sqrt_noiseStability_ge {ρ L ε : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) (hL : 0 < L)
    (hε : 0 < ε) :
    ∃ s δ b₀ : ℝ, s ∈ Ioo (0 : ℝ) 1 ∧ δ ∈ Ioc (0 : ℝ) 1 ∧
      (∀ b, b₀ ≤ b → 1 ≤ b ∧ 2 * L ≤ b ^ 2) ∧ ∀ (b : ℝ) (n : ℕ)
      (u : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))), b₀ ≤ b → ‖u‖ = 1 →
      MeasurableSet A → A ⊆ normalBand u b L →
      gaussianTail b * √(exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2)) *
        ((∫ x, A.indicator 1 x * (exp (ρ / (1 + ρ) * (b * (⟪u, x⟫ - b))) *
          holderDualDensity (1 + ρ) s δ (tiltedFiberIntegral ρ b u A) x ^ (ρ / (1 + ρ)))
            ∂stdGaussian (EuclideanSpace ℝ (Fin n))) / gaussianTail b - ε) ≤
        √(noiseStability ρ A) := by
  have hq : 0 < 1 + ρ := by linarith
  have hlam : ρ / (1 + ρ) < 0 := div_neg_of_neg_of_pos hρ0 hq
  have h2ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  set H := 4 * exp ((1 - ρ / (1 + ρ)) * L) with hH
  have hH0 : 0 < H := by positivity
  obtain ⟨s, δ, hs, hδ, hdual⟩ := exists_holderDualDensity_bound hρ1 hρ0 hH0 (half_pos hε)
  set m := (δ / (H + 1)) ^ (1 + ρ) with hm
  have hm0 : 0 < m := rpow_pos_of_pos (div_pos hδ.1 (by linarith)) _
  set Qmax := H * m ^ (ρ / (1 + ρ)) with hQmax
  have hQmax0 : 0 ≤ Qmax := mul_nonneg hH0.le (rpow_nonneg hm0.le _)
  set c₀ := (ρ ^ 2 - ρ) * L ^ 2 / (2 * (1 - ρ ^ 2)) with hc₀
  have hc₀0 : 0 ≤ c₀ := div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg L)) (by linarith)
  have hβ : Tendsto (fun b : ℝ ↦ c₀ * b⁻¹ ^ 2 * Qmax) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero.pow 2).const_mul c₀).mul_const Qmax
    simpa using this
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ((hβ.eventually (eventually_le_nhds (half_pos hε))).and
    ((eventually_ge_atTop 1).and ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop (2 * L))))
  refine ⟨s, δ, b₀, hs, hδ, fun b hb ↦ (hb₀ b hb).2, fun b n u A hb hu hA hAB ↦ ?_⟩
  obtain ⟨hβb, hb1, hbL⟩ := hb₀ b hb
  have hb0 : 0 < b := by linarith
  have hp := gaussianTail_pos b
  have hhm := measurable_tiltedFiberIntegral u hA ρ b
  have hh := tiltedFiberIntegral_mem_Icc hρ1 hρ0 hL hb1 hbL hu hA hAB
  set h := tiltedFiberIntegral ρ b u A with hhdef
  set W := holderDualDensity (1 + ρ) s δ h with hW
  have hWc := holderDualDensity_mem_Icc hhm hh hq.le hδ (s := s)
  have hWm : Measurable W :=
    measurable_ornsteinUhlenbeck (measurable_holderDualDensity_integrand hhm _ _ _) s
  have hWpm : Measurable fun x ↦ W x ^ (ρ / (1 + ρ)) := hWm.pow_const _
  have hWp : ∀ x, W x ^ (ρ / (1 + ρ)) ∈ Icc 0 (m ^ (ρ / (1 + ρ))) := fun x ↦
    ⟨rpow_nonneg (hm0.le.trans (hWc x).1) _, rpow_le_rpow_of_nonpos hm0 (hWc x).1 hlam.le⟩
  have hWinv : ∀ x (τ : ℝ), W (x + τ • u) = W x := fun x τ ↦
    holderDualDensity_add_smul (tiltedFiberIntegral_add_smul hu ρ b A) _ _ _ x τ
  have hQeq := integral_indicator_mul_exp_mul_eq hρ1 hρ0 hu hA hAB hWpm
    (fun x τ ↦ by simp only [hWinv]) (fun x ↦ abs_le_of_mem_Icc' (hWp x))
  rw [hQeq, mul_div_cancel_left₀ _ hp.ne']
  set Q := ∫ x, h x * W x ^ (ρ / (1 + ρ)) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) with hQ
  set X := ∫ x, h x * ornsteinUhlenbeck ρ h x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) with hX
  have hQX : Q ≤ √X + ε / 2 := hdual n h hhm hh
  have hX0 : 0 ≤ X := integral_nonneg fun x ↦ mul_nonneg (hh x).1
    (ornsteinUhlenbeck_nonneg (fun z ↦ (hh z).1) ρ x)
  have hQ0 : 0 ≤ Q := integral_nonneg fun x ↦ mul_nonneg (hh x).1 (hWp x).1
  have hQQ : Q ≤ Qmax := by
    have := integral_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
      (integrable_mul_of_abs_le hhm hWpm (fun x ↦ abs_le_of_mem_Icc' (hh x))
      (fun x ↦ abs_le_of_mem_Icc' (hWp x))) (integrable_const Qmax)
      (fun x ↦ mul_le_mul (hh x).2 (hWp x).2 (hWp x).1 hH0.le)
    simpa using this
  have hS := noiseStability_ge_of_subset_normalBand hρ1 hρ0 hb0 hu hA hAB
  set K₀ := exp (ρ / (1 + ρ) * b ^ 2) / √(1 - ρ ^ 2) with hK₀
  have hK₀0 : 0 ≤ K₀ := div_nonneg (exp_pos _).le (sqrt_nonneg _)
  set β := c₀ * b⁻¹ ^ 2 with hβdef
  have hβ0 : 0 ≤ β := mul_nonneg hc₀0 (sq_nonneg _)
  have e2 : (ρ ^ 2 - ρ) * L ^ 2 / ((1 - ρ ^ 2) * b ^ 2) = β + β := by
    rw [hβdef, hc₀]
    field_simp
    ring
  rw [e2] at hS
  have hsq : √(K₀ * exp (-(β + β)) * gaussianTail b ^ 2 * X) =
      gaussianTail b * √K₀ * exp (-β) * √X := by
    rw [sqrt_mul (mul_nonneg (mul_nonneg hK₀0 (exp_pos _).le) (sq_nonneg _)),
      sqrt_mul (mul_nonneg hK₀0 (exp_pos _).le), sqrt_mul hK₀0,
      show -(β + β) = -β + -β by ring, exp_add, sqrt_mul_self (exp_pos _).le, sqrt_sq hp.le]
    ring
  have hmain : gaussianTail b * √K₀ * exp (-β) * √X ≤ √(noiseStability ρ A) := by
    rw [← hsq]
    exact sqrt_le_sqrt hS
  have hc : 0 ≤ gaussianTail b * √K₀ := mul_nonneg hp.le (sqrt_nonneg _)
  by_cases hQε : Q ≤ ε / 2
  · have : gaussianTail b * √K₀ * (Q - ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
    exact this.trans (sqrt_nonneg _)
  · have h1 : Q - ε / 2 ≤ √X := by linarith
    have h2 : 1 - β ≤ exp (-β) := by linarith [add_one_le_exp (-β)]
    have h3 : (1 - β) * (Q - ε / 2) ≤ exp (-β) * √X :=
      calc (1 - β) * (Q - ε / 2) ≤ exp (-β) * (Q - ε / 2) :=
            mul_le_mul_of_nonneg_right h2 (by linarith)
        _ ≤ exp (-β) * √X := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    have h4 : β * Q ≤ β * Qmax := mul_le_mul_of_nonneg_left hQQ hβ0
    have h5 : Q - ε ≤ exp (-β) * √X := by nlinarith
    calc gaussianTail b * √K₀ * (Q - ε) ≤ gaussianTail b * √K₀ * (exp (-β) * √X) :=
          mul_le_mul_of_nonneg_left h5 hc
      _ = gaussianTail b * √K₀ * exp (-β) * √X := by ring
      _ ≤ √(noiseStability ρ A) := hmain

end B0124
