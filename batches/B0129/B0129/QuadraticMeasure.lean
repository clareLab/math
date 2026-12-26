module

public import B0129.Epigraph
public import B0129.NormalTaylor

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace
open B0070

theorem quadratic_eq_polynomial (ε c y : ℝ) :
    ε * (y ^ 2 - 1) + c =
      (c - ε) + 0 * y + ε * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
  ring

theorem quadratic_sq_eq_polynomial (ε c y : ℝ) :
    (ε * (y ^ 2 - 1) + c) ^ 2 = (c - ε) ^ 2 + 0 * y + 2 * ε * (c - ε) * y ^ 2 + 0 * y ^ 3 +
      ε ^ 2 * y ^ 4 + 0 * y ^ 5 + 0 * y ^ 6 := by
  ring

theorem quadratic_cube_eq_polynomial (ε c y : ℝ) :
    (ε * (y ^ 2 - 1) + c) ^ 3 = (c - ε) ^ 3 + 0 * y + 3 * ε * (c - ε) ^ 2 * y ^ 2 +
      0 * y ^ 3 + 3 * ε ^ 2 * (c - ε) * y ^ 4 + 0 * y ^ 5 + ε ^ 3 * y ^ 6 := by
  ring

theorem integrable_quadratic (ε c : ℝ) :
    Integrable (fun y : ℝ ↦ ε * (y ^ 2 - 1) + c) (gaussianReal 0 1) := by
  rw [funext (quadratic_eq_polynomial ε c)]
  exact integrable_polynomial_gaussianReal _ _ _ _ _ _ _

theorem integrable_quadratic_sq (ε c : ℝ) :
    Integrable (fun y : ℝ ↦ (ε * (y ^ 2 - 1) + c) ^ 2) (gaussianReal 0 1) := by
  rw [funext (quadratic_sq_eq_polynomial ε c)]
  exact integrable_polynomial_gaussianReal _ _ _ _ _ _ _

theorem integrable_abs_quadratic_cube (ε c : ℝ) :
    Integrable (fun y : ℝ ↦ |ε * (y ^ 2 - 1) + c| ^ 3) (gaussianReal 0 1) := by
  have h : Integrable (fun y : ℝ ↦ (ε * (y ^ 2 - 1) + c) ^ 3) (gaussianReal 0 1) := by
    rw [funext (quadratic_cube_eq_polynomial ε c)]
    exact integrable_polynomial_gaussianReal _ _ _ _ _ _ _
  exact h.abs.congr (ae_of_all _ fun y ↦ abs_pow _ 3)

theorem integral_quadratic (ε c : ℝ) :
    ∫ y, (ε * (y ^ 2 - 1) + c) ∂gaussianReal 0 1 = c := by
  rw [funext (quadratic_eq_polynomial ε c), integral_polynomial_gaussianReal]
  ring

theorem integral_quadratic_sq (ε c : ℝ) :
    ∫ y, (ε * (y ^ 2 - 1) + c) ^ 2 ∂gaussianReal 0 1 = 2 * ε ^ 2 + c ^ 2 := by
  rw [funext (quadratic_sq_eq_polynomial ε c), integral_polynomial_gaussianReal]
  ring

theorem abs_quadratic_le {ε c : ℝ} (hε : 0 ≤ ε) (hc : |c| ≤ ε / 32) (y : ℝ) :
    |ε * (y ^ 2 - 1) + c| ≤ ε * (y ^ 2 + 33 / 32) := by
  have h1 : |ε * (y ^ 2 - 1)| ≤ ε * (y ^ 2 + 1) := by
    rw [abs_mul, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg y]
  calc _ ≤ |ε * (y ^ 2 - 1)| + |c| := abs_add_le _ _
    _ ≤ ε * (y ^ 2 + 1) + ε / 32 := add_le_add h1 hc
    _ = _ := by ring

theorem integral_abs_quadratic_cube_le {ε c : ℝ} (hε : 0 ≤ ε) (hc : |c| ≤ ε / 32) :
    ∫ y, |ε * (y ^ 2 - 1) + c| ^ 3 ∂gaussianReal 0 1 ≤ 29 * ε ^ 3 := by
  have e : ∀ y : ℝ, ε ^ 3 * (y ^ 2 + 33 / 32) ^ 3 = ε ^ 3 * (33 / 32) ^ 3 + 0 * y +
      ε ^ 3 * (3 * (33 / 32) ^ 2) * y ^ 2 + 0 * y ^ 3 + ε ^ 3 * (3 * (33 / 32)) * y ^ 4 +
      0 * y ^ 5 + ε ^ 3 * y ^ 6 := fun y ↦ by ring
  have hi : Integrable (fun y : ℝ ↦ ε ^ 3 * (y ^ 2 + 33 / 32) ^ 3) (gaussianReal 0 1) := by
    rw [funext e]
    exact integrable_polynomial_gaussianReal _ _ _ _ _ _ _
  have hv : ∫ y, ε ^ 3 * (y ^ 2 + 33 / 32) ^ 3 ∂gaussianReal 0 1 =
      ε ^ 3 * ((33 / 32) ^ 3 + 3 * (33 / 32) ^ 2 + 9 * (33 / 32) + 15) := by
    rw [funext e, integral_polynomial_gaussianReal]
    ring
  have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
  calc ∫ y, |ε * (y ^ 2 - 1) + c| ^ 3 ∂gaussianReal 0 1
      ≤ ∫ y, ε ^ 3 * (y ^ 2 + 33 / 32) ^ 3 ∂gaussianReal 0 1 := by
        refine integral_mono (integrable_abs_quadratic_cube ε c) hi fun y ↦ ?_
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_quadratic_le hε hc y) 3
        calc _ ≤ (ε * (y ^ 2 + 33 / 32)) ^ 3 := this
          _ = _ := by ring
    _ = _ := hv
    _ ≤ 29 * ε ^ 3 := by nlinarith

theorem integral_pos_of_forall_pos {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1))
    (hpos : ∀ y, 0 < f y) : 0 < ∫ y, f y ∂gaussianReal 0 1 := by
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hpos y).le) hf]
  have : Function.support f = univ :=
    eq_univ_of_forall fun y ↦ Function.mem_support.2 (hpos y).ne'
  rw [this]
  simp

theorem abs_normalCdf_comp_le (z : ℝ) : |normalCdf z| ≤ 1 := by
  rw [abs_of_nonneg (normalCdf_nonneg z)]
  exact normalCdf_le_one z

theorem abs_one_sub_normalCdf_le (z : ℝ) : |1 - normalCdf z| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [normalCdf_nonneg z, normalCdf_le_one z]

theorem integrable_one_sub_normalCdf_comp {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun y ↦ 1 - normalCdf (f y)) (gaussianReal 0 1) :=
  integrable_of_abs_le_one ((measurable_const.sub
    (continuous_normalCdf.measurable.comp hf))).aestronglyMeasurable
    fun _ ↦ abs_one_sub_normalCdf_le _

theorem integrable_normalCdf_sub_comp {f : ℝ → ℝ} (hf : Measurable f) (b : ℝ) :
    Integrable (fun y ↦ normalCdf (f y) - normalCdf b) (gaussianReal 0 1) := by
  refine integrable_of_abs_le_one ((continuous_normalCdf.measurable.comp hf).sub
    measurable_const).aestronglyMeasurable fun y ↦ ?_
  rw [abs_le]
  constructor <;> linarith [normalCdf_nonneg (f y), normalCdf_le_one (f y), normalCdf_nonneg b,
    normalCdf_le_one b]

theorem abs_gaussianMeasure_sub_le (b ε c₁ c₂ : ℝ) :
    |∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₁)) ∂gaussianReal 0 1 -
        ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₂)) ∂gaussianReal 0 1| ≤ |c₁ - c₂| / 2 := by
  rw [← integral_sub (integrable_one_sub_normalCdf_comp (by fun_prop))
    (integrable_one_sub_normalCdf_comp (by fun_prop))]
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := |c₁ - c₂| / 2)
    (f := fun y ↦ (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₁)) -
      (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₂))) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]
      have h := abs_normalCdf_sub_le (b + ε * (y ^ 2 - 1) + c₂) (b + ε * (y ^ 2 - 1) + c₁)
      have e1 : (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₁)) -
          (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₂)) =
          normalCdf (b + ε * (y ^ 2 - 1) + c₂) - normalCdf (b + ε * (y ^ 2 - 1) + c₁) := by ring
      have e2 : b + ε * (y ^ 2 - 1) + c₂ - (b + ε * (y ^ 2 - 1) + c₁) = -(c₁ - c₂) := by ring
      rw [e1]
      rwa [e2, abs_neg] at h)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

theorem continuous_gaussianMeasure (b ε : ℝ) :
    Continuous fun c ↦ ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 := by
  refine Metric.continuous_iff.2 fun c e he ↦ ⟨e, he, fun c' hc' ↦ ?_⟩
  rw [Real.dist_eq] at hc' ⊢
  have := abs_gaussianMeasure_sub_le b ε c' c
  linarith [abs_nonneg (c' - c)]

theorem gaussianMeasure_strictAnti (b ε : ℝ) :
    StrictAnti fun c ↦ ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 := by
  intro c₁ c₂ h12
  have i1 := integrable_one_sub_normalCdf_comp (f := fun y ↦ b + ε * (y ^ 2 - 1) + c₁)
    (by fun_prop)
  have i2 := integrable_one_sub_normalCdf_comp (f := fun y ↦ b + ε * (y ^ 2 - 1) + c₂)
    (by fun_prop)
  have h : 0 < ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₁)) ∂gaussianReal 0 1 -
      ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₂)) ∂gaussianReal 0 1 := by
    rw [← integral_sub i1 i2]
    refine integral_pos_of_forall_pos (i1.sub i2) fun y ↦ ?_
    have := strictMono_normalCdf (show b + ε * (y ^ 2 - 1) + c₁ < b + ε * (y ^ 2 - 1) + c₂ by
      linarith)
    show 0 < (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₁)) -
      (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₂))
    linarith
  show ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₂)) ∂gaussianReal 0 1 <
    ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c₁)) ∂gaussianReal 0 1
  linarith

theorem gaussianMeasure_eq_sub (b ε c : ℝ) :
    ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 =
      1 - normalCdf b -
        ∫ y, (normalCdf (b + ε * (y ^ 2 - 1) + c) - normalCdf b) ∂gaussianReal 0 1 := by
  have iD := integrable_normalCdf_sub_comp (f := fun y ↦ b + ε * (y ^ 2 - 1) + c)
    (by fun_prop) b
  calc ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1
      = ∫ y, ((1 - normalCdf b) - (normalCdf (b + ε * (y ^ 2 - 1) + c) - normalCdf b))
        ∂gaussianReal 0 1 := by
        congr 1
        funext y
        ring
    _ = _ := by
        rw [integral_sub (integrable_const _) iD]
        simp

theorem abs_integral_normalCdf_quadratic_sub_le (b ε c : ℝ) :
    |∫ y, (normalCdf (b + ε * (y ^ 2 - 1) + c) - normalCdf b) ∂gaussianReal 0 1 -
        (phi b * c - b * phi b * (2 * ε ^ 2 + c ^ 2) / 2)| ≤
      phi 0 * ∫ y, |ε * (y ^ 2 - 1) + c| ^ 3 ∂gaussianReal 0 1 := by
  have iD := integrable_normalCdf_sub_comp (f := fun y ↦ b + ε * (y ^ 2 - 1) + c)
    (by fun_prop) b
  have i1 := (integrable_quadratic ε c).const_mul (phi b)
  have i2 := (integrable_quadratic_sq ε c).const_mul (-(b * phi b / 2))
  have iT : Integrable (fun y ↦ phi b * (ε * (y ^ 2 - 1) + c) +
      -(b * phi b / 2) * (ε * (y ^ 2 - 1) + c) ^ 2) (gaussianReal 0 1) := i1.add i2
  have hT : ∫ y, (phi b * (ε * (y ^ 2 - 1) + c) + -(b * phi b / 2) * (ε * (y ^ 2 - 1) + c) ^ 2)
      ∂gaussianReal 0 1 = phi b * c - b * phi b * (2 * ε ^ 2 + c ^ 2) / 2 := by
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_quadratic,
      integral_quadratic_sq]
    ring
  have hpt : ∀ y, |normalCdf (b + ε * (y ^ 2 - 1) + c) - normalCdf b -
      (phi b * (ε * (y ^ 2 - 1) + c) + -(b * phi b / 2) * (ε * (y ^ 2 - 1) + c) ^ 2)| ≤
      phi 0 * |ε * (y ^ 2 - 1) + c| ^ 3 := by
    intro y
    have h := abs_normalCdf_sub_taylor_le b (ε * (y ^ 2 - 1) + c)
    rw [← add_assoc] at h
    have e : normalCdf (b + ε * (y ^ 2 - 1) + c) - normalCdf b -
      (phi b * (ε * (y ^ 2 - 1) + c) + -(b * phi b / 2) * (ε * (y ^ 2 - 1) + c) ^ 2) =
      normalCdf (b + ε * (y ^ 2 - 1) + c) - normalCdf b - phi b * (ε * (y ^ 2 - 1) + c) +
        b * phi b * (ε * (y ^ 2 - 1) + c) ^ 2 / 2 := by ring
    rw [e]
    exact h
  rw [← hT, ← integral_sub iD iT, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (iD.sub iT).abs
    ((integrable_abs_quadratic_cube ε c).const_mul _) fun y ↦ hpt y)

theorem integral_normalCdf_quadratic_sub_sign {b ε : ℝ} (hε : 0 < ε)
    (hε₀ : ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2)) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    0 < σ * ∫ y, (normalCdf (b + ε * (y ^ 2 - 1) + σ * ((1 + |b|) * ε ^ 2)) - normalCdf b)
      ∂gaussianReal 0 1 := by
  set C := 1 + |b| with hCdef
  have hb0 := abs_nonneg b
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  have hσ1 : |σ| = 1 := by
    have h1 : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
    nlinarith [abs_nonneg σ]
  have hE : exp (-b ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg b])
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hεC : ε ≤ 1 / (32 * C ^ 2) :=
    hε₀.trans (div_le_div_of_nonneg_right hE (by positivity))
  have hC2ε : C ^ 2 * ε ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_left hεC (by positivity : (0 : ℝ) ≤ C ^ 2)
    have hCne : C ≠ 0 := hC0.ne'
    rwa [show C ^ 2 * (1 / (32 * C ^ 2)) = 1 / 32 by field_simp] at this
  have hCε : C * ε ≤ 1 / 32 := by
    nlinarith [mul_nonneg (mul_nonneg hC0.le hε.le) (sub_nonneg.2 hC1)]
  set c := σ * (C * ε ^ 2) with hcdef
  have hcabs : |c| = C * ε ^ 2 := by
    rw [hcdef, abs_mul, hσ1, one_mul, abs_of_nonneg (by positivity)]
  have hc32 : |c| ≤ ε / 32 := by rw [hcabs]; nlinarith
  have hX := abs_integral_normalCdf_quadratic_sub_le b ε c
  have h3 := integral_abs_quadratic_cube_le hε.le hc32
  have hφ0 : phi 0 = phi b * exp (b ^ 2 / 2) := by
    rw [phi_eq_mul_exp b 0]
    ring_nf
  have hφb := phi_pos b
  have hφ0ε : phi 0 * ε ≤ phi b / 32 := by
    have e1 : exp (b ^ 2 / 2) * exp (-b ^ 2 / 2) = 1 := by
      rw [← exp_add, show b ^ 2 / 2 + -b ^ 2 / 2 = 0 by ring, exp_zero]
    have k := mul_le_mul_of_nonneg_left hε₀ (by positivity : (0 : ℝ) ≤ phi b * exp (b ^ 2 / 2))
    have k2 : phi b * exp (b ^ 2 / 2) * (exp (-b ^ 2 / 2) / (32 * C ^ 2)) =
        phi b / (32 * C ^ 2) := by
      rw [show phi b * exp (b ^ 2 / 2) * (exp (-b ^ 2 / 2) / (32 * C ^ 2)) =
        phi b * (exp (b ^ 2 / 2) * exp (-b ^ 2 / 2)) / (32 * C ^ 2) by ring, e1, mul_one]
    rw [hφ0]
    calc phi b * exp (b ^ 2 / 2) * ε ≤ phi b / (32 * C ^ 2) := k.trans_eq k2
      _ ≤ phi b / 32 := div_le_div_of_nonneg_left hφb.le (by norm_num) (by nlinarith)
  set X := ∫ y, (normalCdf (b + ε * (y ^ 2 - 1) + c) - normalCdf b) ∂gaussianReal 0 1
  set T₀ := phi b * c - b * phi b * (2 * ε ^ 2 + c ^ 2) / 2 with hT₀def
  have k1 : σ * X ≥ σ * T₀ - phi 0 * (29 * ε ^ 3) := by
    have a1 : -|X - T₀| ≤ σ * (X - T₀) := by
      have := neg_abs_le (σ * (X - T₀))
      rwa [abs_mul, hσ1, one_mul] at this
    have a2 : phi 0 * ∫ y, |ε * (y ^ 2 - 1) + c| ^ 3 ∂gaussianReal 0 1 ≤ phi 0 * (29 * ε ^ 3) :=
      mul_le_mul_of_nonneg_left h3 (phi_pos 0).le
    linarith [show σ * (X - T₀) = σ * X - σ * T₀ by ring]
  have hc2 : c ^ 2 = C ^ 2 * ε ^ 4 := by
    rw [← sq_abs c, hcabs]
    ring
  have hσc : σ * c = C * ε ^ 2 := by
    rw [hcdef, ← mul_assoc, ← sq, hσ, one_mul]
  have k2 : σ * T₀ ≥ phi b * C * ε ^ 2 - |b| * phi b * (2 * ε ^ 2 + C ^ 2 * ε ^ 4) / 2 := by
    have hσb : σ * b ≤ |b| := by
      have := le_abs_self (σ * b)
      rwa [abs_mul, hσ1, one_mul] at this
    have e : σ * T₀ = phi b * (σ * c) - σ * b * phi b * (2 * ε ^ 2 + c ^ 2) / 2 := by
      rw [hT₀def]
      ring
    rw [e, hσc, hc2]
    have : 0 ≤ phi b * (2 * ε ^ 2 + C ^ 2 * ε ^ 4) / 2 := by positivity
    have := mul_le_mul_of_nonneg_right hσb this
    linarith
  have k3 : |b| * phi b * (2 * ε ^ 2 + C ^ 2 * ε ^ 4) / 2 ≤
      |b| * phi b * ε ^ 2 + phi b * ε ^ 2 / 2048 := by
    have hbC2 : |b| * C ^ 2 * ε ^ 2 ≤ 1 / 1024 := by
      have q1 : |b| ≤ C ^ 2 := by nlinarith
      have q2 : (C ^ 2 * ε) ^ 2 ≤ (1 / 32) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hC2ε 2
      have q3 : |b| * C ^ 2 * ε ^ 2 ≤ C ^ 2 * C ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q1 (by positivity))
          (by positivity)
      calc |b| * C ^ 2 * ε ^ 2 ≤ C ^ 2 * C ^ 2 * ε ^ 2 := q3
        _ = (C ^ 2 * ε) ^ 2 := by ring
        _ ≤ (1 / 32) ^ 2 := q2
        _ = 1 / 1024 := by norm_num
    have k7 : |b| * phi b * (C ^ 2 * ε ^ 4) / 2 ≤ phi b * ε ^ 2 / 2048 := by
      have := mul_le_mul_of_nonneg_left hbC2 (by positivity : (0 : ℝ) ≤ phi b * ε ^ 2 / 2)
      calc |b| * phi b * (C ^ 2 * ε ^ 4) / 2 = phi b * ε ^ 2 / 2 * (|b| * C ^ 2 * ε ^ 2) := by
            ring
        _ ≤ phi b * ε ^ 2 / 2 * (1 / 1024) := this
        _ = phi b * ε ^ 2 / 2048 := by ring
    have e : |b| * phi b * (2 * ε ^ 2 + C ^ 2 * ε ^ 4) / 2 =
        |b| * phi b * ε ^ 2 + |b| * phi b * (C ^ 2 * ε ^ 4) / 2 := by ring
    rw [e]
    linarith
  have k4 : phi 0 * (29 * ε ^ 3) ≤ 29 * ε ^ 2 * (phi b / 32) := by
    have := mul_le_mul_of_nonneg_left hφ0ε (by positivity : (0 : ℝ) ≤ 29 * ε ^ 2)
    calc phi 0 * (29 * ε ^ 3) = 29 * ε ^ 2 * (phi 0 * ε) := by ring
      _ ≤ _ := this
  have k6 : phi b * C * ε ^ 2 = phi b * ε ^ 2 + |b| * phi b * ε ^ 2 := by
    rw [hCdef]
    ring
  have k5 : 0 < phi b * ε ^ 2 := by positivity
  linarith

end B0129
