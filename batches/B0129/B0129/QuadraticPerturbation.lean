module

public import B0129.QuadraticLimits

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff Interval
open B0070

theorem tendsto_of_abs_sub_le {F : ℝ → ℝ} {L B ε₁ : ℝ} (h₁ : 0 < ε₁)
    (hF : ∀ ε, 0 < ε → ε ≤ ε₁ → |F ε - L| ≤ B * ε) : Tendsto F (𝓝[>] 0) (𝓝 L) := by
  have hB : Tendsto (fun ε : ℝ ↦ B * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ ↦ B * ε) (𝓝 0) (𝓝 (B * 0)) := tendsto_id.const_mul B
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB
  filter_upwards [Ioo_mem_nhdsGT h₁] with ε hε
  rw [Real.norm_eq_abs]
  exact hF ε hε.1 hε.2.le

theorem div_sub_eq_sub_mul_div {X L e : ℝ} (he : e ≠ 0) : X / e - L = (X - L * e) / e := by
  rw [sub_div, mul_div_assoc, div_self he, mul_one]

theorem quadratic_limit_value {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (b : ℝ) :
    2 * ρ * (1 - ρ) * (phi b * phi ((ρ * b - b) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2)) /
        (4 * phi 1 * phi b) ^ 2 =
      exp 1 * π / 4 * ρ * √(1 - ρ) * exp (ρ * b ^ 2 / (1 + ρ)) / √(1 + ρ) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hD : (1 + ρ) ≠ 0 := by linarith
  have hs : √(1 - ρ ^ 2) = √(1 - ρ) * √(1 + ρ) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    ring
  have hz2 : ((ρ * b - b) / √(1 - ρ ^ 2)) ^ 2 = b ^ 2 * (1 - ρ) / (1 + ρ) := by
    rw [div_pow, Real.sq_sqrt h1.le]
    have : (1 - ρ ^ 2) ≠ 0 := h1.ne'
    field_simp
    ring
  have hφz : phi ((ρ * b - b) / √(1 - ρ ^ 2)) = phi b * exp (ρ * b ^ 2 / (1 + ρ)) := by
    rw [phi_eq_mul_exp b ((ρ * b - b) / √(1 - ρ ^ 2)), hz2]
    congr 2
    field_simp
    ring
  have hπ : 0 < 2 * π := by positivity
  have hφ1 : phi 1 ^ 2 = (exp 1)⁻¹ / (2 * π) := by
    have e : exp (-1 ^ 2 / 2) * exp (-1 ^ 2 / 2) = (exp 1)⁻¹ := by
      rw [← exp_add, ← exp_neg]
      norm_num
    rw [phi, mul_pow, inv_pow, Real.sq_sqrt hπ.le, sq (exp _), e]
    ring
  rw [hφz, hs, mul_pow, mul_pow, hφ1]
  set a := √(1 - ρ) with ha
  set c := √(1 + ρ) with hc
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
  rw [← ha2]
  have hb := (phi_pos b).ne'
  have he := (exp_pos 1).ne'
  have hpi := Real.pi_pos.ne'
  have ha0' := ha0.ne'
  have hc0' := hc0.ne'
  field_simp
  ring

theorem integral_sq_sub_one_gaussianReal : ∫ t, (t ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  rw [integral_sub (integrable_pow_gaussianReal 2) (integrable_const 1), integral_sq_gaussianReal,
    integral_one_gaussianReal]
  ring

theorem integrable_quadratic_mul_comp {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (ε c : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ (ε * (q.1 ^ 2 - 1) + c) *
      (ε * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1) + c))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have i0 : Integrable (fun t : ℝ ↦ t ^ 2 - 1) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 2).sub (integrable_const 1)
  have IA := integrable_sq_sub_one_mul_comp ρ (√(1 - ρ ^ 2))
  have IB : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 - 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := i0.comp_fst _
  have ID : Integrable (fun q : ℝ × ℝ ↦ (ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_prod_add_gaussianReal hρ (F := fun t ↦ t ^ 2 - 1) (by fun_prop) i0
  refine ((((IA.const_mul (ε ^ 2)).add (IB.const_mul (ε * c))).add
    (ID.const_mul (ε * c))).add (integrable_const (c ^ 2))).congr (ae_of_all _ fun q ↦ ?_)
  simp only [Pi.add_apply]
  ring

theorem integral_quadratic_mul_comp {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (ε c : ℝ) :
    ∫ q, (ε * (q.1 ^ 2 - 1) + c) * (ε * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1) + c)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 2 * ρ ^ 2 * ε ^ 2 + c ^ 2 := by
  have i0 : Integrable (fun t : ℝ ↦ t ^ 2 - 1) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 2).sub (integrable_const 1)
  have IA := integrable_sq_sub_one_mul_comp ρ (√(1 - ρ ^ 2))
  have IB : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 - 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := i0.comp_fst _
  have ID : Integrable (fun q : ℝ × ℝ ↦ (ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_prod_add_gaussianReal hρ (F := fun t ↦ t ^ 2 - 1) (by fun_prop) i0
  have J1 : Integrable (fun q : ℝ × ℝ ↦ ε ^ 2 * ((q.1 ^ 2 - 1) *
      ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1)) + ε * c * (q.1 ^ 2 - 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (IA.const_mul (ε ^ 2)).add (IB.const_mul (ε * c))
  have J2 : Integrable (fun q : ℝ × ℝ ↦ ε ^ 2 * ((q.1 ^ 2 - 1) *
      ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1)) + ε * c * (q.1 ^ 2 - 1) +
      ε * c * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := J1.add (ID.const_mul (ε * c))
  have hB0 : ∫ q, (q.1 ^ 2 - 1) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
    have := integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun t : ℝ ↦ t ^ 2 - 1)
    simp only [probReal_univ, one_smul] at this
    rw [this, integral_sq_sub_one_gaussianReal]
  have hD0 : ∫ q, ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 :=
    (integral_prod_add_gaussianReal hρ (F := fun t ↦ t ^ 2 - 1) (by fun_prop)).trans
      integral_sq_sub_one_gaussianReal
  have e : (fun q : ℝ × ℝ ↦ (ε * (q.1 ^ 2 - 1) + c) *
      (ε * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1) + c)) = fun q ↦
      ε ^ 2 * ((q.1 ^ 2 - 1) * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1)) +
        ε * c * (q.1 ^ 2 - 1) + ε * c * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1) + c ^ 2 := by
    funext q
    ring
  rw [e, integral_add J2 (integrable_const _), integral_add J1 (ID.const_mul _),
    integral_add (IA.const_mul _) (IB.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sq_sub_one_mul_comp hρ, hB0, hD0]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
  ring

theorem abs_integral_abs_quadratic_sub_le {ε : ℝ} (hε : 0 ≤ ε) (c : ℝ) :
    |∫ y, |ε * (y ^ 2 - 1) + c| ∂gaussianReal 0 1 - 4 * phi 1 * ε| ≤ |c| := by
  have i0 : Integrable (fun t : ℝ ↦ t ^ 2 - 1) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 2).sub (integrable_const 1)
  have i1 := (integrable_quadratic ε c).abs
  have i2 : Integrable (fun y : ℝ ↦ ε * |y ^ 2 - 1|) (gaussianReal 0 1) := i0.abs.const_mul ε
  have hv : ∫ y, ε * |y ^ 2 - 1| ∂gaussianReal 0 1 = 4 * phi 1 * ε := by
    rw [integral_const_mul, integral_abs_sq_sub_one_gaussianReal]
    ring
  rw [← hv, ← integral_sub i1 i2]
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := |c|)
    (f := fun y ↦ |ε * (y ^ 2 - 1) + c| - ε * |y ^ 2 - 1|) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]
      have h := abs_abs_sub_abs_le_abs_sub (ε * (y ^ 2 - 1) + c) (ε * (y ^ 2 - 1))
      rwa [abs_mul, abs_of_nonneg hε, add_sub_cancel_left] at h)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

theorem quadratic_limits {b ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {c : ℝ → ℝ}
    (hmeasure : ∀ ε, 0 < ε → ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2) →
      ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c ε)) ∂gaussianReal 0 1 = 1 - normalCdf b) :
    let H := halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) b
    let A : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun ε ↦ {x | b + ε * (x 1 ^ 2 - 1) + c ε ≤ x 0}
    let Δ : ℝ → ℝ := fun ε ↦ noiseStability ρ H - noiseStability ρ (A ε)
    let η : ℝ → ℝ := fun ε ↦ ∫ x, (H.indicator 1 x - (A ε).indicator 1 x) *
      ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ[2]
    let d : ℝ → ℝ := fun ε ↦ (γ[2]).real (A ε ∆ H)
    Tendsto (fun ε ↦ Δ ε / η ε) (𝓝[>] 0) (𝓝 (2 * (1 - ρ))) ∧ Tendsto d (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ Δ ε / d ε ^ 2) (𝓝[>] 0)
        (𝓝 (exp 1 * π / 4 * ρ * √(1 - ρ) * exp (ρ * b ^ 2 / (1 + ρ)) / √(1 + ρ))) ∧
      (∀ᶠ ε in 𝓝[>] 0, 0 < η ε) ∧ (∀ᶠ ε in 𝓝[>] 0, 0 < d ε) := by
  intro H A Δ η d
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hρI : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have hρIcc : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1.le⟩
  obtain ⟨ε₀, hε₀def⟩ : ∃ e : ℝ, e = exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2) := ⟨_, rfl⟩
  rw [← hε₀def] at hmeasure
  have hε₀ : 0 < ε₀ := by rw [hε₀def]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = phi b * phi ((ρ * b - b) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2) :=
    ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    exact div_pos (mul_pos (phi_pos b) (phi_pos _)) hs
  obtain ⟨L₁, hL₁⟩ : ∃ L : ℝ, L = (ρ / √(1 - ρ ^ 2)) ^ 2 + ρ / √(1 - ρ ^ 2) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L : ℝ, L = 1 / √(1 - ρ ^ 2) ^ 2 + (1 + |ρ| / √(1 - ρ ^ 2)) /
    √(1 - ρ ^ 2) := ⟨_, rfl⟩
  have hL₁0 : 0 ≤ L₁ := by
    rw [hL₁]
    exact add_nonneg (sq_nonneg _) (div_nonneg hρ0.le hs.le)
  have hL₂0 : 0 ≤ L₂ := by rw [hL₂]; positivity
  have hρK0 : 0 < ρ * K := mul_pos hρ0 hK0
  have hφb := phi_pos b
  have hφbl := phi_le_one b
  have est : ∀ ε, 0 < ε → ε ≤ ε₀ →
      |η ε - ρ * K * ε ^ 2| ≤ (ρ * K * (1 + |b|) ^ 2 / 2 + 29 * L₁) * ε ^ 3 ∧
      |Δ ε - 2 * ρ * (1 - ρ) * K * ε ^ 2| ≤
        (58 * L₁ + ρ * K * (1 + |b|) ^ 2 + 58 * L₂ + K * (1 + |b|) ^ 2) * ε ^ 3 ∧
      |d ε - 4 * phi 1 * phi b * ε| ≤ (2 + (1 + |b|) ^ 2 + (1 + |b|)) * ε ^ 2 := by
    intro ε hε hεε₀
    have hεε₀' : ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2) := hε₀def ▸ hεε₀
    have hm := hmeasure ε hε hεε₀
    have hcb := (existsUnique_shift hε hεε₀').2 (c ε) hm
    have hE : exp (-b ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg b])
    have k1 : ε ≤ 1 / (32 * (1 + |b|) ^ 2) :=
      hεε₀'.trans (div_le_div_of_nonneg_right hE (by positivity))
    have k1' : ε * (32 * (1 + |b|) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 k1
    have hb0 := abs_nonneg b
    have k2 : (1 + |b|) * ε ≤ 1 / 32 := by
      nlinarith [mul_nonneg hb0 (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + |b|) hε.le)]
    have hε1 : ε ≤ 1 := by nlinarith [mul_nonneg hb0 hε.le, mul_nonneg (sq_nonneg |b|) hε.le]
    have hc32 : |c ε| ≤ ε / 32 := by nlinarith [mul_le_mul_of_nonneg_right k2 hε.le]
    have hcc2 : c ε ^ 2 ≤ (1 + |b|) ^ 2 * ε ^ 3 := by
      have q1 : c ε ^ 2 ≤ ((1 + |b|) * ε ^ 2) ^ 2 := by
        rw [← sq_abs (c ε)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcb.le 2
      have q2 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
      calc c ε ^ 2 ≤ ((1 + |b|) * ε ^ 2) ^ 2 := q1
        _ = (1 + |b|) ^ 2 * ε ^ 4 := by ring
        _ ≤ (1 + |b|) ^ 2 * ε ^ 3 := mul_le_mul_of_nonneg_left q2 (by positivity)
    have hε32 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    have hh : Continuous fun y : ℝ ↦ ε * (y ^ 2 - 1) + c ε := by fun_prop
    have eA : A ε = {x : EuclideanSpace ℝ (Fin 2) | b + (ε * (x 1 ^ 2 - 1) + c ε) ≤ x 0} :=
      Set.ext fun x ↦ by
        show b + ε * (x 1 ^ 2 - 1) + c ε ≤ x 0 ↔ b + (ε * (x 1 ^ 2 - 1) + c ε) ≤ x 0
        rw [add_assoc]
    have hm0 : ∫ y, (normalCdf (b + (ε * (y ^ 2 - 1) + c ε)) - normalCdf b)
        ∂gaussianReal 0 1 = 0 := by
      have h0 : ∫ y, (normalCdf (b + ε * (y ^ 2 - 1) + c ε) - normalCdf b)
          ∂gaussianReal 0 1 = 0 := by linarith [gaussianMeasure_eq_sub b ε (c ε)]
      simpa only [add_assoc] using h0
    have hηe : η ε = ∫ y, (∫ t in b..b + (ε * (y ^ 2 - 1) + c ε),
        normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t) ∂gaussianReal 0 1 := by
      show ∫ x, (H.indicator 1 x - (A ε).indicator 1 x) *
        ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ[2] = _
      rw [eA]
      exact integral_halfSpace_sub_epigraph_mul (p := fun y ↦ b + (ε * (y ^ 2 - 1) + c ε))
        (by fun_prop) b hρI
    have hΔe : Δ ε = 2 * ∫ y, (∫ t in b..b + (ε * (y ^ 2 - 1) + c ε),
        normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) * phi t) ∂gaussianReal 0 1 -
        ∫ q, (∫ t in b..b + (ε * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1) + c ε),
          (normalCdf ((ρ * t - b) / √(1 - ρ ^ 2)) -
            normalCdf ((ρ * t - (b + (ε * (q.1 ^ 2 - 1) + c ε))) / √(1 - ρ ^ 2))) * phi t)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
      show noiseStability ρ H - noiseStability ρ (A ε) = _
      rw [eA]
      exact deficit_epigraph_eq hρI b hh (integrable_abs_quadratic_cube ε (c ε))
    have hde : d ε = ∫ y, |normalCdf (b + (ε * (y ^ 2 - 1) + c ε)) - normalCdf b|
        ∂gaussianReal 0 1 := by
      show (γ[2]).real (A ε ∆ H) = _
      rw [eA]
      exact stdGaussian_real_symmDiff_epigraph (p := fun y ↦ b + (ε * (y ^ 2 - 1) + c ε))
        (by fun_prop) b
    have E2 := integral_quadratic_sq ε (c ε)
    have E3 := integral_abs_quadratic_cube_le hε.le hc32
    have E3' : 0 ≤ ∫ y, |ε * (y ^ 2 - 1) + c ε| ^ 3 ∂gaussianReal 0 1 :=
      integral_nonneg fun y ↦ pow_nonneg (abs_nonneg _) 3
    have bη := abs_linear_term_sub_le hs hρ0.le hh (integrable_quadratic_sq ε (c ε))
      (integrable_abs_quadratic_cube ε (c ε)) hm0
    rw [E2, show ρ / √(1 - ρ ^ 2) * phi ((ρ * b - b) / √(1 - ρ ^ 2)) * phi b = ρ * K by
      rw [hK]; ring, ← hL₁] at bη
    have hcube : Continuous fun y : ℝ ↦ |ε * (y ^ 2 - 1) + c ε| ^ 3 :=
      (continuous_abs.comp hh).pow 3
    have i₂ := integrable_prod_add_gaussianReal hρIcc
      (F := fun y : ℝ ↦ |ε * (y ^ 2 - 1) + c ε| ^ 3) hcube.measurable
      (integrable_abs_quadratic_cube ε (c ε))
    have bχ := abs_bilinear_term_sub_le hs (ρ := ρ) (b := b)
      (h₁ := fun q : ℝ × ℝ ↦ ε * (q.1 ^ 2 - 1) + c ε)
      (h₂ := fun q : ℝ × ℝ ↦ ε * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1) + c ε)
      (by fun_prop) (by fun_prop) ((integrable_abs_quadratic_cube ε (c ε)).comp_fst _) i₂
      (integrable_quadratic_mul_comp hρIcc ε (c ε))
    have I1 : ∫ q, |ε * (q.1 ^ 2 - 1) + c ε| ^ 3 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        ∫ y, |ε * (y ^ 2 - 1) + c ε| ^ 3 ∂gaussianReal 0 1 := by
      have := integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun y : ℝ ↦ |ε * (y ^ 2 - 1) + c ε| ^ 3)
      simpa using this
    have I2 : ∫ q, |ε * ((ρ * q.1 + √(1 - ρ ^ 2) * q.2) ^ 2 - 1) + c ε| ^ 3
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
        ∫ y, |ε * (y ^ 2 - 1) + c ε| ^ 3 ∂gaussianReal 0 1 :=
      integral_prod_add_gaussianReal hρIcc (F := fun y : ℝ ↦ |ε * (y ^ 2 - 1) + c ε| ^ 3)
        hcube.measurable
    rw [I1, I2, integral_quadratic_mul_comp hρIcc ε (c ε), ← hK, ← hL₂] at bχ
    have bd := abs_symmDiff_sub_le b hh (integrable_quadratic_sq ε (c ε))
      (integrable_quadratic ε (c ε)).abs
    rw [E2] at bd
    have bh := abs_integral_abs_quadratic_sub_le hε.le (c ε)
    set I3 := ∫ y, |ε * (y ^ 2 - 1) + c ε| ^ 3 ∂gaussianReal 0 1
    have p1 : L₁ * I3 ≤ L₁ * (29 * ε ^ 3) := mul_le_mul_of_nonneg_left E3 hL₁0
    have p2 : L₂ * (I3 + I3) ≤ L₂ * (58 * ε ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hL₂0
    have p3 : ρ * K * c ε ^ 2 ≤ ρ * K * ((1 + |b|) ^ 2 * ε ^ 3) :=
      mul_le_mul_of_nonneg_left hcc2 hρK0.le
    have p4 : K * c ε ^ 2 ≤ K * ((1 + |b|) ^ 2 * ε ^ 3) :=
      mul_le_mul_of_nonneg_left hcc2 hK0.le
    have p5 : 0 ≤ ρ * K * c ε ^ 2 := mul_nonneg hρK0.le (sq_nonneg _)
    have p6 : 0 ≤ K * c ε ^ 2 := mul_nonneg hK0.le (sq_nonneg _)
    have p7 : 0 ≤ L₁ * I3 := mul_nonneg hL₁0 E3'
    have p8 : 0 ≤ L₂ * (I3 + I3) := mul_nonneg hL₂0 (by linarith)
    obtain ⟨bη1, bη2⟩ := abs_le.1 bη
    obtain ⟨bχ1, bχ2⟩ := abs_le.1 bχ
    obtain ⟨bd1, bd2⟩ := abs_le.1 bd
    obtain ⟨bh1, bh2⟩ := abs_le.1 bh
    refine ⟨?_, ?_, ?_⟩
    · rw [hηe, abs_le]
      constructor <;> linarith
    · rw [hΔe, abs_le]
      constructor <;> linarith
    · rw [hde, abs_le]
      have q1 : phi b * (∫ y, |ε * (y ^ 2 - 1) + c ε| ∂gaussianReal 0 1 - 4 * phi 1 * ε) ≤
          |c ε| := by
        calc _ ≤ phi b * |c ε| := mul_le_mul_of_nonneg_left bh2 hφb.le
          _ ≤ 1 * |c ε| := mul_le_mul_of_nonneg_right hφbl (abs_nonneg _)
          _ = |c ε| := one_mul _
      have q2 : -|c ε| ≤
          phi b * (∫ y, |ε * (y ^ 2 - 1) + c ε| ∂gaussianReal 0 1 - 4 * phi 1 * ε) := by
        have := mul_le_mul_of_nonneg_left bh1 hφb.le
        have : phi b * |c ε| ≤ |c ε| := by
          calc _ ≤ 1 * |c ε| := mul_le_mul_of_nonneg_right hφbl (abs_nonneg _)
            _ = |c ε| := one_mul _
        linarith
      have q3 : |c ε| ≤ (1 + |b|) * ε ^ 2 := hcb.le
      have q4 : (1 + |b|) ^ 2 * ε ^ 3 ≤ (1 + |b|) ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hε32 (by positivity)
      constructor <;> linarith
  have hηn : Tendsto (fun ε ↦ η ε / ε ^ 2) (𝓝[>] 0) (𝓝 (ρ * K)) := by
    refine tendsto_of_abs_sub_le (B := ρ * K * (1 + |b|) ^ 2 / 2 + 29 * L₁) hε₀
      fun ε hε h ↦ ?_
    have h1 := (est ε hε h).1
    have hε2 : 0 < ε ^ 2 := pow_pos hε 2
    rw [div_sub_eq_sub_mul_div hε2.ne', abs_div, abs_of_pos hε2,
      div_le_iff₀ hε2]
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hΔn : Tendsto (fun ε ↦ Δ ε / ε ^ 2) (𝓝[>] 0) (𝓝 (2 * ρ * (1 - ρ) * K)) := by
    refine tendsto_of_abs_sub_le
      (B := 58 * L₁ + ρ * K * (1 + |b|) ^ 2 + 58 * L₂ + K * (1 + |b|) ^ 2) hε₀
      fun ε hε h ↦ ?_
    have h1 := (est ε hε h).2.1
    have hε2 : 0 < ε ^ 2 := pow_pos hε 2
    rw [div_sub_eq_sub_mul_div hε2.ne', abs_div, abs_of_pos hε2,
      div_le_iff₀ hε2]
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hdn : Tendsto (fun ε ↦ d ε / ε) (𝓝[>] 0) (𝓝 (4 * phi 1 * phi b)) := by
    refine tendsto_of_abs_sub_le (B := 2 + (1 + |b|) ^ 2 + (1 + |b|)) hε₀ fun ε hε h ↦ ?_
    have h1 := (est ε hε h).2.2
    rw [div_sub_eq_sub_mul_div hε.ne', abs_div, abs_of_pos hε,
      div_le_iff₀ hε]
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hL3 : 0 < 4 * phi 1 * phi b := mul_pos (mul_pos (by norm_num) (phi_pos 1)) (phi_pos b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hΔn.div hηn hρK0.ne'
    rw [show 2 * ρ * (1 - ρ) * K / (ρ * K) = 2 * (1 - ρ) by
      rw [show 2 * ρ * (1 - ρ) * K = 2 * (1 - ρ) * (ρ * K) by ring, mul_div_assoc,
        div_self hρK0.ne', mul_one] ] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 (mem_Ioi.1 hε).ne') _ _
  · have h := ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul hdn
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have : ε ≠ 0 := (mem_Ioi.1 hε).ne'
    simp only [id]
    field_simp
  · have h := hΔn.div (hdn.pow 2) (pow_ne_zero 2 hL3.ne')
    rw [hK, quadratic_limit_value hρ0 hρ1 b] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    show Δ ε / ε ^ 2 / (d ε / ε) ^ 2 = Δ ε / d ε ^ 2
    rw [div_pow]
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 (mem_Ioi.1 hε).ne') _ _
  · filter_upwards [hηn (Ioi_mem_nhds hρK0), self_mem_nhdsWithin] with ε h1 h2
    exact (div_pos_iff_of_pos_right (pow_pos (mem_Ioi.1 h2) 2)).1 h1
  · filter_upwards [hdn (Ioi_mem_nhds hL3), self_mem_nhdsWithin] with ε h1 h2
    exact (div_pos_iff_of_pos_right (mem_Ioi.1 h2)).1 h1

theorem quadratic_perturbation_limits : Statements.QuadraticPerturbationLimits := by
  unfold Statements.QuadraticPerturbationLimits
  intro γ e₁ A ε₀ Δ η d Λ adm
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hH : ∀ b, γ.real (halfSpace e₁ b) = 1 - normalCdf b :=
    fun b ↦ stdGaussian_real_halfSpace he₁ b
  have hA : ∀ b ε c, γ.real (A b ε c) =
      ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 :=
    fun b ε c ↦ stdGaussian_real_epigraph (p := fun y ↦ b + ε * (y ^ 2 - 1) + c) (by fun_prop)
  have hmeas : ∀ b ε c, MeasurableSet (A b ε c) :=
    fun b ε c ↦ measurableSet_epigraph (p := fun y ↦ b + ε * (y ^ 2 - 1) + c) (by fun_prop)
  refine ⟨fun b ε hε hε₀ ↦ ?_, fun b c hc ↦ ?_, fun b ρ hρ0 hρ1 ↦ ?_⟩
  · simp only [hA, hH]
    exact (existsUnique_shift hε hε₀).1
  · have hc' : ∀ ε, 0 < ε → ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2) →
        ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c ε)) ∂gaussianReal 0 1 = 1 - normalCdf b :=
      fun ε hε h ↦ by
        have := hc ε hε h
        rwa [hA, hH] at this
    refine ⟨fun ε hε h ↦ ⟨(existsUnique_shift hε h).2 _ (hc' ε hε h),
      setIntegral_quadratic_epigraph b ε (c ε)⟩, fun ρ hρ0 hρ1 ↦ ?_⟩
    obtain ⟨L1, L2, L3, -, -⟩ := quadratic_limits hρ0 hρ1 hc'
    exact ⟨L1, L2, L3⟩
  · have hex : ∀ ε : ℝ, ∃ c : ℝ, 0 < ε → ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2) →
        ∫ y, (1 - normalCdf (b + ε * (y ^ 2 - 1) + c)) ∂gaussianReal 0 1 =
          1 - normalCdf b := by
      intro ε
      by_cases h : 0 < ε ∧ ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2)
      · obtain ⟨c, hc, -⟩ := (existsUnique_shift h.1 h.2).1
        exact ⟨c, fun _ _ ↦ hc⟩
      · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
    choose c hc using hex
    have L := quadratic_limits hρ0 hρ1 hc
    have L1 : Tendsto (fun ε ↦ Δ b ρ (A b ε (c ε)) / η b ρ (A b ε (c ε))) (𝓝[>] 0)
        (𝓝 (2 * (1 - ρ))) := L.1
    have L2 : Tendsto (fun ε ↦ d b (A b ε (c ε))) (𝓝[>] 0) (𝓝 0) := L.2.1
    have L3 : Tendsto (fun ε ↦ Δ b ρ (A b ε (c ε)) / d b (A b ε (c ε)) ^ 2) (𝓝[>] 0)
        (𝓝 (Λ b ρ)) := L.2.2.1
    have Lη : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < η b ρ (A b ε (c ε)) := L.2.2.2.1
    have Ld : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < d b (A b ε (c ε)) := L.2.2.2.2
    have hε₀ : 0 < exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2) := by positivity
    have ev0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact ⟨hε.1, hε.2.le⟩
    have hadm : ∀ ε, 0 < ε → ε ≤ exp (-b ^ 2 / 2) / (32 * (1 + |b|) ^ 2) →
        adm b (A b ε (c ε)) := by
      intro ε hε h
      obtain ⟨τ, hτ, hτe⟩ := setIntegral_quadratic_epigraph b ε (c ε)
      show MeasurableSet (A b ε (c ε)) ∧ γ.real (A b ε (c ε)) = γ.real (halfSpace e₁ b) ∧
        ∃ τ : ℝ, 0 ≤ τ ∧ ∫ x in A b ε (c ε), x ∂γ = τ • e₁
      refine ⟨hmeas b ε (c ε), ?_, τ, hτ.le, hτe⟩
      rw [hA, hH]
      exact hc ε hε h
    refine ⟨fun κ hκ ↦ ?_, fun κ hκ ↦ ?_, fun p κ hp hκ ↦ ?_⟩
    · obtain ⟨ε, ⟨hε, h⟩, h1, h2⟩ :=
        (ev0.and ((L1.eventually (Iio_mem_nhds hκ)).and Lη)).exists
      exact ⟨A b ε (c ε), hadm ε hε h, h2, (div_lt_iff₀ h2).1 h1⟩
    · obtain ⟨ε, ⟨hε, h⟩, h1, h2⟩ :=
        (ev0.and ((L3.eventually (Iio_mem_nhds hκ)).and Ld)).exists
      exact ⟨A b ε (c ε), hadm ε hε h, h2, (div_lt_iff₀ (pow_pos h2 2)).1 h1⟩
    · have hq : 0 < 2 - p := by linarith
      have hr : Tendsto (fun ε ↦ d b (A b ε (c ε)) ^ (2 - p)) (𝓝[>] 0) (𝓝 0) := by
        have := ((Real.continuousAt_rpow_const 0 (2 - p) (Or.inr hq.le)).tendsto).comp L2
        rwa [Real.zero_rpow hq.ne'] at this
      have h4 := L3.mul hr
      rw [mul_zero] at h4
      have h5 : Tendsto (fun ε ↦ Δ b ρ (A b ε (c ε)) / d b (A b ε (c ε)) ^ p) (𝓝[>] 0)
          (𝓝 0) := by
        refine h4.congr' ?_
        filter_upwards [Ld] with ε hd
        show Δ b ρ (A b ε (c ε)) / d b (A b ε (c ε)) ^ 2 * d b (A b ε (c ε)) ^ (2 - p) =
          Δ b ρ (A b ε (c ε)) / d b (A b ε (c ε)) ^ p
        rw [Real.rpow_sub hd, Real.rpow_two, div_mul_div_comm,
          mul_comm (d b (A b ε (c ε)) ^ 2) (d b (A b ε (c ε)) ^ p),
          mul_div_mul_right _ _ (pow_ne_zero 2 hd.ne')]
      obtain ⟨ε, ⟨hε, h⟩, h1, h2⟩ :=
        (ev0.and ((h5.eventually (Iio_mem_nhds hκ)).and Ld)).exists
      exact ⟨A b ε (c ε), hadm ε hε h, h2, (div_lt_iff₀ (Real.rpow_pos_of_pos h2 p)).1 h1⟩

end B0129
