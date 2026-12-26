module

public import B0130.Monotonicity
public import B0070.Robust.Complement
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace symmDiff
open B0070

variable {n : ℕ}

theorem phi_mul_min_le_abs_normalCdf_sub {b z₀ : ℝ} (hz₀ : |z₀| ≤ b) (z : ℝ) :
    phi (b + 1) * min |z - z₀| 1 ≤ |normalCdf z - normalCdf z₀| := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hz₀
  have hD : ∀ x ∈ Icc (z₀ - 1) (z₀ + 1), ∀ y ∈ Icc (z₀ - 1) (z₀ + 1), x ≤ y →
      phi (b + 1) * (y - x) ≤ normalCdf y - normalCdf x := by
    refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv continuous_normalCdf.continuousOn
      (fun t _ ↦ (hasDerivAt_normalCdf t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_normalCdf t).deriv]
    refine phi_le_phi_of_abs_le ?_
    have h := abs_le.1 hz₀
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ b + 1), abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hz : z₀ ∈ Icc (z₀ - 1) (z₀ + 1) := ⟨by linarith, by linarith⟩
  have hk := (phi_pos (b + 1)).le
  have hmono := strictMono_normalCdf.monotone
  rcases le_total z₀ z with h1 | h1
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (hmono h1))]
    rcases le_total z (z₀ + 1) with h2 | h2
    · have h3 := hD z₀ hz z ⟨by linarith, h2⟩ h1
      have h4 : min (z - z₀) 1 ≤ z - z₀ := min_le_left _ _
      nlinarith
    · have h3 := hD z₀ hz (z₀ + 1) ⟨by linarith, le_rfl⟩ (by linarith)
      have h4 := hmono h2
      have h5 : min (z - z₀) 1 ≤ 1 := min_le_right _ _
      nlinarith
  · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 (hmono h1))]
    rcases le_total (z₀ - 1) z with h2 | h2
    · have h3 := hD z ⟨h2, by linarith⟩ z₀ hz h1
      have h4 : min (-(z - z₀)) 1 ≤ -(z - z₀) := min_le_left _ _
      nlinarith
    · have h3 := hD (z₀ - 1) ⟨le_rfl, by linarith⟩ z₀ hz (by linarith)
      have h4 := hmono h2
      have h5 : min (-(z - z₀)) 1 ≤ 1 := min_le_right _ _
      nlinarith

theorem phi_mul_min_le_abs_normalCdf_affine_sub {b r : ℝ} (hb : 0 ≤ b) (hr0 : 0 < r)
    (hr1 : r < 1) (θ : ℝ) :
    phi (b + 1) * min (r * |θ - b|) 1 ≤
      |normalCdf ((r * θ - b) / √(1 - r ^ 2)) - normalCdf ((r * b - b) / √(1 - r ^ 2))| := by
  have hs0 : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hs1 : √(1 - r ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hz₀ : |(r * b - b) / √(1 - r ^ 2)| ≤ b := by
    have h1r : 1 - r ≤ √(1 - r ^ 2) := by
      calc 1 - r = √((1 - r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0, abs_of_nonpos (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1r hb]
  refine le_trans ?_ (phi_mul_min_le_abs_normalCdf_sub hz₀ _)
  refine mul_le_mul_of_nonneg_left (min_le_min ?_ le_rfl) (phi_pos _).le
  rw [show (r * θ - b) / √(1 - r ^ 2) - (r * b - b) / √(1 - r ^ 2) =
      r * (θ - b) / √(1 - r ^ 2) by ring, abs_div, abs_mul, abs_of_pos hr0, abs_of_pos hs0,
    le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_left hs1 (mul_nonneg hr0.le (abs_nonneg (θ - b)))]

theorem linearGrowth_abs_indicator_sub_mul_min (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : MeasurableSet A) (u : EuclideanSpace ℝ (Fin n)) (b : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LinearGrowth (fun x ↦ |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| * min |⟪u, x⟫ - b| R) := by
  have hfl := linearGrowth_abs_indicator_sub A (halfSpace u b) hA (measurableSet_halfSpace u b)
  refine linearGrowth_of_abs_le (hfl.1.mul (by fun_prop)) (C := R) fun x ↦ ?_
  have h1 := abs_indicator_sub_indicator_le A (halfSpace u b) x
  have h2 : min |⟪u, x⟫ - b| R ≤ R := min_le_right _ _
  have h3 : 0 ≤ min |⟪u, x⟫ - b| R := le_min (abs_nonneg _) hR
  rw [abs_mul, abs_abs, abs_of_nonneg h3]
  nlinarith [abs_nonneg ((halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
    A.indicator 1 x)]

theorem integral_mul_ornsteinUhlenbeck_ge {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {R : ℝ} (hR : 0 < R) :
    phi (b + 1) * min r R⁻¹ * ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| *
        min |⟪u, x⟫ - b| R ∂γ[n] ≤
      ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x ∂γ[n] := by
  have hH := measurableSet_halfSpace u b
  rw [integral_indicator_sub_mul_ornsteinUhlenbeck hA hu hb hr0.le hr1, ← integral_const_mul]
  have hfl := linearGrowth_abs_indicator_sub A (halfSpace u b) hA hH
  have hml := linearGrowth_abs_indicator_sub_mul_min A hA u b hR.le
  refine integral_mono (hml.integrable.const_mul _)
    (hfl.integrable_mul (linearGrowth_abs_normalCdf_affine_sub u r b _)) fun x ↦ ?_
  beta_reduce
  have h := phi_mul_min_le_abs_normalCdf_affine_sub hb0 hr0 hr1 ⟪u, x⟫
  have hw := abs_nonneg (⟪u, x⟫ - b)
  have hm : min r R⁻¹ * min |⟪u, x⟫ - b| R ≤ min (r * |⟪u, x⟫ - b|) 1 := by
    refine le_min ?_ ?_
    · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hw hR.le) hr0.le
    · calc min r R⁻¹ * min |⟪u, x⟫ - b| R ≤ R⁻¹ * R :=
          mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hw hR.le) (inv_nonneg.2 hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
  have ha : 0 ≤ |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| := abs_nonneg _
  have hp := (phi_pos (b + 1)).le
  calc phi (b + 1) * min r R⁻¹ * (|(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        A.indicator 1 x| * min |⟪u, x⟫ - b| R)
      = |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x| *
          (phi (b + 1) * (min r R⁻¹ * min |⟪u, x⟫ - b| R)) := by ring
    _ ≤ |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x| *
          (phi (b + 1) * min (r * |⟪u, x⟫ - b|) 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hp) ha
    _ ≤ _ := mul_le_mul_of_nonneg_left h ha

theorem integral_abs_indicator_sub_mul_abs_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b R : ℝ}
    (hb0 : 0 ≤ b) (hbR : b ≤ R) :
    ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| * |⟪u, x⟫ - b| ∂γ[n] ≤
      ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| * min |⟪u, x⟫ - b| R ∂γ[n] +
        2 * phi (R - b) := by
  have hH := measurableSet_halfSpace u b
  have hR : 0 ≤ R := hb0.trans hbR
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hfl := linearGrowth_abs_indicator_sub A (halfSpace u b) hA hH
  have hml := linearGrowth_abs_indicator_sub_mul_min A hA u b hR
  set c := R - b with hc
  have hc0 : 0 ≤ c := by linarith
  have hp1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ max (⟪u, x⟫ - c) 0) (γ[n]) :=
    ((integrable_inner_stdGaussian u).sub (integrable_const c)).pos_part
  have hp2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ max (⟪-u, x⟫ - c) 0) (γ[n]) :=
    ((integrable_inner_stdGaussian (-u)).sub (integrable_const c)).pos_part
  have hp12 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      max (⟪u, x⟫ - c) 0 + max (⟪-u, x⟫ - c) 0) (γ[n]) := hp1.add hp2
  have e1 := integral_posPart_inner_stdGaussian hu c
  have e2 := integral_posPart_inner_stdGaussian hu' c
  have hΦ := normalCdf_le_one c
  calc ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| * |⟪u, x⟫ - b| ∂γ[n]
      ≤ ∫ x, (|(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
          A.indicator 1 x| * min |⟪u, x⟫ - b| R +
          (max (⟪u, x⟫ - c) 0 + max (⟪-u, x⟫ - c) 0)) ∂γ[n] := by
        refine integral_mono (hfl.integrable_mul (linearGrowth_abs_inner_sub u b))
          (hml.integrable.add hp12) fun x ↦ ?_
        beta_reduce
        have ha0 := abs_nonneg ((halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
          A.indicator 1 x)
        have ha1 := abs_indicator_sub_indicator_le A (halfSpace u b) x
        have hS0 : 0 ≤ max (⟪u, x⟫ - c) 0 + max (⟪-u, x⟫ - c) 0 :=
          add_nonneg (le_max_right _ _) (le_max_right _ _)
        have hw : |⟪u, x⟫ - b| ≤ R + (max (⟪u, x⟫ - c) 0 + max (⟪-u, x⟫ - c) 0) := by
          rw [inner_neg_left, abs_le]
          constructor
          · have := le_max_left (-⟪u, x⟫ - c) 0
            have := le_max_right (⟪u, x⟫ - c) 0
            linarith
          · have := le_max_left (⟪u, x⟫ - c) 0
            have := le_max_right (-⟪u, x⟫ - c) 0
            linarith
        rcases le_total |⟪u, x⟫ - b| R with h | h
        · rw [min_eq_left h]
          linarith
        · rw [min_eq_right h]
          nlinarith [mul_le_mul_of_nonneg_left hw ha0, mul_le_mul_of_nonneg_right ha1 hS0]
    _ = ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| * min |⟪u, x⟫ - b| R ∂γ[n] +
          ((phi c - c * (1 - normalCdf c)) + (phi c - c * (1 - normalCdf c))) := by
        rw [integral_add hml.integrable hp12, integral_add hp1 hp2, e1, e2]
    _ ≤ _ := by nlinarith [mul_nonneg hc0 (sub_nonneg.2 hΦ)]

set_option maxHeartbeats 1000000 in
theorem deficit_ge_of_small {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hAx : ∫ x in A, x ∂γ[n] = τ • u) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) (hε : 0 < phi b ^ 2 - τ ^ 2)
    {r : ℝ} (hr : 0 < r) (hrs : r ≤ (2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) :
    exp (-b - 1 / 2) / (16 * (1 + b)) *
        min r (√(log (exp 1 / (phi b ^ 2 - τ ^ 2))))⁻¹ * (phi b ^ 2 - τ ^ 2) ≤
      noiseStability r (halfSpace u b) - noiseStability r A := by
  set ε := phi b ^ 2 - τ ^ 2 with hεdef
  set ℓ := log (exp 1 / ε) with hℓdef
  have hr1 : r < 1 := by
    have : (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹ ≤ (2 ^ 12)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by nlinarith)) (by positivity)
    linarith
  have hL := integral_abs_indicator_sub_mul_abs hA hu hAx hb
  have hL0 : 0 ≤ phi b - τ := by
    rw [← hL]
    exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hφb := phi_pos b
  have hφb0 : phi b ≤ phi 0 := phi_le b
  have hφ0 := phi_zero_le_half
  have hφ0p := phi_pos 0
  have hεL : ε ≤ 2 * phi b * (phi b - τ) := by nlinarith
  have hε1 : ε ≤ 1 / 4 := by nlinarith
  have hℓ1 : 1 ≤ ℓ := by
    have : exp 1 ≤ exp 1 / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [exp_pos 1]
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ ℓ := log_le_log (exp_pos 1) this
  have hsℓ : 1 ≤ √ℓ := Real.one_le_sqrt.2 hℓ1
  set R := b + √(2 * ℓ) with hRdef
  have hs2 : 0 < √(2 * ℓ) := Real.sqrt_pos.2 (by linarith)
  have hR : 0 < R := by linarith
  have hφR : phi (R - b) = phi 0 * (ε / exp 1) := by
    rw [show R - b = √(2 * ℓ) by ring, phi_eq_mul_exp 0, Real.sq_sqrt (by linarith)]
    congr 1
    rw [show ((0 : ℝ) ^ 2 - 2 * ℓ) / 2 = -ℓ by ring, exp_neg, hℓdef,
      exp_log (div_pos (exp_pos 1) hε), inv_div]
  have htail := integral_abs_indicator_sub_mul_abs_le hA hu hb0 (by linarith : b ≤ R)
  rw [hL, hφR] at htail
  have he2 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  set P := ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| * min |⟪u, x⟫ - b| R ∂γ[n]
  have hP : (phi b - τ) / 2 ≤ P := by
    have h1 : ε / exp 1 ≤ ε / 2 := div_le_div_of_nonneg_left hε.le (by norm_num) he2
    have h2 : 2 * (phi 0 * (ε / exp 1)) ≤ phi 0 * ε := by nlinarith
    have h4 : phi 0 * phi b ≤ 1 / 4 := by nlinarith
    have h3 : phi 0 * ε ≤ (phi b - τ) / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hεL hφ0p.le, mul_le_mul_of_nonneg_right h4 hL0]
    linarith
  have hRle : R ≤ 2 * (1 + b) * √ℓ := by
    have hsq2 : √2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h1 : √(2 * ℓ) ≤ 2 * √ℓ := by
      rw [Real.sqrt_mul (by norm_num)]
      nlinarith [Real.sqrt_nonneg ℓ]
    nlinarith [mul_le_mul_of_nonneg_left hsℓ hb0]
  set x := (√ℓ)⁻¹ with hxdef
  have hx0 : 0 ≤ x := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hB : 1 ≤ 2 * (1 + b) := by linarith
  have hq : min r x / (2 * (1 + b)) ≤ min r R⁻¹ := by
    refine le_min ?_ ?_
    · calc min r x / (2 * (1 + b)) ≤ r / (2 * (1 + b)) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ r := div_le_self hr.le hB
    · calc min r x / (2 * (1 + b)) ≤ x / (2 * (1 + b)) :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = (2 * (1 + b) * √ℓ)⁻¹ := by
          rw [hxdef, div_eq_mul_inv, ← mul_inv]
          congr 1
          ring
        _ ≤ R⁻¹ := inv_anti₀ hR hRle
  have hη := integral_mul_ornsteinUhlenbeck_ge hA hu hb0 hb hr hr1 hR
  have h10 := (noiseStability_sub_ge_of_small hA hu hτ hAx hb0 hb hr hrs).1
  have hφ1 : phi (b + 1) = phi b * exp (-b - 1 / 2) := by
    rw [phi_eq_mul_exp b (b + 1)]
    congr 1
    ring_nf
  set m := min r x with hmdef
  have hm0 : 0 ≤ m := le_min hr.le hx0
  have hE := exp_pos (-b - 1 / 2)
  have hq0 : 0 ≤ min r R⁻¹ := le_min hr.le (inv_nonneg.2 hR.le)
  have k1 : phi (b + 1) * (m / (2 * (1 + b))) * ((phi b - τ) / 2) ≤
      phi (b + 1) * min r R⁻¹ * P :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (phi_pos _).le) hP (by linarith)
      (mul_nonneg (phi_pos _).le hq0)
  have k2 : exp (-b - 1 / 2) / (16 * (1 + b)) * m * ε ≤
      phi (b + 1) * (m / (2 * (1 + b))) * ((phi b - τ) / 2) / 2 := by
    rw [hφ1]
    have hB1 : 1 + b ≠ 0 := (by linarith : (0 : ℝ) < 1 + b).ne'
    have e1 : exp (-b - 1 / 2) / (16 * (1 + b)) * m * ε =
        exp (-b - 1 / 2) * m / (1 + b) * (ε / 16) := by field_simp
    have e2 : phi b * exp (-b - 1 / 2) * (m / (2 * (1 + b))) * ((phi b - τ) / 2) / 2 =
        exp (-b - 1 / 2) * m / (1 + b) * (phi b * (phi b - τ) / 8) := by field_simp; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (by linarith) ?_
    exact div_nonneg (mul_nonneg hE.le hm0) (by linarith)
  calc exp (-b - 1 / 2) / (16 * (1 + b)) * m * ε
      ≤ phi (b + 1) * (m / (2 * (1 + b))) * ((phi b - τ) / 2) / 2 := k2
    _ ≤ phi (b + 1) * min r R⁻¹ * P / 2 := div_le_div_of_nonneg_right k1 (by norm_num)
    _ ≤ (∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
          ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x ∂γ[n]) / 2 :=
        div_le_div_of_nonneg_right hη (by norm_num)
    _ ≤ _ := h10

set_option maxHeartbeats 1000000 in
theorem deficit_ge_of_nonneg {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hAx : ∫ x in A, x ∂γ[n] = τ • u) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 18)⁻¹ * exp (-b) * ((1 + b) ^ 3)⁻¹ * √(1 - ρ) *
        min ρ (√(log (exp 1 / (phi b ^ 2 - τ ^ 2))))⁻¹ * (phi b ^ 2 - τ ^ 2) ≤
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  have hBorell := borell_noise_stability hA hu hb ⟨hρ0.le, hρ1⟩
  have hΔ0 : 0 ≤ noiseStability ρ (halfSpace u b) - noiseStability ρ A := by linarith
  have hL := integral_abs_indicator_sub_mul_abs hA hu hAx hb
  have hL0 : 0 ≤ phi b - τ := by
    rw [← hL]
    exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hε0 : 0 ≤ phi b ^ 2 - τ ^ 2 := by nlinarith [phi_pos b]
  rcases eq_or_lt_of_le hε0 with hε | hε
  · rw [← hε, mul_zero]
    exact hΔ0
  set ε := phi b ^ 2 - τ ^ 2 with hεdef
  set x := (√(log (exp 1 / ε)))⁻¹ with hxdef
  set r₀ : ℝ := (2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹ with hr₀def
  set K₀ := exp (-b - 1 / 2) / (16 * (1 + b)) with hK₀def
  have hB : 0 < 1 + b := by linarith
  have hr₀ : 0 < r₀ := by positivity
  have hr₀1 : r₀ ≤ 1 := by
    have : r₀ ≤ (2 ^ 12)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by nlinarith)) (by positivity)
    linarith
  have hx0 : 0 ≤ x := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hK₀ : 0 ≤ K₀ := div_nonneg (exp_pos _).le (by linarith)
  have hs2a : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hs2b : √2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hs2p : 0 < √2 := by positivity
  have hs1 : √(1 - ρ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hs0 := Real.sqrt_nonneg (1 - ρ)
  have hmin0 : 0 ≤ min ρ x := le_min hρ0.le hx0
  have hc : (2 ^ 18)⁻¹ * exp (-b) * ((1 + b) ^ 3)⁻¹ ≤ K₀ * r₀ / √2 := by
    have hF : 1 / 2 ≤ exp (-1 / 2) := by linarith [add_one_le_exp (-1 / 2 : ℝ)]
    have hB' : 1 + b ≠ 0 := hB.ne'
    have e : K₀ * r₀ / √2 = exp (-b) * exp (-1 / 2) * ((1 + b) ^ 3)⁻¹ / (65536 * √2) := by
      rw [hK₀def, hr₀def, show -b - 1 / 2 = -b + -1 / 2 by ring, exp_add]
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have hW : 0 < exp (-b) * ((1 + b) ^ 3)⁻¹ := by positivity
    calc (2 ^ 18)⁻¹ * exp (-b) * ((1 + b) ^ 3)⁻¹ * (65536 * √2)
        = exp (-b) * ((1 + b) ^ 3)⁻¹ * (√2 / 4) := by ring
      _ ≤ exp (-b) * ((1 + b) ^ 3)⁻¹ * exp (-1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hW.le
      _ = exp (-b) * exp (-1 / 2) * ((1 + b) ^ 3)⁻¹ := by ring
  have key : K₀ * r₀ / √2 * √(1 - ρ) * min ρ x * ε ≤
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
    rcases le_total ρ r₀ with h | h
    · have h1 := deficit_ge_of_small hA hu hτ hAx hb0 hb hε hρ0 h
      have h2 : K₀ * r₀ / √2 ≤ K₀ := by
        rw [div_le_iff₀ hs2p]
        nlinarith [mul_le_mul_of_nonneg_left hr₀1 hK₀]
      have h3 : K₀ * r₀ / √2 * √(1 - ρ) ≤ K₀ := by
        have : 0 ≤ K₀ * r₀ / √2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hs1 this]
      calc K₀ * r₀ / √2 * √(1 - ρ) * min ρ x * ε ≤ K₀ * min ρ x * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hmin0) hε.le
        _ ≤ _ := h1
    · have h1 := deficit_ge_of_small hA hu hτ hAx hb0 hb hε hr₀ le_rfl
      have h2 := noiseStability_deficit_le hA hu hb hr₀.le h hρ1
      have h3 : r₀ * min ρ x ≤ min r₀ x := by
        refine le_min ?_ ?_
        · calc r₀ * min ρ x ≤ r₀ * 1 :=
              mul_le_mul_of_nonneg_left ((min_le_left ρ x).trans hρ1.le) hr₀.le
            _ = r₀ := mul_one r₀
        · calc r₀ * min ρ x ≤ 1 * x := mul_le_mul hr₀1 (min_le_right ρ x) hmin0 zero_le_one
            _ = x := one_mul x
      have hs3 : √(1 - r₀) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      have g1 : K₀ * r₀ * min ρ x * ε ≤
          noiseStability r₀ (halfSpace u b) - noiseStability r₀ A := by
        calc K₀ * r₀ * min ρ x * ε = K₀ * (r₀ * min ρ x) * ε := by ring
          _ ≤ K₀ * min r₀ x * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK₀) hε.le
          _ ≤ _ := h1
      have g2 : √(1 - ρ) * (K₀ * r₀ * min ρ x * ε) ≤
          √2 * (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := by
        calc √(1 - ρ) * (K₀ * r₀ * min ρ x * ε) ≤
            √(1 - ρ) * (noiseStability r₀ (halfSpace u b) - noiseStability r₀ A) :=
              mul_le_mul_of_nonneg_left g1 hs0
          _ ≤ √2 * √(1 - r₀) * (noiseStability ρ (halfSpace u b) - noiseStability ρ A) := h2
          _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hs3 hs2p.le
            nlinarith
      rw [show K₀ * r₀ / √2 * √(1 - ρ) * min ρ x * ε =
        √(1 - ρ) * (K₀ * r₀ * min ρ x * ε) / √2 by ring, div_le_iff₀ hs2p]
      linarith
  calc (2 ^ 18)⁻¹ * exp (-b) * ((1 + b) ^ 3)⁻¹ * √(1 - ρ) * min ρ x * ε ≤
      K₀ * r₀ / √2 * √(1 - ρ) * min ρ x * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc hs0) hmin0) hε.le
    _ ≤ _ := key

theorem norm_smul_sq_of_norm_eq_one {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (c : ℝ) :
    ‖c • v‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]

theorem barycentre_deficit_bound_of_direction {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hAx : ∫ x in A, x ∂γ[n] = τ • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 ^ 18)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) *
        min ρ (√(log (exp 1 / (‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 -
          ‖∫ x in A, x ∂γ[n]‖ ^ 2))))⁻¹ *
        (‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2) ≤
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  have hH : ∫ x in halfSpace u b, x ∂γ[n] = phi b • u := setIntegral_inner_Ici_id hu b
  rw [hH, hAx, norm_smul_sq_of_norm_eq_one hu, norm_smul_sq_of_norm_eq_one hu]
  rcases le_or_gt 0 b with hb0 | hb0
  · rw [abs_of_nonneg hb0]
    exact deficit_ge_of_nonneg hA hu hτ hAx hb0 hb hρ0 hρ1
  have hu' : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hAc : (γ[n]).real Aᶜ = 1 - (γ[n]).real A := probReal_compl_eq_one_sub hA
  have hAx' : ∫ x in Aᶜ, x ∂γ[n] = τ • (-u) := by
    have h := integral_add_compl (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x) hA
      (IsGaussian.integrable_id (μ := γ[n]))
    rw [integral_id_stdGaussian, hAx] at h
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_right h
  have hb' : (γ[n]).real (halfSpace (-u) (-b)) = (γ[n]).real Aᶜ := by
    rw [stdGaussian_real_halfSpace hu', hAc, ← hb, stdGaussian_real_halfSpace hu, normalCdf_neg]
  have hρI : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1.le⟩
  have hρs : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have key := deficit_ge_of_nonneg hA.compl hu' hτ hAx' (by linarith : 0 ≤ -b) hb' hρ0 hρ1
  have hΔ : noiseStability ρ (halfSpace (-u) (-b)) - noiseStability ρ Aᶜ =
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
    rw [noiseStability_congr_ae (halfSpace_neg_ae_eq_compl hu b) hρs,
      noiseStability_compl (measurableSet_halfSpace u b) hρI, noiseStability_compl hA hρI, hb]
    ring
  rw [hΔ, phi_neg] at key
  rw [abs_of_neg hb0]
  exact key

theorem exists_unit_smul_eq {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (m : EuclideanSpace ℝ (Fin n)) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (τ : ℝ), ‖v‖ = 1 ∧ 0 ≤ τ ∧ m = τ • v := by
  by_cases h : m = 0
  · exact ⟨u, 0, hu, le_rfl, by rw [h, zero_smul]⟩
  · have hm := norm_ne_zero_iff.2 h
    exact ⟨‖m‖⁻¹ • m, ‖m‖, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm],
      norm_nonneg _, by rw [smul_smul, mul_inv_cancel₀ hm, one_smul]⟩

theorem barycentre_deficit_bound {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) = (γ[n]).real A) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (2 ^ 18)⁻¹ * exp (-|b|) * ((1 + |b|) ^ 3)⁻¹ * √(1 - ρ) *
        min ρ (√(log (exp 1 / (‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 -
          ‖∫ x in A, x ∂γ[n]‖ ^ 2))))⁻¹ *
        (‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 - ‖∫ x in A, x ∂γ[n]‖ ^ 2) ≤
      noiseStability ρ (halfSpace u b) - noiseStability ρ A := by
  obtain ⟨v, τ, hv, hτ, hAx⟩ := exists_unit_smul_eq hu (∫ x in A, x ∂γ[n])
  have hbv : (γ[n]).real (halfSpace v b) = (γ[n]).real A := by
    rw [stdGaussian_real_halfSpace hv, ← stdGaussian_real_halfSpace hu, hb]
  have hHu : ∫ x in halfSpace u b, x ∂γ[n] = phi b • u := setIntegral_inner_Ici_id hu b
  have hHv : ∫ x in halfSpace v b, x ∂γ[n] = phi b • v := setIntegral_inner_Ici_id hv b
  have hH : ‖∫ x in halfSpace u b, x ∂γ[n]‖ ^ 2 = ‖∫ x in halfSpace v b, x ∂γ[n]‖ ^ 2 := by
    rw [hHu, hHv, norm_smul_sq_of_norm_eq_one hu, norm_smul_sq_of_norm_eq_one hv]
  rw [hH, noiseStability_halfSpace hu b ⟨hρ0, hρ1⟩, ← noiseStability_halfSpace hv b ⟨hρ0, hρ1⟩]
  rcases hρ0.eq_or_lt with h0 | h0
  · have hB := borell_noise_stability hA hv hbv ⟨hρ0, hρ1⟩
    rw [← h0] at hB ⊢
    rw [min_eq_left (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_zero, zero_mul]
    linarith
  · exact barycentre_deficit_bound_of_direction hA hv hτ hAx hbv h0 hρ1

theorem sqrt_two_mul_pi_le_exp_one : √(2 * π) ≤ exp 1 := by
  have h1 := pi_lt_d2
  have h2 := exp_one_gt_d9
  calc √(2 * π) ≤ √(exp 1 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = exp 1 := Real.sqrt_sq (exp_pos 1).le

theorem log_div_barycentreDeficit_le {t : ℝ} (ht : 2 ≤ t) :
    log (exp 1 / (4 * phi t * (phi 0 - phi t))) ≤ t ^ 2 := by
  have hε := barycentreDeficit_mem_Icc ht
  have hφ := phi_pos t
  have hεpos : 0 < 4 * phi t * (phi 0 - phi t) := lt_of_lt_of_le hφ hε.1
  have hφt : exp (-1 - t ^ 2 / 2) ≤ phi t := by
    unfold phi
    rw [show -1 - t ^ 2 / 2 = -1 + -t ^ 2 / 2 by ring, exp_add, exp_neg]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.2 (by positivity))
      sqrt_two_mul_pi_le_exp_one) (exp_pos _).le
  rw [log_le_iff_le_exp (div_pos (exp_pos 1) hεpos), div_le_iff₀ hεpos]
  calc exp 1 ≤ exp (t ^ 2 + (-1 - t ^ 2 / 2)) := exp_le_exp.2 (by nlinarith)
    _ = exp (t ^ 2) * exp (-1 - t ^ 2 / 2) := exp_add _ _
    _ ≤ exp (t ^ 2) * (4 * phi t * (phi 0 - phi t)) :=
        mul_le_mul_of_nonneg_left (hφt.trans hε.1) (exp_pos _).le

local notation "e₀" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem barycentreDeficit_Icc_union_Iic_pos {t : ℝ} (ht : 2 ≤ t) :
    0 < ‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
      ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2 := by
  rw [barycentreDeficit_Icc_union_Iic (by linarith)]
  exact lt_of_lt_of_le (phi_pos t) (barycentreDeficit_mem_Icc ht).1

theorem deficit_Icc_union_Iic_le_mul {t : ℝ} (ht : 2 ≤ t) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    noiseStability ρ (halfSpace e₀ 0) -
        noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)} ≤
      4 * (‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
        ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2) *
      (√(log (exp 1 / (‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
        ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2))))⁻¹ := by
  have ht0 : 0 < t := by linarith
  rw [barycentreDeficit_Icc_union_Iic ht0]
  have h1 := deficit_Icc_union_Iic_le ht0 hρ0 hρ1.le
  have h2 := gaussianReal_real_Ioi_le ht0
  have hε := barycentreDeficit_mem_Icc ht
  have hφ := phi_pos t
  have hεpos : 0 < 4 * phi t * (phi 0 - phi t) := lt_of_lt_of_le hφ hε.1
  have hℓ := log_div_barycentreDeficit_le ht
  have hφ0 := phi_zero_le_half
  have hφt := phi_le t
  have hlog : 0 < log (exp 1 / (4 * phi t * (phi 0 - phi t))) := by
    refine Real.log_pos ?_
    rw [one_lt_div hεpos]
    linarith [add_one_le_exp (1 : ℝ)]
  have hsq : √(log (exp 1 / (4 * phi t * (phi 0 - phi t)))) ≤ t := by
    calc √(log (exp 1 / (4 * phi t * (phi 0 - phi t)))) ≤ √(t ^ 2) := Real.sqrt_le_sqrt hℓ
      _ = t := Real.sqrt_sq ht0.le
  have h3 := inv_anti₀ (Real.sqrt_pos.2 hlog) hsq
  have h4 : phi t / t ≤ 4 * phi t * (phi 0 - phi t) * t⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hε.1 (inv_nonneg.2 ht0.le)
  calc _ ≤ 4 * (gaussianReal 0 1).real (Ioi t) := h1
    _ ≤ 4 * (4 * phi t * (phi 0 - phi t) * t⁻¹) := by linarith
    _ = 4 * (4 * phi t * (phi 0 - phi t)) * t⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem tendsto_barycentreDeficit_Icc_union_Iic :
    Tendsto (fun t ↦ ‖∫ x in halfSpace e₀ 0, x ∂γ[1]‖ ^ 2 -
      ‖∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 0 t ∪ Iic (-t)}, x ∂γ[1]‖ ^ 2)
      atTop (𝓝 0) := by
  have h : Tendsto (fun t ↦ 4 * phi t * (phi 0 - phi t)) atTop (𝓝 (4 * 0 * (phi 0 - 0))) :=
    (tendsto_phi_atTop.const_mul 4).mul (tendsto_const_nhds.sub tendsto_phi_atTop)
  rw [mul_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (barycentreDeficit_Icc_union_Iic ht).symm

theorem barycentre_deficit_bound_and_optimality : Statements.BarycentreDeficitBound :=
  ⟨fun _ _ _ _ _ hA hu hb hρ0 hρ1 ↦ barycentre_deficit_bound hA hu hb hρ0 hρ1,
    fun t ht ↦ ⟨measurableSet_Icc_union_Iic t, stdGaussian_real_Icc_union_Iic (by linarith),
      barycentreDeficit_Icc_union_Iic_pos ht,
      fun _ h0 h1 ↦ deficit_Icc_union_Iic_le_mul ht h0 h1⟩,
    tendsto_barycentreDeficit_Icc_union_Iic⟩

end B0130
