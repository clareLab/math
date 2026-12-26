module

public import B0070.Robust.FirstMoment
public import B0070.Robust.FixedCorrelation

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem integral_indicator_sub_halfSpace {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (u : EuclideanSpace ℝ (Fin n)) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) =
      (γ[n]).real A) :
    ∫ x, ((halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x)
      ∂γ[n] = 0 := by
  rw [integral_sub (linearGrowth_indicator (measurableSet_halfSpace u b)).integrable
    (linearGrowth_indicator hA).integrable, integral_indicator_one (measurableSet_halfSpace u b),
    integral_indicator_one hA, hb, sub_self]

theorem linearGrowth_abs_normalCdf_affine_sub (u : EuclideanSpace ℝ (Fin n)) (r b c : ℝ) :
    LinearGrowth (fun x : EuclideanSpace ℝ (Fin n) ↦
      |normalCdf ((r * ⟪u, x⟫ - b) / c) - normalCdf ((r * b - b) / c)|) := by
  refine linearGrowth_of_abs_le ?_ (C := 1) fun x ↦ ?_
  · exact continuous_abs.measurable.comp
      ((continuous_normalCdf.comp (by fun_prop)).measurable.sub_const _)
  · rw [abs_abs]
    have a0 := normalCdf_nonneg ((r * ⟪u, x⟫ - b) / c)
    have a1 := normalCdf_le_one ((r * ⟪u, x⟫ - b) / c)
    have b0 := normalCdf_nonneg ((r * b - b) / c)
    have b1 := normalCdf_le_one ((r * b - b) / c)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem linearGrowth_abs_indicator_sub (A B : Set (EuclideanSpace ℝ (Fin n)))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    LinearGrowth (fun x ↦ |B.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x|) :=
  linearGrowth_of_abs_le (continuous_abs.measurable.comp
    ((linearGrowth_indicator hB).sub (linearGrowth_indicator hA)).1)
    (fun x ↦ by rw [abs_abs]; exact abs_indicator_sub_indicator_le A B x)

theorem integral_indicator_sub_mul_ornsteinUhlenbeck {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) =
      (γ[n]).real A) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x
        ∂γ[n] =
      ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| *
        |normalCdf ((r * ⟪u, x⟫ - b) / √(1 - r ^ 2)) - normalCdf ((r * b - b) / √(1 - r ^ 2))|
        ∂γ[n] := by
  have hrs : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hc : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  simp_rw [ornsteinUhlenbeck_indicator_halfSpace hu b hrs]
  have hmono := monotone_normalCdf_affine (b := b) hr0 hc
  have e : ∀ x, ((halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x) * normalCdf ((r * ⟪u, x⟫ - b) / √(1 - r ^ 2)) =
      |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x| *
        |normalCdf ((r * ⟪u, x⟫ - b) / √(1 - r ^ 2)) - normalCdf ((r * b - b) / √(1 - r ^ 2))| +
        normalCdf ((r * b - b) / √(1 - r ^ 2)) *
          ((halfSpace u b).indicator 1 x - A.indicator 1 x) := by
    intro x
    have := indicator_sub_mul_sub_eq_abs A u b hmono x
    linear_combination this
  simp_rw [e]
  have i1 := (linearGrowth_abs_indicator_sub A (halfSpace u b) hA
    (measurableSet_halfSpace u b)).integrable_mul
    (linearGrowth_abs_normalCdf_affine_sub u r b (√(1 - r ^ 2)))
  have i2 := ((linearGrowth_indicator (measurableSet_halfSpace u b)).sub
    (linearGrowth_indicator hA)).integrable.const_mul (normalCdf ((r * b - b) / √(1 - r ^ 2)))
  rw [integral_add i1 i2, integral_const_mul, integral_indicator_sub_halfSpace hA u hb, mul_zero,
    add_zero]

theorem integral_abs_mul_abs_normalCdf_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (u : EuclideanSpace ℝ (Fin n)) {b r : ℝ}
    (hb : 0 ≤ b) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ x, |f x| * |normalCdf ((r * ⟪u, x⟫ - b) / √(1 - r ^ 2)) -
        normalCdf ((r * b - b) / √(1 - r ^ 2))| ∂γ[n] ≤
      (∫ x, |f x| * min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n]) /
        √(1 - r) := by
  have hfl : LinearGrowth (fun x ↦ |f x|) :=
    linearGrowth_of_abs_le (continuous_abs.measurable.comp hf)
      (fun x ↦ by rw [abs_abs]; exact hf1 x)
  have hml : LinearGrowth (fun x ↦ min |⟪u, x⟫ - b| (8 * (1 + b))) := by
    refine linearGrowth_of_abs_le (by fun_prop) (C := 8 * (1 + b)) fun x ↦ ?_
    rw [abs_of_nonneg (le_min (abs_nonneg _) (by linarith))]
    exact min_le_right _ _
  rw [← integral_div]
  refine integral_mono (hfl.integrable_mul (linearGrowth_abs_normalCdf_affine_sub u r b _))
    ((hfl.integrable_mul hml).div_const _) fun x ↦ ?_
  beta_reduce
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_normalCdf_affine_sub_le hr0 hr1 (by linarith))
    (abs_nonneg _)

theorem integral_abs_mul_abs_normalCdf_ge {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (u : EuclideanSpace ℝ (Fin n)) {b r : ℝ}
    (hb : 0 ≤ b) (hr : 0 < r) (hrs : r ≤ (2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) :
    127 / 128 * r * phi b *
        ∫ x, |f x| * min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] ≤
      ∫ x, |f x| * |normalCdf ((r * ⟪u, x⟫ - b) / √(1 - r ^ 2)) -
        normalCdf ((r * b - b) / √(1 - r ^ 2))| ∂γ[n] := by
  have hfl : LinearGrowth (fun x ↦ |f x|) :=
    linearGrowth_of_abs_le (continuous_abs.measurable.comp hf)
      (fun x ↦ by rw [abs_abs]; exact hf1 x)
  have hml : LinearGrowth (fun x ↦ min |⟪u, x⟫ - b| (8 * (1 + b))) := by
    refine linearGrowth_of_abs_le (by fun_prop) (C := 8 * (1 + b)) fun x ↦ ?_
    rw [abs_of_nonneg (le_min (abs_nonneg _) (by linarith))]
    exact min_le_right _ _
  rw [← integral_const_mul]
  refine integral_mono ((hfl.integrable_mul hml).const_mul _)
    (hfl.integrable_mul (linearGrowth_abs_normalCdf_affine_sub u r b _)) fun x ↦ ?_
  beta_reduce
  have h := normalCdf_affine_sub_ge (θ := ⟪u, x⟫) hb hr hrs
  have := mul_le_mul_of_nonneg_left h (abs_nonneg (f x))
  linarith

theorem integral_inner_mul_indicator_sub {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ}
    (hAx : ∫ x in A, x ∂γ[n] = t • u) (b : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪v, x⟫ * ((halfSpace u b).indicator 1 x - A.indicator 1 x)
      ∂γ[n] = (phi b - t) * ⟪v, u⟫ := by
  have hH := measurableSet_halfSpace u b
  simp_rw [mul_sub]
  rw [integral_sub ((linearGrowth_inner v).integrable_mul (linearGrowth_indicator hH))
    ((linearGrowth_inner v).integrable_mul (linearGrowth_indicator hA)),
    integral_inner_mul_indicator hH, integral_inner_mul_indicator hA, hAx]
  have hHx : ∫ x in halfSpace u b, x ∂γ[n] = phi b • u :=
    setIntegral_inner_Ici_id hu b
  rw [hHx, inner_smul_right, inner_smul_right]
  ring

theorem integral_abs_indicator_sub_mul_abs {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ}
    (hAx : ∫ x in A, x ∂γ[n] = t • u) {b : ℝ}
    (hb : (γ[n]).real (halfSpace u b) =
      (γ[n]).real A) :
    ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| * |⟪u, x⟫ - b|
      ∂γ[n] = phi b - t := by
  have hH := measurableSet_halfSpace u b
  have lf := (linearGrowth_indicator hH).sub (linearGrowth_indicator hA)
  have e : ∀ x, |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| * |⟪u, x⟫ - b| =
      ⟪u, x⟫ * ((halfSpace u b).indicator 1 x - A.indicator 1 x) -
        b * ((halfSpace u b).indicator 1 x - A.indicator 1 x) := by
    intro x
    have := indicator_sub_mul_sub_eq_abs A u b (g := id) monotone_id x
    simp only [id] at this
    linear_combination -this
  simp_rw [e]
  rw [integral_sub ((linearGrowth_inner u).integrable_mul lf) (lf.integrable.const_mul b),
    integral_const_mul, integral_inner_mul_indicator_sub hA hu hAx b u,
    integral_indicator_sub_halfSpace hA u hb, real_inner_self_eq_norm_sq, hu]
  ring

theorem integral_mul_ornsteinUhlenbeck_le_of_small {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hAx : ∫ x in A, x ∂γ[n] = t • u) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : (γ[n]).real (halfSpace u b) =
      (γ[n]).real A) {r : ℝ} (hr : 0 < r)
    (hrs : r ≤ (2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) :
    ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck r (fun y ↦ (halfSpace u b).indicator 1 y - A.indicator 1 y) x
        ∂γ[n] ≤
      3 / 2 * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck r ((halfSpace u b).indicator 1) x
        ∂γ[n] := by
  have hH := measurableSet_halfSpace u b
  have lf := (linearGrowth_indicator hH).sub (linearGrowth_indicator hA)
  have hs2 : 0 < (1 + b) ^ 2 := by positivity
  have hq : r * (1 + b) ^ 2 ≤ (2 ^ 12)⁻¹ := by
    have := mul_le_mul_of_nonneg_right hrs hs2.le
    rwa [mul_assoc, inv_mul_cancel₀ hs2.ne', mul_one] at this
  have hσ0 : 0 < (4 * (1 + b) ^ 2)⁻¹ := by positivity
  have hrσ : r / (4 * (1 + b) ^ 2)⁻¹ ≤ 1 / 1024 := by
    rw [div_inv_eq_mul]
    norm_num at hq ⊢
    linarith
  have hrσ' : r ≤ (4 * (1 + b) ^ 2)⁻¹ := by
    have h := (div_le_iff₀ hσ0).1 hrσ
    have : (4 * (1 + b) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith
  have hσ1 : (4 * (1 + b) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hr1 : r < 1 := by linarith [show (4 * (1 + b) ^ 2)⁻¹ < 1 from
    inv_lt_one_of_one_lt₀ (by nlinarith)]
  have hgap := integral_mul_ornsteinUhlenbeck_le_add lf
    (integral_indicator_sub_halfSpace hA u hb) hu
    (integral_inner_mul_indicator_sub hA hu hAx b) hr.le hrσ' hσ1
  have hM := integral_abs_indicator_sub_mul_abs hA hu hAx hb
  have hfm : Measurable fun x ↦ (halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x := lf.1
  have hf1 := abs_indicator_sub_indicator_le A (halfSpace u b)
  have hM2 := sq_integral_abs_mul_abs_le hfm hf1 hu hb0 (by rw [hM]; linarith)
  rw [hM] at hM2
  have hS := integral_mul_ornsteinUhlenbeck_indicator_sub_le hA hu hb0 hb
  rw [integral_indicator_sub_mul_ornsteinUhlenbeck hA hu hb hr.le hr1]
  have hη := integral_abs_mul_abs_normalCdf_ge hfm hf1 u hb0 hr hrs
  generalize hDd : ∫ x, |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x| * min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] = D at hM2 hS hη
  generalize ((4 * (1 + b) ^ 2)⁻¹ : ℝ) = σ at hgap hS hrσ hσ0
  have hφ := phi_pos b
  have hD0 : 0 ≤ D := by
    rw [← hDd]
    exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by linarith))
  have hX : 0 ≤ r * phi b * D := mul_nonneg (mul_nonneg hr.le hφ.le) hD0
  have h1 : (r / σ) ^ 2 * ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
      ornsteinUhlenbeck σ (fun y ↦ (halfSpace u b).indicator 1 y - A.indicator 1 y) x
        ∂γ[n] ≤ (r / σ) ^ 2 * (232 * σ * phi b * D) :=
    mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  have h2 : (r / σ) ^ 2 * (232 * σ * phi b * D) = 232 * (r / σ) * (r * phi b * D) := by
    field_simp
  have h3 : 232 * (r / σ) * (r * phi b * D) ≤ 232 * (1 / 1024) * (r * phi b * D) :=
    mul_le_mul_of_nonneg_right (by linarith) hX
  have h4 : r * (phi b - t) ^ 2 ≤ r * (9 / 8 * phi b * D) := mul_le_mul_of_nonneg_left hM2 hr.le
  nlinarith

end B0070
