module

public import B0070.Robust.Deficit
public import B0070.Normal.Lipschitz

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem halfSpaceNoiseStability_sub_add_le {b m : ℝ} (hb : 0 ≤ b)
    (h0 : 0 ≤ 1 - normalCdf b - m) (h1 : 1 - normalCdf b - m ≤ 1)
    (h2 : 1 - normalCdf b - m ≤ 2 * (1 - normalCdf b)) :
    halfSpaceNoiseStability (4 * (1 + b) ^ 2)⁻¹ (1 - normalCdf b - m) -
        halfSpaceNoiseStability (4 * (1 + b) ^ 2)⁻¹ (1 - normalCdf b) +
        m * (2 * normalCdf (√(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2) / (1 + (4 * (1 + b) ^ 2)⁻¹) *
          normalQuantile (1 - normalCdf b))) ≤
      16 * (1 - normalCdf b) * |m| := by
  have hp0 : 0 < 1 - normalCdf b := by linarith [normalCdf_lt_one b]
  have hp1 : 1 - normalCdf b < 1 := by linarith [normalCdf_pos b]
  have hJ' := deriv_halfSpaceNoiseStability_le hb ⟨hp0, hp1⟩ (by linarith)
  have hJ'0 : 0 ≤ 2 * normalCdf (√(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2) / (1 + (4 * (1 + b) ^ 2)⁻¹) *
      normalQuantile (1 - normalCdf b)) := mul_nonneg zero_le_two (normalCdf_nonneg _)
  rcases le_total 0 m with hm | hm
  · have hL := halfSpaceNoiseStability_lipschitz hb h0 (by linarith) hp1.le
      (by linarith : 1 - normalCdf b ≤ 2 * (1 - normalCdf b))
    rw [abs_of_nonneg hm]
    have := mul_le_mul_of_nonneg_left hJ' hm
    linarith [hL.1]
  · have hL := halfSpaceNoiseStability_lipschitz hb hp0.le (by linarith) h1 h2
    rw [abs_of_nonpos hm]
    have := mul_nonpos_of_nonpos_of_nonneg hm hJ'0
    linarith [hL.2]

theorem indicator_halfSpace_sub_le_of_mem {A : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} {b : ℝ} (hb : 0 ≤ b) (x : EuclideanSpace ℝ (Fin n))
    (hx : |⟪u, x⟫ - b| < 8 * (1 + b)) :
    |((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        (normalCdf (((4 * (1 + b) ^ 2)⁻¹ * ⟪u, x⟫ - b) / √(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2)) -
          normalCdf (((4 * (1 + b) ^ 2)⁻¹ * b - b) / √(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2)))| ≤
      42 * (4 * (1 + b) ^ 2)⁻¹ * phi b *
        (|(halfSpace u b).indicator 1 x - A.indicator 1 x| * min |⟪u, x⟫ - b| (8 * (1 + b))) := by
  rw [abs_mul, min_eq_left hx.le]
  have h := abs_normalCdf_affine_sub_le_mul hb hx.le
  have := mul_le_mul_of_nonneg_left h
    (abs_nonneg ((halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x))
  linarith

theorem integral_mul_ornsteinUhlenbeck_indicator_sub_le {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : (γ[n]).real (halfSpace u b) =
      (γ[n]).real A) :
    ∫ x, ((halfSpace u b).indicator 1 x - A.indicator 1 x) *
        ornsteinUhlenbeck (4 * (1 + b) ^ 2)⁻¹
          (fun y ↦ (halfSpace u b).indicator 1 y - A.indicator 1 y) x
        ∂γ[n] ≤
      232 * (4 * (1 + b) ^ 2)⁻¹ * phi b *
        ∫ x, |(halfSpace u b).indicator 1 x - A.indicator 1 x| * min |⟪u, x⟫ - b| (8 * (1 + b))
          ∂γ[n] := by
  generalize hHd : halfSpace u b = H at hb ⊢
  have hH : MeasurableSet H := by rw [← hHd]; exact measurableSet_halfSpace u b
  have hHmem : ∀ x, x ∈ H ↔ b ≤ ⟪u, x⟫ := fun x ↦ by rw [← hHd]; rfl
  generalize hTd : ({x | 8 * (1 + b) ≤ |⟪u, x⟫ - b|} : Set (EuclideanSpace ℝ (Fin n))) = T
  have hT : MeasurableSet T := by
    rw [← hTd]
    exact measurableSet_le measurable_const (by fun_prop)
  have hmem : ∀ x, x ∈ T ↔ 8 * (1 + b) ≤ |⟪u, x⟫ - b| := fun x ↦ by rw [← hTd]; rfl
  set P := (H \ A) ∩ T with hPd
  set Q := (A \ H) ∩ T with hQd
  set R := (H ∩ T) ∪ (A \ T) with hRd
  have hP : MeasurableSet P := (hH.diff hA).inter hT
  have hQ : MeasurableSet Q := (hA.diff hH).inter hT
  have hR : MeasurableSet R := (hH.inter hT).union (hA.diff hT)
  generalize hσd : ((4 * (1 + b) ^ 2)⁻¹ : ℝ) = σ
  have hσ0 : 0 < σ := by rw [← hσd]; positivity
  have hσ4 : σ ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ 4 * (1 + b) ^ 2 := by nlinarith
    have h5 : σ * (4 * (1 + b) ^ 2) = 1 := by rw [← hσd]; exact inv_mul_cancel₀ (by positivity)
    have := mul_le_mul_of_nonneg_left h4 hσ0.le
    linarith
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := ⟨hσ0, by linarith⟩
  have hσI : σ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hσI0 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ0.le, by linarith⟩
  have hσs : σ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have lH := linearGrowth_indicator hH
  have lA := linearGrowth_indicator hA
  have lP := linearGrowth_indicator hP
  have lQ := linearGrowth_indicator hQ
  generalize hft : (fun x ↦ P.indicator 1 x - Q.indicator 1 x :
    EuclideanSpace ℝ (Fin n) → ℝ) = ft
  generalize hfc : (fun x ↦ H.indicator 1 x - A.indicator 1 x - ft x :
    EuclideanSpace ℝ (Fin n) → ℝ) = fc
  have lft : LinearGrowth ft := by rw [← hft]; exact lP.sub lQ
  have lf : LinearGrowth (fun x ↦ H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x) := lH.sub lA
  have lfc : LinearGrowth fc := by rw [← hfc]; exact lf.sub lft
  have pR : ∀ x, R.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x = H.indicator 1 x - fc x := by
    intro x
    rw [← hfc, ← hft]
    by_cases h1 : x ∈ H <;> by_cases h2 : x ∈ A <;> by_cases h3 : x ∈ T <;>
      simp [hPd, hQd, hRd, h1, h2, h3]
  have pT : ∀ x, x ∈ T → fc x = 0 := by
    intro x h3
    rw [← hfc, ← hft]
    by_cases h1 : x ∈ H <;> by_cases h2 : x ∈ A <;> simp [hPd, hQd, h1, h2, h3]
  have pnT : ∀ x, x ∉ T → fc x = H.indicator 1 x - A.indicator 1 x := by
    intro x h3
    rw [← hfc, ← hft]
    simp [hPd, hQd, h3]
  have pW : ∀ x, 8 * (1 + b) * (P.indicator 1 x + Q.indicator 1 x) ≤
      |H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x| *
        min |⟪u, x⟫ - b| (8 * (1 + b)) := by
    intro x
    by_cases h3 : x ∈ T
    · rw [min_eq_right ((hmem x).1 h3)]
      by_cases h1 : x ∈ H <;> by_cases h2 : x ∈ A <;> simp [hPd, hQd, h1, h2, h3]
    · have : 0 ≤ |H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x| *
          min |⟪u, x⟫ - b| (8 * (1 + b)) :=
        mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by linarith))
      simpa [hPd, hQd, indicator_apply, h3] using this
  have hfeq : (fun y ↦ H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y - A.indicator 1 y) =
      fun y ↦ fc y + ft y := by
    funext y
    rw [← hfc]
    ring
  have hfeq' : (fun x ↦ (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x) *
      ornsteinUhlenbeck σ (fun y ↦ fc y + ft y) x) =
      fun x ↦ (fc x + ft x) * ornsteinUhlenbeck σ (fun y ↦ fc y + ft y) x := by
    funext x
    rw [← hfc]
    ring
  rw [hfeq, hfeq']
  have ha := integral_add_mul_ornsteinUhlenbeck_add_le lfc lft hσI0
  have hχt : ∫ x, ft x * ornsteinUhlenbeck σ ft x ∂γ[n] =
      noiseStability σ P - 2 * ∫ x, Q.indicator 1 x * ornsteinUhlenbeck σ (P.indicator 1) x
        ∂γ[n] + noiseStability σ Q := by
    rw [← hft]
    exact integral_sub_mul_ornsteinUhlenbeck_sub lP lQ hσI
  have hcross : 0 ≤ ∫ x, Q.indicator 1 x * ornsteinUhlenbeck σ (P.indicator 1) x
      ∂γ[n] :=
    integral_nonneg fun x ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (ornsteinUhlenbeck_indicator_mem_Icc hP σ x).1
  have hp : 1 - normalCdf b = (γ[n]).real A := by
    rw [← hb, ← hHd, stdGaussian_real_halfSpace hu]
  have hPH : (γ[n]).real P ≤
      (γ[n]).real A := by
    rw [← hb]
    exact measureReal_mono (fun x hx ↦ hx.1.1)
  have hQA : (γ[n]).real Q ≤
      (γ[n]).real A :=
    measureReal_mono (fun x hx ↦ hx.1.1)
  have hJ0 : ∀ q, 0 ≤ q → q ≤ (γ[n]).real A →
      halfSpaceNoiseStability σ q ≤ 16 * (1 - normalCdf b) * q := by
    intro q hq0 hqA
    have hL := halfSpaceNoiseStability_lipschitz hb0 le_rfl hq0
      (hqA.trans measureReal_le_one) (by rw [hp]; linarith)
    rw [hσd, halfSpaceNoiseStability_of_nonpos le_rfl, sub_zero, sub_zero] at hL
    exact hL.2
  have hSP := (noiseStability_le_halfSpaceNoiseStability hP hσ).trans
    (hJ0 _ measureReal_nonneg hPH)
  have hSQ := (noiseStability_le_halfSpaceNoiseStability hQ hσ).trans
    (hJ0 _ measureReal_nonneg hQA)
  have hct : ∫ x, ft x * ornsteinUhlenbeck σ ft x ∂γ[n] ≤
      16 * (1 - normalCdf b) * ((γ[n]).real P +
        (γ[n]).real Q) := by
    rw [hχt]
    linarith
  have hcR := integral_sub_mul_ornsteinUhlenbeck_sub lH lfc hσI
  have hRfun : (fun y ↦ H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y - fc y) =
      R.indicator 1 := funext fun y ↦ (pR y).symm
  rw [hRfun] at hcR
  have hcR' : ∫ x, (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - fc x) *
      ornsteinUhlenbeck σ (R.indicator 1) x ∂γ[n] =
      noiseStability σ R := by
    unfold noiseStability
    congr 1
    funext x
    rw [pR]
  rw [hcR'] at hcR
  have hSR := noiseStability_le_halfSpaceNoiseStability hR hσ
  have hSH : noiseStability σ H = halfSpaceNoiseStability σ (1 - normalCdf b) := by
    rw [← hHd]
    exact noiseStability_halfSpace hu b ⟨hσ0.le, by linarith⟩
  have hγR : (γ[n]).real R =
      1 - normalCdf b - ∫ x, fc x ∂γ[n] := by
    rw [← integral_indicator_one hR]
    simp_rw [pR]
    rw [integral_sub lH.integrable lfc.integrable, integral_indicator_one hH, hb, hp]
  generalize hLd : (fun θ ↦ normalCdf ((σ * θ - b) / √(1 - σ ^ 2)) : ℝ → ℝ) = L
  have hTh : ∀ x, ornsteinUhlenbeck σ (H.indicator 1) x = L ⟪u, x⟫ := by
    intro x
    rw [← hHd, ornsteinUhlenbeck_indicator_halfSpace hu b hσs, ← hLd]
  have i1 : Integrable (fun x ↦ fc x * (L ⟪u, x⟫ - L b))
      (γ[n]) := by
    refine lfc.integrable_mul (linearGrowth_of_abs_le ?_ (C := 1) fun x ↦ ?_)
    · rw [← hLd]
      exact (continuous_normalCdf.comp (by fun_prop)).measurable.sub_const _
    · rw [← hLd]
      have a0 := normalCdf_nonneg ((σ * ⟪u, x⟫ - b) / √(1 - σ ^ 2))
      have a1 := normalCdf_le_one ((σ * ⟪u, x⟫ - b) / √(1 - σ ^ 2))
      have b0 := normalCdf_nonneg ((σ * b - b) / √(1 - σ ^ 2))
      have b1 := normalCdf_le_one ((σ * b - b) / √(1 - σ ^ 2))
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hfcL : ∫ x, fc x * ornsteinUhlenbeck σ (H.indicator 1) x
      ∂γ[n] =
      ∫ x, fc x * (L ⟪u, x⟫ - L b) ∂γ[n] +
        L b * ∫ x, fc x ∂γ[n] := by
    simp_rw [hTh]
    rw [← integral_const_mul, ← integral_add i1 (lfc.integrable.const_mul _)]
    congr 1
    funext x
    ring
  have lfa : LinearGrowth (fun x ↦ |H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      A.indicator 1 x|) :=
    linearGrowth_of_abs_le (continuous_abs.measurable.comp lf.1)
      (fun x ↦ by rw [abs_abs]; exact abs_indicator_sub_indicator_le A H x)
  have lmin : LinearGrowth (fun x ↦ min |⟪u, x⟫ - b| (8 * (1 + b))) := by
    refine linearGrowth_of_abs_le (by fun_prop) (C := 8 * (1 + b)) fun x ↦ ?_
    rw [abs_of_nonneg (le_min (abs_nonneg _) (by linarith))]
    exact min_le_right _ _
  have iD := lfa.integrable_mul lmin
  have hφ := phi_pos b
  have hD1 : ∫ x, fc x * (L ⟪u, x⟫ - L b) ∂γ[n] ≤
      42 * σ * phi b * ∫ x, |H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x| *
        min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] := by
    rw [← integral_const_mul]
    refine integral_mono i1 (iD.const_mul _) fun x ↦ ?_
    beta_reduce
    by_cases h3 : x ∈ T
    · rw [pT x h3, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ0.le) hφ.le)
        (mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by linarith)))
    · rw [pnT x h3]
      have hlt : |⟪u, x⟫ - b| < 8 * (1 + b) := not_le.1 fun h ↦ h3 ((hmem x).2 h)
      have h := indicator_halfSpace_sub_le_of_mem (A := A) hb0 x hlt
      rw [hHd, hσd] at h
      rw [← hLd]
      exact (le_abs_self _).trans h
  have hJ'eq : 2 * normalCdf (√(1 - σ ^ 2) / (1 + σ) * normalQuantile (1 - normalCdf b)) =
      2 * L b := by
    rw [← hLd]
    exact (normalCdf_affine_eq hσ0.le (by linarith)).symm
  have hm : ∫ x, fc x ∂γ[n] =
      (γ[n]).real Q -
        (γ[n]).real P := by
    have e1 : ∫ x, fc x ∂γ[n] =
        (∫ x, (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x)
          ∂γ[n]) -
          ∫ x, ft x ∂γ[n] := by
      rw [← hfc]
      exact integral_sub lf.integrable lft.integrable
    have e2 : ∫ x, (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x)
        ∂γ[n] = 0 := by
      rw [integral_sub lH.integrable lA.integrable, integral_indicator_one hH,
        integral_indicator_one hA, hb, sub_self]
    have e3 : ∫ x, ft x ∂γ[n] =
        (γ[n]).real P -
          (γ[n]).real Q := by
      rw [← hft]
      exact (integral_sub lP.integrable lQ.integrable).trans (by
        rw [integral_indicator_one hP, integral_indicator_one hQ])
    rw [e1, e2, e3]
    ring
  have hRle : (γ[n]).real R ≤
      2 * (1 - normalCdf b) := by
    have h1 : R ⊆ H ∪ A := by
      rintro x (hx | hx)
      · exact Or.inl hx.1
      · exact Or.inr hx.1
    have h2 := (measureReal_mono h1
      (measure_ne_top (γ[n]) _)).trans
      (measureReal_union_le H A)
    rw [hb, ← hp] at h2
    linarith
  rw [hγR] at hSR hRle
  have hR0 : 0 ≤ 1 - normalCdf b - ∫ x, fc x ∂γ[n] := by
    rw [← hγR]
    exact measureReal_nonneg
  have hR1 : 1 - normalCdf b - ∫ x, fc x ∂γ[n] ≤ 1 := by
    rw [← hγR]
    exact measureReal_le_one
  have hbr := halfSpaceNoiseStability_sub_add_le hb0 hR0 hR1 hRle
  rw [hσd, hJ'eq] at hbr
  have hα := integral_mono ((lP.add lQ).integrable.const_mul (8 * (1 + b))) iD pW
  rw [integral_const_mul, integral_add lP.integrable lQ.integrable, integral_indicator_one hP,
    integral_indicator_one hQ] at hα
  have hP0 : 0 ≤ (γ[n]).real P := measureReal_nonneg
  have hQ0 : 0 ≤ (γ[n]).real Q := measureReal_nonneg
  have hmα : |∫ x, fc x ∂γ[n]| ≤
      (γ[n]).real P +
        (γ[n]).real Q := by
    rw [hm, abs_le]
    constructor <;> linarith
  have hp0 : 0 ≤ 1 - normalCdf b := by linarith [normalCdf_lt_one b]
  have hmills := normalCdf_neg_le_mills b hb0
  have hpm := mul_le_mul_of_nonneg_left hmα hp0
  have hpα : (1 - normalCdf b) * ((γ[n]).real P +
      (γ[n]).real Q) ≤
      σ * phi b * ∫ x, |H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - A.indicator 1 x| *
        min |⟪u, x⟫ - b| (8 * (1 + b)) ∂γ[n] := by
    have hs : 0 < 1 + b := by linarith
    have h1 := mul_le_mul_of_nonneg_left hα hp0
    have h2 := mul_le_mul_of_nonneg_right hmills (le_trans (mul_nonneg (by linarith)
      (add_nonneg hP0 hQ0)) hα)
    have h3 : (1 - normalCdf b) * ((γ[n]).real P +
        (γ[n]).real Q) * (8 * (1 + b)) ≤
        2 * phi b / (1 + b) * ∫ x, |H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
          A.indicator 1 x| * min |⟪u, x⟫ - b| (8 * (1 + b))
          ∂γ[n] := by nlinarith
    rw [← le_div_iff₀ (by positivity)] at h3
    refine h3.trans (le_of_eq ?_)
    rw [← hσd]
    field_simp
    ring
  have hSH' : ∫ x, H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
      ornsteinUhlenbeck σ (H.indicator 1) x ∂γ[n] =
      halfSpaceNoiseStability σ (1 - normalCdf b) := hSH
  linarith [mul_le_mul_of_nonneg_left hD1 (zero_le_two : (0 : ℝ) ≤ 2)]

end B0070
