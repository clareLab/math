module

public import B0142.Expansion.Limits
public import B0142.Information.Formula
public import B0142.OneDim.Taylor
public import B0142.Sharp.Covariance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → Fin n} {m : Fin n → ℝ}

theorem marginalDensity_comp_label (hB : Measurable B) (hBm : ∀ i, P.real (B ⁻¹' {i}) = m i)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    marginalDensity P (fun ω ↦ x (B ω)) y = ∑ i, m i * likelihoodRatio (x i) y := by
  unfold marginalDensity
  rw [integral_comp_label hB (fun i ↦ likelihoodRatio (x i) y)]
  simp_rw [hBm, smul_eq_mul]

theorem likelihood_comp_label (hB : Measurable B) (hBm : ∀ i, P.real (B ⁻¹' {i}) = m i)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (y : EuclideanSpace ℝ (Fin d)) :
    likelihood P (fun ω ↦ x (B ω)) ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y =
      m i * likelihoodRatio (x i) y := by
  unfold likelihood
  calc ∫ ω, (B ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω * likelihoodRatio (x (B ω)) y ∂P =
        ∫ ω, (if B ω = i then likelihoodRatio (x (B ω)) y else 0) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases h : B ω = i <;> simp [h])
    _ = ∑ j, P.real (B ⁻¹' {j}) • (if j = i then likelihoodRatio (x j) y else 0) :=
        integral_comp_label hB (fun j ↦ if j = i then likelihoodRatio (x j) y else 0)
    _ = m i * likelihoodRatio (x i) y := by simp [hBm]

theorem continuous_atomicMixture_density (m : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous fun y ↦ ∑ i, m i * likelihoodRatio (x i) y :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    (continuous_likelihoodRatio.comp (continuous_const.prodMk continuous_id))

theorem atomicMixture_density_bounds (hm : ∀ i, 0 ≤ m i) (hm1 : ∑ i, m i = 1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    exp (-((∑ i, ‖x i‖) * ‖y‖) - (∑ i, ‖x i‖) ^ 2 / 2) ≤
        ∑ i, m i * likelihoodRatio (x i) y ∧
      ∑ i, m i * likelihoodRatio (x i) y ≤ exp ((∑ i, ‖x i‖) * ‖y‖) := by
  set R := ∑ i, ‖x i‖ with hR
  have hxR : ∀ i, ‖x i‖ ≤ R := fun i ↦
    Finset.single_le_sum (f := fun i ↦ ‖x i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hy := norm_nonneg y
  have hlo : ∀ i, exp (-(R * ‖y‖) - R ^ 2 / 2) ≤ likelihoodRatio (x i) y := fun i ↦ by
    unfold likelihoodRatio
    refine exp_le_exp.2 ?_
    have h1 := neg_abs_le ⟪x i, y⟫
    have h2 := abs_real_inner_le_norm (x i) y
    have h3 := mul_le_mul_of_nonneg_right (hxR i) hy
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (hxR i) 2
    linarith
  have hhi : ∀ i, likelihoodRatio (x i) y ≤ exp (R * ‖y‖) := fun i ↦ by
    unfold likelihoodRatio
    refine exp_le_exp.2 ?_
    have h2 := real_inner_le_norm (x i) y
    have h3 := mul_le_mul_of_nonneg_right (hxR i) hy
    nlinarith [sq_nonneg ‖x i‖]
  constructor
  · calc exp (-(R * ‖y‖) - R ^ 2 / 2) = ∑ i, m i * exp (-(R * ‖y‖) - R ^ 2 / 2) := by
          rw [← Finset.sum_mul, hm1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlo i) (hm i)
  · calc ∑ i, m i * likelihoodRatio (x i) y ≤ ∑ i, m i * exp (R * ‖y‖) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hhi i) (hm i)
      _ = exp (R * ‖y‖) := by rw [← Finset.sum_mul, hm1, one_mul]

theorem integrable_divergence_atomicMixture (hm : ∀ i, 0 ≤ m i) (hm1 : ∑ i, m i = 1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ klFun (∑ i, m i * likelihoodRatio (x i) y))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      Integrable (fun y ↦ ∑ i, m i * likelihoodRatio (x i) y - 1 -
        log (∑ i, m i * likelihoodRatio (x i) y)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set R := ∑ i, ‖x i‖ with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hc := continuous_atomicMixture_density m x
  have hb := atomicMixture_density_bounds hm hm1 x
  have hpos : ∀ y, 0 < ∑ i, m i * likelihoodRatio (x i) y := fun y ↦
    (exp_pos _).trans_le (hb y).1
  have he : ∀ b : ℝ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ exp (b * ‖y‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun b ↦ by
    simpa using integrable_one_add_pow_mul_exp (d := d) 0 b
  have hn : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa using integrable_pow_norm (E := EuclideanSpace ℝ (Fin d)) 1
  constructor
  · refine (((he (2 * R)).const_mul 2).add (integrable_const 2)).mono'
      (continuous_klFun.comp hc).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have h0 := klFun_nonneg (hpos y).le
    have h1 := klFun_le_sq (hpos y).le
    have h2 := (hb y).2
    have h3 : exp ((∑ i, ‖x i‖) * ‖y‖) ^ 2 = exp (2 * R * ‖y‖) := by
      rw [← exp_nat_mul, hR]
      push_cast
      ring_nf
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [Pi.add_apply]
    have h4 := pow_le_pow_left₀ (hpos y).le h2 2
    nlinarith [sq_nonneg (∑ i, m i * likelihoodRatio (x i) y + 1)]
  · refine ((he R).add ((hn.const_mul R).add (integrable_const (R ^ 2 / 2)))).mono'
      ((hc.measurable.sub_const 1).sub (measurable_log.comp hc.measurable)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    set s := ∑ i, m i * likelihoodRatio (x i) y with hs
    have h0 : 0 ≤ s - 1 - log s := by
      have := log_le_sub_one_of_pos (hpos y)
      linarith
    have hl : -(R * ‖y‖) - R ^ 2 / 2 ≤ log s := by
      rw [← log_exp (-(R * ‖y‖) - R ^ 2 / 2)]
      exact log_le_log (exp_pos _) (hb y).1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [Pi.add_apply]
    have h2 := (hb y).2
    linarith [mul_comm R ‖y‖]

variable {G : Ω → EuclideanSpace ℝ (Fin d)}

theorem klDiv_atomicMixture_eq (hB : Measurable B) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G B P)
    (hBm : ∀ i, P.real (B ⁻¹' {i}) = m i) (hm : ∀ i, 0 ≤ m i) (hm1 : ∑ i, m i = 1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    klDiv (P.map fun ω ↦ x (B ω) + G ω) (stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ENNReal.ofReal (∫ y, klFun (∑ i, m i * likelihoodRatio (x i) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      klDiv (stdGaussian (EuclideanSpace ℝ (Fin d))) (P.map fun ω ↦ x (B ω) + G ω) =
        ENNReal.ofReal (∫ y, (∑ i, m i * likelihoodRatio (x i) y - 1 -
          log (∑ i, m i * likelihoodRatio (x i) y)) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨h1, h2⟩ := klDiv_map_add_eq (T := B) (χ := x) hB hG Measurable.of_discrete hGlaw hind
  have hS := marginalDensity_comp_label hB hBm x
  have hpos : ∀ y, 0 < ∑ i, m i * likelihoodRatio (x i) y := fun y ↦
    (exp_pos _).trans_le (atomicMixture_density_bounds hm hm1 x y).1
  obtain ⟨hi1, hi2⟩ := integrable_divergence_atomicMixture hm hm1 x
  simp_rw [hS] at h1 h2
  rw [h1, h2, ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun y ↦ klFun_nonneg
    (hpos y).le), ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun y ↦ by
      have := log_le_sub_one_of_pos (hpos y)
      simp only [Pi.zero_apply]
      linarith)]
  exact ⟨rfl, rfl⟩

theorem mutualInformation_atomicMixture_eq (hB : Measurable B) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G B P)
    (hBm : ∀ i, P.real (B ⁻¹' {i}) = m i) (hm : ∀ i, 0 < m i)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    mutualInformation P B (fun ω ↦ x (B ω) + G ω) = ∫⁻ y, ENNReal.ofReal (∑ i, m i *
      (∑ j, m j * likelihoodRatio (x j) y) * klFun (likelihoodRatio (x i) y /
        ∑ j, m j * likelihoodRatio (x j) y)) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hX : Measurable fun ω ↦ x (B ω) := Measurable.of_discrete.comp hB
  have hind' : IndepFun G (fun ω ↦ (B ω, x (B ω))) P :=
    hind.comp measurable_id (Measurable.of_discrete : Measurable fun b : Fin n ↦ (b, x b))
  have hpos : ∀ i, 0 < P.real (B ⁻¹' {i}) := fun i ↦ by rw [hBm]; exact hm i
  have h := mutualInformation_label_eq hB hX hG hGlaw hind' hpos
  have hS := marginalDensity_comp_label hB hBm x
  have hL := likelihood_comp_label hB hBm x
  have hS0 : ∀ y, 0 < ∑ j, m j * likelihoodRatio (x j) y := fun y ↦ by
    rw [← hS]
    exact marginalDensity_pos hX y
  simp_rw [hS, hL, hBm] at h
  have e : ∀ i y, m i * likelihoodRatio (x i) y / (m i * ∑ j, m j * likelihoodRatio (x j) y) =
      likelihoodRatio (x i) y / ∑ j, m j * likelihoodRatio (x j) y := fun i y ↦
    mul_div_mul_left _ _ (hm i).ne'
  simp_rw [e] at h
  have hmeas : ∀ i, Measurable fun y ↦ ENNReal.ofReal (m i *
      (∑ j, m j * likelihoodRatio (x j) y) * klFun (likelihoodRatio (x i) y /
        ∑ j, m j * likelihoodRatio (x j) y)) := fun i ↦
    ((continuous_const.mul (continuous_atomicMixture_density m x)).mul (continuous_klFun.comp
      ((continuous_likelihoodRatio.comp (continuous_const.prodMk continuous_id)).div
        (continuous_atomicMixture_density m x) fun y ↦ (hS0 y).ne'))).measurable.ennreal_ofReal
  refine h.trans ?_
  rw [← lintegral_finsetSum _ fun i _ ↦ hmeas i]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hm i).le (hS0 y).le)
    (klFun_nonneg (div_nonneg (likelihoodRatio_pos _ _).le (hS0 y).le))]

end B0142
