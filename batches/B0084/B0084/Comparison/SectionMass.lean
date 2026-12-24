module

public import B0049.Comparison.Mem

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set B0049
open scoped RealInnerProductSpace

theorem mean_bounds_of_logConcave {g : ℝ → ℝ} (hg : LogConcaveOn univ g) (hgm : Monotone g)
    (hg1 : ∀ t, g t ≤ 1) (hgneg : ∀ t, t < 0 → g t = 0) {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hM0 : 0 < ∫ t, phi t * g t)
    (hfoc : L * ∫ t, t ^ 2 * (phi t * g t) = c * ∫ t, t * (phi t * g t)) :
    √(π / 2) * L / c ≤ 1 ∧
      2 * phi 0 / (√(π / 2) * L / c) ≤ (∫ t, t * (phi t * g t)) / ∫ t, phi t * g t := by
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ hg.1 t (mem_univ t)
  have hgmeas : Measurable g := hgm.measurable
  have hκ := sqrt_pi_div_two_pos
  set κ := √(π / 2)
  set M0 := ∫ t, phi t * g t
  set M1 := ∫ t, t * (phi t * g t)
  set M2 := ∫ t, t ^ 2 * (phi t * g t)
  have hint := integrable_pow_mul_phi_mul hgmeas hg0 hg1
  have hM1 : 0 < M1 := (second_moment_le_of_logConcave hg hg1 hgneg hM0).1
  have hR := integral_eq_Ioi_of_neg hgneg
  have hM0' : M0 = ∫ t in Ioi 0, phi t * g t := by
    have := hR (fun _ ↦ 1)
    simp only [one_mul] at this
    exact this
  have hM1' : M1 = ∫ t in Ioi 0, t * (phi t * g t) := hR (fun t ↦ t)
  have hM2' : M2 = ∫ t in Ioi 0, t ^ 2 * (phi t * g t) := hR (fun t ↦ t ^ 2)
  have hφ0 : 0 < phi 0 := phi_pos 0
  have hκφ : 2 * √(π / 2) * phi 0 = 1 := by
    rw [← sqrt_two_pi_eq]
    exact sqrt_two_pi_mul_phi_zero
  have hκM : κ ≤ M2 / M1 := by
    have hm := mean_le_of_monotone_ratio (I := Ioi 0) (ρ₁ := fun t ↦ t * phi t) (r := g)
      (D := fun t ↦ t)
      measurableSet_Ioi (fun t ht ↦ mul_nonneg (le_of_lt ht) (phi_nonneg t))
      (hgm.monotoneOn _) (monotone_id.monotoneOn _)
      ((integrable_pow_mul_phi 1).integrableOn.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
      ((hint 1).integrableOn.congr_fun (fun t _ ↦ by simp only; ring) measurableSet_Ioi)
      ((integrable_pow_mul_phi 2).integrableOn.congr_fun (fun t _ ↦ by simp only; ring)
        measurableSet_Ioi)
      ((hint 2).integrableOn.congr_fun (fun t _ ↦ by simp only; ring) measurableSet_Ioi)
      (by rw [show (fun t ↦ t * phi t) = fun t ↦ t * phi t from rfl, integral_Ioi_mul_phi]
          exact hφ0)
      (by
        have h : ∫ t in Ioi 0, g t * (t * phi t) = M1 := by
          rw [hM1']
          congr 1
          ext t
          ring
        rw [h]
        exact hM1)
    have e1 : ∫ t in Ioi 0, t * (t * phi t) = 1 / 2 := by
      have h := integral_Ioi_sq_mul_phi 0
      rw [zero_mul, zero_add, tail_zero] at h
      rw [← h]
      congr 1
      ext t
      ring
    have e2 : ∫ t in Ioi 0, t * (g t * (t * phi t)) = M2 := by
      rw [hM2']
      congr 1
      ext t
      ring
    have e3 : ∫ t in Ioi 0, g t * (t * phi t) = M1 := by
      rw [hM1']
      congr 1
      ext t
      ring
    rw [e1, integral_Ioi_mul_phi, e2, e3] at hm
    have : κ = 1 / 2 / phi 0 := by
      field_simp
      linarith
    rw [this]
    exact hm
  have hcL : M2 / M1 = c / L := by
    field_simp
    linarith
  set a := κ * L / c
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [div_le_one hc]
    rw [hcL, le_div_iff₀ hL] at hκM
    linarith
  have hb : 0 ≤ 1 - a ^ 2 := by nlinarith
  obtain ⟨hr0, hr1, hr2⟩ := integral_Ioi_pow_mul_phi_scaled ha
  set ρ0 : ℝ → ℝ := fun t ↦ 2 * a * phi (a * t)
  have hρ0pos : ∀ t, 0 < ρ0 t := fun t ↦ by positivity [phi_pos (a * t)]
  have hρ0i : ∀ k : ℕ, IntegrableOn (fun t ↦ t ^ k * ρ0 t) (Ioi 0) := fun k ↦
    (((integrable_pow_mul_phi_scaled k ha).const_mul (2 * a)).congr
      (ae_of_all _ fun t ↦ by simp only [ρ0]; ring)).integrableOn
  set μ0 := 2 * phi 0 / a
  have hμ0 : 0 < μ0 := by positivity
  have hμM : μ0 ≤ M1 / M0 := by
    set q : ℝ → ℝ := fun t ↦ μ0 / (2 * a * M1) * (exp (-(1 - a ^ 2) * t ^ 2 / 2) * g t)
    set ρ : ℝ → ℝ := fun t ↦ t * ρ0 t / μ0
    have hqρ : ∀ t, q t * ρ t = t * (phi t * g t) / M1 := by
      intro t
      have h := exp_mul_phi_scaled a t
      simp only [q, ρ, ρ0]
      have hμ : μ0 ≠ 0 := hμ0.ne'
      have ha' : a ≠ 0 := ha.ne'
      have hM : M1 ≠ 0 := hM1.ne'
      rw [← h]
      field_simp
    have hqlc : LogConcaveOn (Ioi 0) q :=
      (((logConcaveOn_exp_quad hb).mul hg).const_mul (by positivity)).mono (subset_univ _)
    have hcr := single_crossing_of_logConcave (I := Ioi 0) ordConnected_Ioi (ρ := ρ) (q := q)
      (H := fun t ↦ t⁻¹) (fun t ht ↦ by
        have : (0 : ℝ) < t := ht
        simp only [ρ]
        exact div_pos (mul_pos this (hρ0pos t)) hμ0) hqlc
      ((convexOn_zpow (-1)).congr fun x _ ↦ by simp)
      (IntegrableOn.congr_fun ((hρ0i 1).div_const μ0)
        (fun t _ ↦ by simp only [ρ, pow_one]) measurableSet_Ioi)
      ((((hint 1).div_const M1).integrableOn).congr_fun (fun t _ ↦ by
        simp only [hqρ, pow_one]) measurableSet_Ioi)
      (IntegrableOn.congr_fun ((hρ0i 2).div_const μ0)
        (fun t _ ↦ by simp only [ρ]; ring) measurableSet_Ioi)
      ((((hint 2).div_const M1).integrableOn).congr_fun (fun t _ ↦ by
        simp only [hqρ]; ring) measurableSet_Ioi)
      (IntegrableOn.congr_fun ((hρ0i 0).div_const μ0) (fun t ht ↦ by
        have : (t : ℝ) ≠ 0 := ne_of_gt ht
        simp only [ρ]
        field_simp) measurableSet_Ioi)
      ((((hint 0).div_const M1).integrableOn).congr_fun (fun t ht ↦ by
        have : (t : ℝ) ≠ 0 := ne_of_gt ht
        simp only [hqρ]
        field_simp) measurableSet_Ioi)
      (by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ hqρ t)]
        simp only [ρ]
        rw [integral_div, integral_div, ← hM1', hr1]
        simp only [μ0]
        rw [div_self hM1.ne', div_self hμ0.ne'])
      (Or.inl (by
        have e1 : ∫ t in Ioi 0, t * (q t * ρ t) = M2 / M1 := by
          rw [hM2', ← integral_div]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [hqρ t]
          ring
        have e2 : ∫ t in Ioi 0, t * ρ t = 1 / a ^ 2 / μ0 := by
          simp only [ρ]
          rw [← hr2, ← integral_div]
          congr 1
          ext t
          ring
        rw [e1, e2, hcL]
        simp only [μ0, a]
        field_simp
        linarith [hκφ]))
    have e1 : ∫ t in Ioi 0, t⁻¹ * (q t * ρ t) = M0 / M1 := by
      rw [hM0', ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have : (t : ℝ) ≠ 0 := ne_of_gt ht
      simp only [hqρ]
      field_simp
    have e2 : ∫ t in Ioi 0, t⁻¹ * ρ t = 1 / μ0 := by
      rw [← hr0, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have : (t : ℝ) ≠ 0 := ne_of_gt ht
      simp only [ρ, ρ0]
      field_simp
    rw [e1, e2, div_le_div_iff₀ hM1 hμ0] at hcr
    rw [le_div_iff₀ hM0]
    linarith
  exact ⟨ha1, hμM⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem setIntegral_mills_eq_sectionMass {F : Set H} (hFc : IsClosed F)
    (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {v : H} {c : ℝ} (ha : 0 < stdGaussian H F)
    (hb : ∀ y ∈ F, 0 ≤ ⟪v, y⟫) (hv0 : v ≠ 0) (hvF : v ∈ F)
    (hfoc : ∫ y in F, (⟪v, y⟫ - c) * ⟪v, y⟫ ∂stdGaussian H = 0) {e : H} (hedef : e = ‖v‖⁻¹ • v) :
    ‖e‖ = 1 ∧ e ∈ F ∧ (∀ y ∈ F, 0 ≤ ⟪e, y⟫) ∧ 0 < ∫ t, phi t * sectionMass F e t ∧
      ‖v‖ * ∫ t, t ^ 2 * (phi t * sectionMass F e t) =
        c * ∫ t, t * (phi t * sectionMass F e t) ∧
      ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H =
        ∫ t, phi t * (mills (‖v‖ * t) * sectionMass F e t) := by
  set L := ‖v‖
  have hL : 0 < L := norm_pos_iff.2 hv0
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL.ne']
  have hve : v = L • e := by
    rw [hedef, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hinner : ∀ y, ⟪v, y⟫ = L * ⟪e, y⟫ := fun y ↦ by
    rw [hve, real_inner_smul_left]
  have heF : e ∈ F := by
    rw [hedef]
    exact hFcone v hvF _ (inv_nonneg.2 hL.le)
  have hepos : ∀ y ∈ F, 0 ≤ ⟪e, y⟫ := fun y hy ↦ by
    have h := hb y hy
    rw [hinner] at h
    exact (mul_nonneg_iff_of_pos_left hL).1 h
  have hM0 : 0 < ∫ t, phi t * sectionMass F e t := by
    rw [← section_mass hFc he]
    exact ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
  have hI1 : IntegrableOn (fun y ↦ ⟪e, y⟫) F (stdGaussian H) := by
    have h := (integrable_inner_pow e 1).integrableOn (s := F)
    simpa using h
  have hI2 : IntegrableOn (fun y ↦ ⟪e, y⟫ ^ 2) F (stdGaussian H) :=
    (integrable_inner_pow e 2).integrableOn
  have hexp : ∫ y in F, (⟪v, y⟫ - c) * ⟪v, y⟫ ∂stdGaussian H =
      L ^ 2 * (∫ y in F, ⟪e, y⟫ ^ 2 ∂stdGaussian H) -
        c * L * (∫ y in F, ⟪e, y⟫ ∂stdGaussian H) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hI2.const_mul _) (hI1.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hinner]
    ring
  have h2 := section_moments hFc he 2
  have h1 := section_moments hFc he 1
  simp only [pow_one] at h1
  rw [hexp, h2, h1] at hfoc
  have hfoc' : L * ∫ t, t ^ 2 * (phi t * sectionMass F e t) =
      c * ∫ t, t * (phi t * sectionMass F e t) := by
    refine mul_left_cancel₀ hL.ne' ?_
    linear_combination hfoc
  have hψm : Measurable (fun t : ℝ ↦ mills (L * max t 0)) :=
    antitone_mills.measurable.comp (measurable_const.mul (measurable_id.max measurable_const))
  have hψ : Integrable (fun x ↦ mills (L * max ⟪e, x⟫ 0)) (stdGaussian H) := by
    refine Integrable.of_bound
      (hψm.comp (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
      (√(π / 2)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mills_pos _).le]
    exact mills_le (mul_nonneg hL.le (le_max_right _ _))
  have hmain : ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H =
      ∫ t, phi t * (mills (L * t) * sectionMass F e t) := by
    have h := setIntegral_comp_inner_eq hFc he (ψ := fun t ↦ mills (L * max t 0)) hψ
    calc ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H
        = ∫ y in F, mills (L * max ⟪e, y⟫ 0) ∂stdGaussian H := by
          refine setIntegral_congr_fun hFc.measurableSet fun y hy ↦ ?_
          rw [max_eq_left (hepos y hy), hinner]
      _ = ∫ t, phi t * (mills (L * max t 0) * sectionMass F e t) := h
      _ = ∫ t, phi t * (mills (L * t) * sectionMass F e t) := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          beta_reduce
          rcases lt_or_ge t 0 with ht | ht
          · rw [sectionMass_neg he hepos ht]
            simp
          · rw [max_eq_left ht]
  exact ⟨he, heF, hepos, hM0, hfoc', hmain⟩

end B0084
