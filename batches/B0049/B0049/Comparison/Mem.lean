module

public import B0049.Comparison.Moments
public import B0049.OneDim.Ratio

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

theorem integral_Ioi_mul_phi_scaled {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ) :
    ∫ t in Ioi 0, F (a * t) * (2 * a * phi (a * t)) = 2 * ∫ u in Ioi 0, F u * phi u := by
  have h := integral_comp_mul_left_Ioi (fun u ↦ F u * phi u) 0 ha
  rw [mul_zero, smul_eq_mul] at h
  have e : ∫ t in Ioi 0, F (a * t) * (2 * a * phi (a * t)) =
      2 * a * ∫ t in Ioi 0, F (a * t) * phi (a * t) := by
    rw [← integral_const_mul]
    congr 1
    ext t
    ring
  rw [e, h]
  field_simp

theorem integral_mills_scaled {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    ∫ t in Ioi 0, mills (L * t) * (2 * (√(π / 2) * L / c) * phi (√(π / 2) * L / c * t)) =
      ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 := by
  set a := √(π / 2) * L / c
  have hκ := sqrt_pi_div_two_pos
  have ha : 0 < a := by positivity
  rw [integral_gaussianReal_eq, integral_even (f := fun z ↦ phi z • mills (c / √(π / 2) * |z|))
    (fun z ↦ by simp [phi_neg])]
  have h := integral_Ioi_mul_phi_scaled ha (fun u ↦ mills (c / √(π / 2) * u))
  have e1 : ∀ t, c / √(π / 2) * (a * t) = L * t := by
    intro t
    simp only [a]
    field_simp
  simp only [e1] at h
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  simp only [smul_eq_mul, abs_of_pos (show (0 : ℝ) < z from hz)]
  ring

theorem integrable_pow_mul_phi_scaled (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t ↦ t ^ k * phi (a * t)) := by
  have h := ((integrable_pow_mul_phi k).comp_mul_left' ha.ne').const_mul (a ^ k)⁻¹
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  simp only [mul_pow]
  field_simp

theorem integral_Ioi_pow_mul_phi_scaled {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi 0, 2 * a * phi (a * t) = 1 ∧
      ∫ t in Ioi 0, t * (2 * a * phi (a * t)) = 2 * phi 0 / a ∧
      ∫ t in Ioi 0, t ^ 2 * (2 * a * phi (a * t)) = 1 / a ^ 2 := by
  have h0 := integral_Ioi_mul_phi_scaled ha (fun _ ↦ 1)
  have h1 := integral_Ioi_mul_phi_scaled ha (fun u ↦ a⁻¹ * u)
  have h2 := integral_Ioi_mul_phi_scaled ha (fun u ↦ (a⁻¹) ^ 2 * u ^ 2)
  simp only [one_mul] at h0
  refine ⟨by rw [h0, integral_Ioi_phi_zero]; norm_num, ?_, ?_⟩
  · have e : ∀ t, a⁻¹ * (a * t) = t := fun t ↦ by field_simp
    simp only [e] at h1
    rw [h1]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_Ioi_mul_phi]
    field_simp
  · have e : ∀ t, a⁻¹ ^ 2 * (a * t) ^ 2 = t ^ 2 := fun t ↦ by field_simp
    simp only [e] at h2
    rw [h2]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_Ioi_sq_mul_phi, zero_mul, zero_add, tail_zero]
    field_simp

theorem exp_mul_phi_scaled (a t : ℝ) :
    exp (-(1 - a ^ 2) * t ^ 2 / 2) * phi (a * t) = phi t := by
  simp only [phi]
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

theorem logConcaveOn_exp_quad {b : ℝ} (hb : 0 ≤ b) :
    LogConcaveOn univ (fun t : ℝ ↦ exp (-b * t ^ 2 / 2)) := by
  refine logConcaveOn_exp fun x _ y _ l hl0 hl1 ↦ ?_
  simp only [smul_eq_mul]
  have h1 : 0 ≤ l * (1 - l) * (x - y) ^ 2 := by
    have := mul_pos hl0 (sub_pos.2 hl1)
    positivity
  have h2 : 0 ≤ b * (l * (1 - l) * (x - y) ^ 2) := mul_nonneg hb h1
  nlinarith

theorem mills_comparison_one_dim {g : ℝ → ℝ} (hg : LogConcaveOn univ g) (hgm : Monotone g)
    (hg1 : ∀ t, g t ≤ 1) (hgneg : ∀ t, t < 0 → g t = 0) {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hM0 : 0 < ∫ t, phi t * g t)
    (hfoc : L * ∫ t, t ^ 2 * (phi t * g t) = c * ∫ t, t * (phi t * g t)) :
    ∫ t, phi t * (mills (L * t) * g t) ≤
      (∫ t, phi t * g t) * ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 := by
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
  set q₂ : ℝ → ℝ := fun t ↦ 1 / (2 * a * M0) * (exp (-(1 - a ^ 2) * t ^ 2 / 2) * g t)
  have hq₂ρ : ∀ t, q₂ t * ρ0 t = phi t * g t / M0 := by
    intro t
    have h := exp_mul_phi_scaled a t
    simp only [q₂, ρ0]
    have ha' : a ≠ 0 := ha.ne'
    have hM : M0 ≠ 0 := hM0.ne'
    rw [← h]
    field_simp
  have hq₂lc : LogConcaveOn (Ioi 0) q₂ :=
    (((logConcaveOn_exp_quad hb).mul hg).const_mul (by positivity)).mono (subset_univ _)
  have hHconv : ConvexOn ℝ (Ioi 0) (fun t ↦ mills (L * t)) := by
    refine ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
    have := convexOn_mills.2 (mem_univ (L * x)) (mem_univ (L * y)) hu hv huv
    simp only [smul_eq_mul] at this ⊢
    rw [show L * (u * x + v * y) = u * (L * x) + v * (L * y) by ring]
    exact this
  have hHanti : AntitoneOn (fun t ↦ mills (L * t)) (Ioi 0) := fun x _ y _ hxy ↦
    antitone_mills (mul_le_mul_of_nonneg_left hxy hL.le)
  have hHm : Measurable (fun t ↦ mills (L * t)) :=
    antitone_mills.measurable.comp (measurable_const.mul measurable_id)
  have hHb : ∀ t, 0 < t → |mills (L * t)| ≤ κ := fun t ht ↦ by
    rw [abs_of_pos (mills_pos _)]
    exact mills_le (mul_nonneg hL.le ht.le)
  have hHi : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioi 0) → Measurable f →
      IntegrableOn (fun t ↦ mills (L * t) * f t) (Ioi 0) := by
    intro f hf hfm
    refine (hf.norm.const_mul κ).mono' (hHm.mul hfm).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hHb t ht) (abs_nonneg _)
  have hρ0m : Measurable ρ0 := by
    exact (measurable_phi.comp (measurable_const.mul measurable_id)).const_mul _
  have hfm : Measurable (fun t ↦ phi t * g t / M0) := (measurable_phi.mul hgmeas).div_const _
  have hcr := single_crossing_of_logConcave (I := Ioi 0) ordConnected_Ioi (ρ := ρ0) (q := q₂)
    (H := fun t ↦ mills (L * t)) (fun t _ ↦ hρ0pos t) hq₂lc hHconv
    ((hρ0i 0).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
    ((((hint 0).div_const M0).integrableOn).congr_fun (fun t _ ↦ by
      simp only [hq₂ρ, pow_zero, one_mul]) measurableSet_Ioi)
    ((hρ0i 1).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
    ((((hint 1).div_const M0).integrableOn).congr_fun (fun t _ ↦ by
      simp only [hq₂ρ, pow_one]; ring) measurableSet_Ioi)
    (hHi ((hρ0i 0).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi) hρ0m)
    ((hHi (((hint 0).div_const M0).integrableOn.congr_fun (fun t _ ↦ by
      simp only [pow_zero, one_mul]) measurableSet_Ioi) hfm).congr_fun (fun t _ ↦ by
        simp only [hq₂ρ]) measurableSet_Ioi)
    (by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ hq₂ρ t), integral_div, ← hM0',
        div_self hM0.ne', hr0])
    (Or.inr ⟨by
      have e1 : ∫ t in Ioi 0, t * ρ0 t = μ0 := hr1
      have e2 : ∫ t in Ioi 0, t * (q₂ t * ρ0 t) = M1 / M0 := by
        rw [hM1', ← integral_div]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [hq₂ρ t]
        ring
      rw [e1, e2]
      exact hμM, hHanti⟩)
  have e3 : ∫ t in Ioi 0, mills (L * t) * ρ0 t =
      ∫ z, mills (c / κ * |z|) ∂gaussianReal 0 1 := integral_mills_scaled hL hc
  rw [e3, setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by rw [hq₂ρ t])] at hcr
  have e4 : ∫ t, phi t * (mills (L * t) * g t) =
      M0 * ∫ t in Ioi 0, mills (L * t) * (phi t * g t / M0) := by
    rw [← integral_const_mul]
    have := hR (fun t ↦ mills (L * t))
    rw [show (fun t ↦ phi t * (mills (L * t) * g t)) =
      fun t ↦ mills (L * t) * (phi t * g t) by ext t; ring, this]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    field_simp
  rw [e4]
  exact mul_le_mul_of_nonneg_left hcr hM0.le

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem mills_comparison_of_mem {F : Set H} (hFc : IsClosed F) (hFconv : Convex ℝ F)
    (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {v : H} {c : ℝ} (hc0 : 0 < c)
    (ha : 0 < stdGaussian H F) (hb : ∀ y ∈ F, 0 ≤ ⟪v, y⟫) (hv0 : v ≠ 0) (hvF : v ∈ F)
    (hfoc : ∫ y in F, (⟪v, y⟫ - c) * ⟪v, y⟫ ∂stdGaussian H = 0) :
    ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H ≤
      (stdGaussian H F).toReal * ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1 := by
  set L := ‖v‖ with hLdef
  have hL : 0 < L := norm_pos_iff.2 hv0
  set e := L⁻¹ • v with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL.ne']
  have hve : v = L • e := by
    rw [hedef, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hinner : ∀ y, ⟪v, y⟫ = L * ⟪e, y⟫ := fun y ↦ by
    rw [hve, real_inner_smul_left]
  have heF : e ∈ F := hFcone v hvF _ (inv_nonneg.2 hL.le)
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
    have h3 : L * (L * (∫ t, t ^ 2 * (phi t * sectionMass F e t)) -
        c * ∫ t, t * (phi t * sectionMass F e t)) = 0 := by
      linear_combination hfoc
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hL.ne'
    · linarith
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
  have hfin := mills_comparison_one_dim (logConcave_sectionMass hFconv hFc e)
    (sectionMass_mono hFconv hFcone heF) (sectionMass_le_one F e)
    (fun t ht ↦ sectionMass_neg he hepos ht) hL hc0 hM0 hfoc'
  rw [hmain, section_mass hFc he]
  exact hfin

end B0049
