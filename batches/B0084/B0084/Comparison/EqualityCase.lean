module

public import B0084.Comparison.NotMemStrict
public import B0084.Comparison.SectionMass
public import B0084.OneDim.StrictCrossing

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0049
open scoped RealInnerProductSpace

theorem exists_pos_le_of_integral_mills_eq {g : ℝ → ℝ} (hg : LogConcaveOn univ g)
    (hgm : Monotone g) (hg1 : ∀ t, g t ≤ 1) (hgneg : ∀ t, t < 0 → g t = 0) {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hM0 : 0 < ∫ t, phi t * g t)
    (hfoc : L * ∫ t, t ^ 2 * (phi t * g t) = c * ∫ t, t * (phi t * g t))
    (heq : ∫ t, phi t * (mills (L * t) * g t) =
      (∫ t, phi t * g t) * ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1) :
    ∃ δ > 0, ∀ t, 0 < t → δ ≤ g t := by
  obtain ⟨ha1, hμM⟩ := mean_bounds_of_logConcave hg hgm hg1 hgneg hL hc hM0 hfoc
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ hg.1 t (mem_univ t)
  have hgmeas : Measurable g := hgm.measurable
  set κ := √(π / 2)
  set M0 := ∫ t, phi t * g t
  set M1 := ∫ t, t * (phi t * g t)
  have hint := integrable_pow_mul_phi_mul hgmeas hg0 hg1
  have hR := integral_eq_Ioi_of_neg hgneg
  have hM0' : M0 = ∫ t in Ioi 0, phi t * g t := by simpa using hR (fun _ ↦ 1)
  have hM1' : M1 = ∫ t in Ioi 0, t * (phi t * g t) := hR (fun t ↦ t)
  set a := κ * L / c
  have ha : 0 < a := div_pos (mul_pos sqrt_pi_div_two_pos hL) hc
  have hb : 0 ≤ 1 - a ^ 2 := by nlinarith
  obtain ⟨hr0, hr1, -⟩ := integral_Ioi_pow_mul_phi_scaled ha
  set ρ0 : ℝ → ℝ := fun t ↦ 2 * a * phi (a * t)
  have hρ0pos : ∀ t, 0 < ρ0 t := fun t ↦ by positivity [phi_pos (a * t)]
  have hρ0i : ∀ k : ℕ, IntegrableOn (fun t ↦ t ^ k * ρ0 t) (Ioi 0) := fun k ↦
    (((integrable_pow_mul_phi_scaled k ha).const_mul (2 * a)).congr
      (ae_of_all _ fun t ↦ by simp only [ρ0]; ring)).integrableOn
  set μ0 := 2 * phi 0 / a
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
  have hHconv : StrictConvexOn ℝ (Ioi 0) (fun t ↦ mills (L * t)) := by
    refine ⟨convex_Ioi 0, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
    have hLxy : L * x ≠ L * y := fun h ↦ hxy (mul_left_cancel₀ hL.ne' h)
    have := strictConvexOn_mills.2 (mem_univ (L * x)) (mem_univ (L * y)) hLxy hu hv huv
    simp only [smul_eq_mul] at this ⊢
    rw [show L * (u * x + v * y) = u * (L * x) + v * (L * y) by ring]
    exact this
  have hHanti : StrictAntiOn (fun t ↦ mills (L * t)) (Ioi 0) := fun x _ y _ hxy ↦
    strictAnti_mills (mul_lt_mul_of_pos_left hxy hL)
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
  have hρ0m : Measurable ρ0 :=
    (measurable_phi.comp (measurable_const.mul measurable_id)).const_mul _
  have hfm : Measurable (fun t ↦ phi t * g t / M0) := (measurable_phi.mul hgmeas).div_const _
  have e3 : ∫ t in Ioi 0, mills (L * t) * ρ0 t =
      ∫ z, mills (c / κ * |z|) ∂gaussianReal 0 1 := integral_mills_scaled hL hc
  have e4 : ∫ t, phi t * (mills (L * t) * g t) =
      M0 * ∫ t in Ioi 0, mills (L * t) * (phi t * g t / M0) := by
    rw [← integral_const_mul]
    have := hR (fun t ↦ mills (L * t))
    rw [show (fun t ↦ phi t * (mills (L * t) * g t)) =
      fun t ↦ mills (L * t) * (phi t * g t) by ext t; ring, this]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    field_simp
  have hq1 := ae_eq_one_of_crossing (I := Ioi 0) ordConnected_Ioi (ρ := ρ0) (q := q₂)
    (H := fun t ↦ mills (L * t)) (fun t _ ↦ hρ0pos t) hq₂lc hHconv hHanti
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
    (by
      have e1 : ∫ t in Ioi 0, t * ρ0 t = μ0 := hr1
      have e2 : ∫ t in Ioi 0, t * (q₂ t * ρ0 t) = M1 / M0 := by
        rw [hM1', ← integral_div]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [hq₂ρ t]
        ring
      rw [e1, e2]
      exact hμM)
    (by
      rw [e3, setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by rw [hq₂ρ t])]
      rw [e4] at heq
      exact mul_left_cancel₀ hM0.ne' heq)
  refine ⟨2 * a * M0, mul_pos (mul_pos two_pos ha) hM0, fun t ht ↦ ?_⟩
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 t), q₂ s = 1 :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hq1
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) t))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨s, hs1, hs2⟩ := (hae.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hexp : exp (-(1 - a ^ 2) * s ^ 2 / 2) ≤ 1 := by
    rw [exp_le_one_iff]
    nlinarith [mul_nonneg hb (sq_nonneg s)]
  have h1 : 1 / (2 * a * M0) * (exp (-(1 - a ^ 2) * s ^ 2 / 2) * g s) = 1 := hs1
  have hpos : 0 < 2 * a * M0 := mul_pos (mul_pos two_pos ha) hM0
  have h2 : exp (-(1 - a ^ 2) * s ^ 2 / 2) * g s = 2 * a * M0 := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hpos.ne', mul_one] at h1
    exact h1
  calc 2 * a * M0 = exp (-(1 - a ^ 2) * s ^ 2 / 2) * g s := h2.symm
    _ ≤ 1 * g s := mul_le_mul_of_nonneg_right hexp (hg0 s)
    _ = g s := one_mul _
    _ ≤ g t := hgm hs2.2.le

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem eq_zero_of_setIntegral_mills_eq {F : Set H} (hFc : IsClosed F) (hFconv : Convex ℝ F)
    (hFcone : ∀ y ∈ F, ∀ t : ℝ, 0 ≤ t → t • y ∈ F) {v : H} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < √(π / 2)) (ha : 0 < stdGaussian H F) (hb : ∀ y ∈ F, 0 ≤ ⟪v, y⟫)
    (hb' : stdGaussian H {y ∈ F | ⟪v, y⟫ = 0} = 0)
    (hfoc : ∀ z : H, ∫ y in F, (⟪v, y⟫ - c) * ⟪z, y⟫ ∂stdGaussian H = 0)
    (heq : ∫ y in F, mills ⟪v, y⟫ ∂stdGaussian H =
      (stdGaussian H F).toReal * ∫ z, mills (c / √(π / 2) * |z|) ∂gaussianReal 0 1)
    {r : H} (hrv : ⟪r, v⟫ = 0) (hr : ∀ y ∈ F, ⟪v, y⟫ = 0 → ⟪r, y⟫ = 0) : r = 0 := by
  have hvF : v ∈ F := by
    by_contra hvF
    exact (setIntegral_mills_lt_of_notMem hFc hFconv hFcone hc0 hc1 ha hb hb' hvF hfoc).ne heq
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact ha.ne' (by simpa using hb')
  have hL : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨e, hedef⟩ : ∃ e : H, e = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have hve : v = ‖v‖ • e := by rw [hedef, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  obtain ⟨he, heF, hepos, hM0, hfoc', hmain⟩ :=
    setIntegral_mills_eq_sectionMass hFc hFcone ha hb hv0 hvF (hfoc v) hedef
  obtain ⟨δ, hδ, hgδ⟩ := exists_pos_le_of_integral_mills_eq
    (logConcave_sectionMass hFconv hFc e) (sectionMass_mono hFconv hFcone heF)
    (sectionMass_le_one F e) (fun t ht ↦ sectionMass_neg he hepos ht) hL hc0 hM0 hfoc'
    (by rw [← hmain, ← section_mass hFc he]; exact heq)
  set W := (ℝ ∙ e)ᗮ
  set S : ℕ → Set W := fun k ↦ {w | (1 / ((k : ℝ) + 1)) • e + (w : H) ∈ F} with hSdef
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦ hFc.measurableSet.preimage (by fun_prop)
  have hSanti : Antitone S := by
    intro k l hkl w hw
    have hkl' : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      linarith
    have hle : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hkl'
    have h1 := cone_add_mem hFconv hFcone hw (hFcone e heF _ (sub_nonneg.2 hle))
    have e1 : (1 / ((k : ℝ) + 1)) • e + (w : H) =
        (1 / ((l : ℝ) + 1)) • e + (w : H) + (1 / ((k : ℝ) + 1) - 1 / ((l : ℝ) + 1)) • e := by
      rw [sub_smul]
      abel
    show (1 / ((k : ℝ) + 1)) • e + (w : H) ∈ F
    rw [e1]
    exact h1
  have hinter : ⋂ k, S k = {w : W | (w : H) ∈ F} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq, hSdef]
    constructor
    · intro h
      have ht : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • e + (w : H)) atTop
          (𝓝 ((0 : ℝ) • e + (w : H))) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const e).add_const _
      have h2 := hFc.mem_of_tendsto ht (Eventually.of_forall h)
      simpa using h2
    · intro hw k
      have h2 := cone_add_mem hFconv hFcone hw (hFcone e heF (1 / ((k : ℝ) + 1)) (by positivity))
      rwa [add_comm] at h2
  have hmeas : stdGaussian W {w : W | (w : H) ∈ F} = ⨅ k, stdGaussian W (S k) := by
    rw [← hinter]
    exact hSanti.measure_iInter (fun k ↦ (hSm k).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  have hpos : 0 < stdGaussian W {w : W | (w : H) ∈ F} := by
    rw [hmeas]
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ) (le_iInf fun k ↦ ?_)
    have h1 : δ ≤ (stdGaussian W (S k)).toReal := hgδ (1 / ((k : ℝ) + 1)) (by positivity)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussian W) (S k))]
    exact ENNReal.ofReal_le_ofReal h1
  have hre : ⟪e, r⟫ = 0 := by
    rw [hedef, real_inner_smul_left, real_inner_comm, hrv, mul_zero]
  by_contra hr0
  set rW : W := ⟨r, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hre⟩
  have hrW : rW ≠ 0 := fun h ↦ hr0 (congrArg Subtype.val h)
  refine hpos.ne' (measure_mono_null (fun w hw ↦ ?_) (stdGaussian_inner_eq_zero hrW))
  have hw0 : ⟪e, (w : H)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  show ⟪rW, w⟫ = 0
  rw [Submodule.coe_inner]
  exact hr _ hw (by rw [hve, real_inner_smul_left, hw0, mul_zero])

end B0084
