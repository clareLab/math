module

public import B0071.OneSite.SecondDerivative

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem segmentValueDeriv2_zero_direction {m : ℝ} {k : ℕ} (t : ℝ) :
    segmentValueDeriv2 m 0 (fun _ : Fin (k + 1) ↦ (0 : ℝ)) t = 0 := by
  unfold segmentValueDeriv2 segmentTermDeriv2
  simp

theorem exists_segmentValueDeriv2_le (k : ℕ) : ∃ r > 0, r ≤ expectedMaxAbs (k + 2) / 4 ∧
    ∀ (δ : ℝ) (η : Fin (k + 1) → ℝ), δ ^ 2 + ∑ j, η j ^ 2 ≤ r ^ 2 → ∀ t ∈ Icc (0 : ℝ) 1,
      segmentValueDeriv2 (expectedMaxAbs (k + 2)) δ η t ≤
        -(hessianMin k / 2 * (δ ^ 2 + ∑ j, η j ^ 2)) := by
  have hm := expectedMaxAbs_pos k
  set m := expectedMaxAbs (k + 2)
  have hκ := hessianMin_pos k
  set κ := hessianMin k
  set ρ := m / 8
  have hρ : 0 < ρ := by positivity
  set S := {e : ℝ × (Fin (k + 1) → ℝ) | e.1 ^ 2 + ∑ j, e.2 j ^ 2 = ρ ^ 2}
  have hS : IsCompact S := isCompact_sphere_sq k ρ hρ.le
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ e ∈ S, segmentValueDeriv2 m e.1 e.2 s < -(κ / 2 * ρ ^ 2) := by
    refine hS.eventually_forall_of_forall_eventually fun e he ↦ ?_
    have he' : e.1 ^ 2 + ∑ j, e.2 j ^ 2 = ρ ^ 2 := he
    have hlt : e.1 ^ 2 + ∑ j, e.2 j ^ 2 < m ^ 2 / 16 := by
      rw [he']
      simp only [ρ]
      nlinarith
    have hc := continuousAt_segmentValueDeriv2 hm hlt
    have h0 : segmentValueDeriv2 m e.1 e.2 0 < -(κ / 2 * ρ ^ 2) := by
      have := segmentValueDeriv2_zero_le k e.1 e.2
      rw [he'] at this
      have : 0 < κ * ρ ^ 2 := by positivity
      linarith
    exact hc.eventually (Iio_mem_nhds h0)
  obtain ⟨τ, hτ, hτ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (τ / 2 * ρ) (m / 4), lt_min (by positivity) (by positivity), min_le_right _ _,
    fun δ η hN t ht ↦ ?_⟩
  set N := δ ^ 2 + ∑ j, η j ^ 2
  have hB : 0 ≤ ∑ j, η j ^ 2 := sum_sq_nonneg _
  have hN0 : 0 ≤ N := by positivity
  rcases hN0.eq_or_lt with h0 | hpos
  · have hδ : δ = 0 := by nlinarith [sq_nonneg δ]
    have hB0 : ∑ j, η j ^ 2 = 0 := by
      have h2 : δ ^ 2 = 0 := by rw [hδ]; ring
      linarith
    have hη : η = fun _ ↦ 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (η i))).1 hB0
        j (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [hδ, hη, segmentValueDeriv2_zero_direction, ← h0]
    simp
  · set c := √N / ρ
    have hc : 0 < c := by positivity
    have hcN : c ^ 2 * ρ ^ 2 = N := by
      simp only [c]
      rw [div_pow, Real.sq_sqrt hN0]
      field_simp
    have hcr : c ≤ τ / 2 := by
      have h1 : √N ≤ τ / 2 * ρ := by
        rw [Real.sqrt_le_left (by positivity)]
        calc N ≤ (min (τ / 2 * ρ) (m / 4)) ^ 2 := hN
          _ ≤ (τ / 2 * ρ) ^ 2 := pow_le_pow_left₀ (le_min (by positivity) (by positivity))
              (min_le_left _ _) 2
      simp only [c]
      rw [div_le_iff₀ hρ]
      exact h1
    have he : (δ / c, fun j ↦ η j / c) ∈ S := by
      show (δ / c) ^ 2 + ∑ j, (η j / c) ^ 2 = ρ ^ 2
      have e : (δ / c) ^ 2 + ∑ j, (η j / c) ^ 2 = N / c ^ 2 := by
        simp only [N, div_pow, Finset.sum_div, add_div]
      rw [e, ← hcN]
      field_simp
    have hdist : dist (t * c) 0 < τ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht.1 hc.le)]
      nlinarith [ht.2]
    have hlt := hτ' hdist _ he
    have e1 : segmentValueDeriv2 m δ η t =
        segmentValueDeriv2 m (c * (δ / c)) (fun j ↦ c * (η j / c)) t := by
      congr 1
      · field_simp
      · funext j
        field_simp
    rw [e1, segmentValueDeriv2_smul]
    have : c ^ 2 * segmentValueDeriv2 m (δ / c) (fun j ↦ η j / c) (t * c) ≤
        c ^ 2 * -(κ / 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left hlt.le (by positivity)
    nlinarith

theorem segmentValue_one {m : ℝ} {k : ℕ} (u : ℝ) (β : Fin (k + 1) → ℝ) :
    segmentValue m (u - m) β 1 = reducedGain m u β := by
  rw [segmentValue, ← reducedGain_segment]
  congr 1
  · ring
  · funext j
    ring

theorem segmentValue_zero {m : ℝ} {k : ℕ} (δ : ℝ) (β : Fin (k + 1) → ℝ) :
    segmentValue m δ β 0 = reducedGain m m (0 : Fin (k + 1) → ℝ) := by
  rw [segmentValue, ← reducedGain_segment]
  congr 1
  · ring
  · funext j
    simp

theorem reducedGain_lower (k : ℕ) : ∃ κ > 0, ∃ r > 0, ∀ (u : ℝ) (β : Fin (k + 1) → ℝ),
      (u - expectedMaxAbs (k + 2)) ^ 2 + ∑ j, β j ^ 2 ≤ r ^ 2 →
      κ * ((u - expectedMaxAbs (k + 2)) ^ 2 + ∑ j, β j ^ 2) ≤
        reducedGain (expectedMaxAbs (k + 2)) (expectedMaxAbs (k + 2)) (0 : Fin (k + 1) → ℝ) -
          reducedGain (expectedMaxAbs (k + 2)) u β := by
  have hm := expectedMaxAbs_pos k
  obtain ⟨r, hr, hrm, hsec⟩ := exists_segmentValueDeriv2_le k
  refine ⟨hessianMin k / 4, by linarith [hessianMin_pos k], r, hr, fun u β hN ↦ ?_⟩
  set m := expectedMaxAbs (k + 2)
  have hN' : (u - m) ^ 2 + ∑ j, β j ^ 2 ≤ m ^ 2 / 16 :=
    hN.trans (by nlinarith [pow_le_pow_left₀ hr.le hrm 2])
  have h := sub_le_of_deriv2_le (g := segmentValue m (u - m) β)
    (g1 := segmentValueDeriv m (u - m) β) (g2 := segmentValueDeriv2 m (u - m) β)
    (fun t ht ↦ hasDerivAt_segmentValue hm hN' (Icc_zero_one_subset_Ioo ht))
    (fun t ht ↦ hasDerivAt_segmentValueDeriv hm hN' (Icc_zero_one_subset_Ioo ht))
    (segmentValueDeriv_zero k _ _) (fun t ht ↦ hsec (u - m) β hN t ht)
  rw [segmentValue_one, segmentValue_zero] at h
  linarith

theorem segmentTermDeriv2_ge {m δ B s R A : ℝ} (hm : 0 < m) (hδ : |δ| ≤ m / 4) (hB0 : 0 ≤ B)
    (hs : |s| ≤ 2) : -(δ ^ 2 + B) ≤ segmentTermDeriv2 m δ B s R A := by
  obtain ⟨hu1, _⟩ := segment_scale_bounds hm hδ hs
  unfold segmentTermDeriv2
  have h1 := normalCdf_le_one (segmentRatio m δ B s R A)
  have h2 : 0 ≤ phi (segmentRatio m δ B s R A) / (m + s * δ) :=
    div_nonneg (phi_nonneg _) (by linarith)
  have h3 := mul_nonneg h2 (sq_nonneg ((segmentRatio m δ B s R A + (m + s * δ)) * δ - (A - s * B)))
  nlinarith [sq_nonneg δ, normalCdf_nonneg (segmentRatio m δ B s R A)]

theorem reducedGain_upper (k : ℕ) (u : ℝ) (β : Fin (k + 1) → ℝ)
    (hN : (u - expectedMaxAbs (k + 2)) ^ 2 + ∑ j, β j ^ 2 ≤ expectedMaxAbs (k + 2) ^ 2 / 16) :
    reducedGain (expectedMaxAbs (k + 2)) (expectedMaxAbs (k + 2)) (0 : Fin (k + 1) → ℝ) -
        reducedGain (expectedMaxAbs (k + 2)) u β ≤
      ((u - expectedMaxAbs (k + 2)) ^ 2 + ∑ j, β j ^ 2) / 2 := by
  have hm := expectedMaxAbs_pos k
  set m := expectedMaxAbs (k + 2)
  obtain ⟨hδ, hB0, hB⟩ := segment_bounds_of_sq_le hm hN
  have hge : ∀ t ∈ Icc (0 : ℝ) 1,
      -((u - m) ^ 2 + ∑ j, β j ^ 2) ≤ segmentValueDeriv2 m (u - m) β t := by
    intro t ht
    have hs : |t| ≤ 2 := abs_le_two_of_mem (Icc_zero_one_subset_Ioo ht)
    have hi : Integrable (fun U : Fin (k + 1) → ℝ ↦
        segmentTermDeriv2 m (u - m) (∑ j, β j ^ 2) t (maxAbs U) (∑ j, β j * U j))
        (gaussianPi (k + 1)) :=
      ((integrable_segment_majorant β 2).const_mul
        (m ^ 2 / 8 + 2 * segmentSlopeBound m ^ 2 / m)).mono'
        (measurable_segmentTermDeriv2 _ _ _ _ _).aestronglyMeasurable (ae_of_all _ fun U ↦ by
          rw [Real.norm_eq_abs]
          exact abs_segmentTermDeriv2_le hm hδ hB0 hB hs (maxAbs_nonneg U))
    have := integral_mono (integrable_const (-((u - m) ^ 2 + ∑ j, β j ^ 2))) hi
      (fun U ↦ segmentTermDeriv2_ge hm hδ hB0 hs)
    simpa [segmentValueDeriv2] using this
  have h := le_sub_of_le_deriv2 (g := segmentValue m (u - m) β)
    (g1 := segmentValueDeriv m (u - m) β) (g2 := segmentValueDeriv2 m (u - m) β)
    (fun t ht ↦ hasDerivAt_segmentValue hm hN (Icc_zero_one_subset_Ioo ht))
    (fun t ht ↦ hasDerivAt_segmentValueDeriv hm hN (Icc_zero_one_subset_Ioo ht))
    (segmentValueDeriv_zero k _ _) hge
  rw [segmentValue_one, segmentValue_zero] at h
  linarith

end B0071
