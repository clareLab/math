module

public import B0071.OneSite.Antipode

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem gainIntegral_center {k : ℕ} {m : ℝ} (hm : 0 < m) :
    gainIntegral (k := k) m 0 m 0 = reducedGain m m (0 : Fin (k + 1) → ℝ) := by
  rw [gainIntegral_eq_reducedGain hm.le 0 (by positivity)]
  congr 1
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hm.le]

theorem sq_add_sq_pos {k : ℕ} {m s a z : ℝ} {β : Fin (k + 1) → ℝ} (hs : 0 < s) (hsm : s < m)
    (h : (a - m) ^ 2 + ∑ j, β j ^ 2 + z ^ 2 = s ^ 2) : 0 < a ^ 2 + z ^ 2 := by
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg z)).eq_or_lt with h0 | h0
  · exfalso
    have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith [sq_nonneg a, sq_nonneg z])
    have hB : 0 ≤ ∑ j, β j ^ 2 := sum_sq_nonneg _
    rw [ha] at h
    nlinarith [sq_nonneg z]
  · exact h0

theorem one_site_lower (k : ℕ) : ∃ c > 0, ∃ s₁ > 0, ∀ (d : ℕ) (h : k + 3 ≤ d) (s : ℝ), 0 < s →
    s ≤ s₁ → ∀ y : EuclideanSpace ℝ (Fin d),
      ‖y - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2))‖ = s →
      c * s ^ (k + 3) ≤
        distortion ((crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2)) \
          {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2))}) ∪ {y}) -
        distortion (crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2))) := by
  have hm := expectedMaxAbs_pos k
  obtain ⟨κ, hκ, r, hr, hlow⟩ := reducedGain_lower k
  obtain ⟨cK, hcK, sK, hsK, hK⟩ := antipodeCorrection_ge k hm
  set m := expectedMaxAbs (k + 2)
  refine ⟨min (2 * κ) (2 * cK), lt_min (by linarith) (by linarith),
    min (min r 1) (min sK (m / 2)), lt_min (lt_min hr one_pos) (lt_min hsK (by linarith)), ?_⟩
  intro d h s hs hs₁ y hy
  have hsr : s ≤ r := hs₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs1 : s ≤ 1 := hs₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsK' : s ≤ sK := hs₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsm : s ≤ m / 2 := hs₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨β, a, z, hz, hnorm, hdist⟩ := exists_planeVector_distortion_eq h m y
  rw [← hdist, distortion_sub_eq h hm β a z, gainIntegral_center hm]
  have hsq : (a - m) ^ 2 + ∑ j, β j ^ 2 + z ^ 2 = s ^ 2 := by
    rw [← norm_planeVector_sub_single h β a z m, hnorm, hy]
  have hpos := sq_add_sq_pos hs (by linarith) hsq
  rw [gainIntegral_eq_reducedGain hm.le β hpos]
  set u := √(a ^ 2 + z ^ 2) with hu_def
  have hu : u ^ 2 = a ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  have hua : a ≤ u := (le_abs_self a).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z]))
  have hB : 0 ≤ ∑ j, β j ^ 2 := sum_sq_nonneg _
  have hN : (u - m) ^ 2 + ∑ j, β j ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_nonneg hm.le (sub_nonneg.2 hua)]
  have hL := hlow u β (hN.trans (pow_le_pow_left₀ hs.le hsr 2))
  have hK0 := antipodeCorrection_nonneg hm.le β a z
  have hspos := pow_pos hs (k + 3)
  have hmin1 := mul_le_mul_of_nonneg_right (min_le_left (2 * κ) (2 * cK)) hspos.le
  have hmin2 := mul_le_mul_of_nonneg_right (min_le_right (2 * κ) (2 * cK)) hspos.le
  by_cases hc : s ^ (k + 3) ≤ (u - m) ^ 2 + ∑ j, β j ^ 2
  · have := mul_le_mul_of_nonneg_left hc hκ.le
    linarith
  · push Not at hc
    have hs3 : s ^ (k + 3) ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by omega)
    have hKs := hK s hs hsK' β a z hz hsq (hc.le.trans hs3)
    have := mul_nonneg hκ.le (add_nonneg (sq_nonneg (u - m)) hB)
    linarith

theorem one_site_upper (k : ℕ) : ∃ C > 0, ∃ s₁ > 0, ∀ (d : ℕ) (h : k + 3 ≤ d) (s : ℝ), 0 < s →
    s ≤ s₁ → ∃ y : EuclideanSpace ℝ (Fin d),
      ‖y - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2))‖ = s ∧
      distortion ((crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2)) \
          {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2))}) ∪ {y}) -
        distortion (crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2))) ≤
        C * s ^ (k + 3) := by
  have hm := expectedMaxAbs_pos k
  obtain ⟨CK, hCK, hKle⟩ := antipodeCorrection_le k hm
  set m := expectedMaxAbs (k + 2)
  refine ⟨2 * CK, by linarith, m, hm, fun d h s hs hsm ↦ ?_⟩
  set a := m - s ^ 2 / (2 * m) with ha_def
  have e : 2 * m * (m - a) = s ^ 2 := by
    rw [ha_def]
    field_simp
    ring
  have hss : s ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hs.le hsm 2
  have hq : s ^ 2 / (2 * m) ≤ m / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hq0 : 0 ≤ s ^ 2 / (2 * m) := by positivity
  have ha2 : m / 2 ≤ a := by rw [ha_def]; linarith
  have ham : a ≤ m := by rw [ha_def]; linarith
  set z := √(m ^ 2 - a ^ 2) with hz_def
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = m ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsq' : (a - m) ^ 2 + z ^ 2 = s ^ 2 := by linear_combination hz2 + e
  have hsq : (a - m) ^ 2 + ∑ j, (0 : Fin (k + 1) → ℝ) j ^ 2 + z ^ 2 = s ^ 2 := by
    simp only [Pi.zero_apply, sq, mul_zero, Finset.sum_const_zero, add_zero]
    linear_combination hsq'
  refine ⟨planeVector h 0 a z, ?_, ?_⟩
  · have := norm_planeVector_sub_single h 0 a z m
    rw [hsq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) hs.le).1 this
  · have haz : a ^ 2 + z ^ 2 = m ^ 2 := by linarith
    rw [distortion_sub_eq h hm 0 a z, gainIntegral_center hm,
      gainIntegral_eq_reducedGain hm.le 0 (by nlinarith : 0 < a ^ 2 + z ^ 2), haz,
      Real.sqrt_sq hm.le, sub_self, zero_add]
    have hzs : z ≤ s := (sq_le_sq₀ hz0 hs.le).1 (by nlinarith [sq_nonneg (a - m)])
    have h1 := hKle a z ha2 hz0 haz.ge
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzs (k + 3)) hCK.le
    linarith

theorem one_site (k : ℕ) : ∃ c > 0, ∃ C > 0, ∃ s₁ > 0, ∀ (d : ℕ) (h : k + 3 ≤ d) (s : ℝ),
    0 < s → s ≤ s₁ →
      let A := crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2))
      let p₁ := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2))
      ∃ y₀ ∈ Metric.sphere p₁ s,
        IsMinOn (fun y ↦ distortion ((A \ {p₁}) ∪ {y})) (Metric.sphere p₁ s) y₀ ∧
        c * s ^ (k + 3) ≤ distortion ((A \ {p₁}) ∪ {y₀}) - distortion A ∧
        distortion ((A \ {p₁}) ∪ {y₀}) - distortion A ≤ C * s ^ (k + 3) := by
  obtain ⟨c, hc, s₁, hs₁, hlow⟩ := one_site_lower k
  obtain ⟨C, hC, s₂, hs₂, hup⟩ := one_site_upper k
  refine ⟨c, hc, C, hC, min s₁ s₂, lt_min hs₁ hs₂, fun d h s hs hss ↦ ?_⟩
  intro A p₁
  have hm := expectedMaxAbs_pos k
  obtain ⟨y₀, hy₀, hmin⟩ := exists_isMinOn_distortion_sphere (by omega : 0 < d)
    ((crossPolytope_finite (k + 2) d (by omega) (expectedMaxAbs (k + 2))).sdiff)
    (crossPolytope_diff_nonempty h hm)
    (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2))) hs
  obtain ⟨y, hy, hyb⟩ := hup d h s hs (hss.trans (min_le_right _ _))
  refine ⟨y₀, hy₀, hmin, hlow d h s hs (hss.trans (min_le_left _ _)) y₀ ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact hy₀
  · have := isMinOn_iff.1 hmin y (by rw [Metric.mem_sphere, dist_eq_norm]; exact hy)
    beta_reduce at this
    linarith

end B0071
