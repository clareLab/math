module

public import B0071.Variance.Maximum

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem integrable_productGaussian_of_abs_le {k : ℕ} {G : (Fin (k + 1) → ℝ) × (ℝ × ℝ) → ℝ}
    (hG : Measurable G) (C : ℝ) (j : ℕ)
    (hC : ∀ v, |G v| ≤ C * (1 + (∑ i, v.1 i ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)) ^ j) :
    Integrable G (productGaussian (k + 1)) := by
  have h := measurePreserving_coordinates (k + 1)
  rw [← h.map_eq]
  refine (integrable_map_measure hG.aestronglyMeasurable h.measurable.aemeasurable).2 ?_
  refine integrable_of_abs_le (hG.comp h.measurable).aestronglyMeasurable C j fun x ↦ ?_
  refine (hC _).trans ?_
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simp at this
    exact this
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) hC0
  have e : ∑ i : Fin (k + 1 + 2), x i ^ 2 =
      x 0 ^ 2 + ∑ i : Fin (k + 1), x i.succ.castSucc ^ 2 + x (Fin.last (k + 2)) ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    ring
  simp only [e]
  linarith

theorem map_linear_prod_gaussianReal (a z : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p ↦ a * p.1 + z * p.2) =
      (gaussianReal 0 1).map (fun t ↦ √(a ^ 2 + z ^ 2) * t) := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) a
  have h2 := gaussianReal_map_const_mul (μ := 0) (v := 1) z
  have h3 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(a ^ 2 + z ^ 2))
  rw [mul_zero] at h1 h2 h3
  have e : (fun p : ℝ × ℝ ↦ a * p.1 + z * p.2) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map (fun t ↦ a * t) (fun t ↦ z * t) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _
    (by fun_prop) (by fun_prop), h1, h2, h3]
  change Measure.conv _ _ = _
  rw [gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  ext
  simp only [NNReal.coe_add, NNReal.coe_mk, mul_one]
  rw [Real.sq_sqrt (by positivity)]

theorem integral_max_linear_prod {a z : ℝ} (h : 0 < a ^ 2 + z ^ 2) (c : ℝ) :
    ∫ p, max (a * p.1 + z * p.2 + c) 0 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      √(a ^ 2 + z ^ 2) * gaussianPosPartMean (c / √(a ^ 2 + z ^ 2)) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ a * p.1 + z * p.2 := by fun_prop
  have hg : Measurable fun t : ℝ ↦ max (t + c) 0 := by fun_prop
  have e1 : ∫ p, max (a * p.1 + z * p.2 + c) 0 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      ∫ t, max (t + c) 0 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p ↦ a * p.1 + z * p.2) :=
    (integral_map hm.aemeasurable hg.aestronglyMeasurable).symm
  rw [e1, map_linear_prod_gaussianReal, integral_map (by fun_prop) hg.aestronglyMeasurable]
  exact integral_max_affine (Real.sqrt_pos.2 h) c

noncomputable def gainOverRest {k : ℕ} (m : ℝ) (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) : ℝ :=
  movedVoronoiAffine β a z v - (m * maxAbs v.1 - m ^ 2 / 2)

noncomputable def antipodeGap {k : ℕ} (m : ℝ) (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) : ℝ :=
  m * max (-v.2.1 - maxAbs v.1) 0

noncomputable def gainIntegral {k : ℕ} (m : ℝ) (β : Fin (k + 1) → ℝ) (a z : ℝ) : ℝ :=
  ∫ v, max (gainOverRest m β a z v) 0 ∂productGaussian (k + 1)

noncomputable def antipodeCorrection {k : ℕ} (m : ℝ) (β : Fin (k + 1) → ℝ) (a z : ℝ) : ℝ :=
  ∫ v, min (max (gainOverRest m β a z v) 0) (antipodeGap m v) ∂productGaussian (k + 1)

noncomputable def reducedArg {k : ℕ} (m u : ℝ) (β U : Fin (k + 1) → ℝ) : ℝ :=
  ∑ j, β j * U j - (u ^ 2 + ∑ j, β j ^ 2) / 2 + m ^ 2 / 2 - m * maxAbs U

noncomputable def reducedGain {k : ℕ} (m u : ℝ) (β : Fin (k + 1) → ℝ) : ℝ :=
  ∫ U, u * gaussianPosPartMean (reducedArg m u β U / u) ∂gaussianPi (k + 1)

theorem restVoronoiAffine_eq {k : ℕ} (m : ℝ) (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) :
    restVoronoiAffine m v = (m * maxAbs v.1 - m ^ 2 / 2) + antipodeGap m v := by
  unfold restVoronoiAffine antipodeGap
  rcases le_total (-v.2.1) (maxAbs v.1) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

theorem antipodeGap_nonneg {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) :
    0 ≤ antipodeGap m v :=
  mul_nonneg hm (le_max_right _ _)

theorem max_restVoronoiAffine_eq {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) :
    max (restVoronoiAffine m v) (movedVoronoiAffine β a z v) =
      (m * maxAbs v.1 - m ^ 2 / 2) + antipodeGap m v + max (gainOverRest m β a z v) 0 -
        min (max (gainOverRest m β a z v) 0) (antipodeGap m v) := by
  rw [restVoronoiAffine_eq]
  have hD := antipodeGap_nonneg hm v
  unfold gainOverRest
  set T := m * maxAbs v.1 - m ^ 2 / 2
  set D := antipodeGap m v
  set S := movedVoronoiAffine β a z v
  rcases le_total (S - T) 0 with h1 | h1
  · rw [max_eq_right h1, min_eq_left hD, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h1]
    rcases le_total (S - T) D with h2 | h2
    · rw [min_eq_left h2, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h2, max_eq_right (by linarith)]
      ring

theorem abs_sum_mul_le {N : ℕ} (η U : Fin N → ℝ) :
    |∑ j, η j * U j| ≤ (∑ j, η j ^ 2 + ∑ j, U j ^ 2) / 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [abs_mul]
    nlinarith [sq_nonneg (|η j| - |U j|), sq_abs (η j), sq_abs (U j)]

theorem abs_movedVoronoiAffine_le {k : ℕ} (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) :
    |movedVoronoiAffine β a z v| ≤
      (1 + a ^ 2 + ∑ j, β j ^ 2 + z ^ 2) * (1 + (∑ i, v.1 i ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)) := by
  unfold movedVoronoiAffine
  set Q := ∑ i, v.1 i ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 with hQd
  set P := a ^ 2 + ∑ j, β j ^ 2 + z ^ 2 with hPd
  have hβU := abs_sum_mul_le β v.1
  have h1 : |a * v.2.1| ≤ (a ^ 2 + v.2.1 ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |v.2.1|), sq_abs a, sq_abs v.2.1]
  have h2 : |z * v.2.2| ≤ (z ^ 2 + v.2.2 ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|z| - |v.2.2|), sq_abs z, sq_abs v.2.2]
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have h3 : |a * v.2.1 + ∑ j, β j * v.1 j + z * v.2.2 - P / 2| ≤ P + Q := by
    have := abs_add_three (a * v.2.1) (∑ j, β j * v.1 j) (z * v.2.2)
    have h4 := abs_sub (a * v.2.1 + ∑ j, β j * v.1 j + z * v.2.2) (P / 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ P / 2)] at h4
    linarith [hQd, hPd]
  calc |a * v.2.1 + ∑ j, β j * v.1 j + z * v.2.2 - P / 2| ≤ P + Q := h3
    _ ≤ (1 + P) * (1 + Q) := by nlinarith
    _ = _ := by rw [hPd]; ring

theorem abs_rest_le {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) :
    |m * maxAbs v.1 - m ^ 2 / 2| + |antipodeGap m v| ≤
      4 * (1 + m) ^ 2 * (1 + (∑ i, v.1 i ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)) := by
  have hR0 := maxAbs_nonneg v.1
  have hR := maxAbs_le_one_add_sum v.1
  have hX := abs_le_one_add_sq v.2.1
  have hS : 0 ≤ ∑ i, v.1 i ^ 2 := sum_sq_nonneg _
  have hζ := sq_nonneg v.2.2
  have hX2 := sq_nonneg v.2.1
  have h1 : |m * maxAbs v.1 - m ^ 2 / 2| ≤ m * maxAbs v.1 + m ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hm hR0]
  have h2 : |antipodeGap m v| ≤ m * (|v.2.1| + maxAbs v.1) := by
    rw [abs_of_nonneg (antipodeGap_nonneg hm v)]
    unfold antipodeGap
    refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) hm
    linarith [neg_le_abs v.2.1]
  have h3 : m * maxAbs v.1 ≤ m * (1 + ∑ i, v.1 i ^ 2) := mul_le_mul_of_nonneg_left hR hm
  have h4 : m * |v.2.1| ≤ m * (1 + v.2.1 ^ 2) := mul_le_mul_of_nonneg_left hX hm
  nlinarith [mul_nonneg hm hS, mul_nonneg hm hX2, mul_nonneg hm hζ, sq_nonneg m,
    mul_nonneg (sq_nonneg m) hS, mul_nonneg (sq_nonneg m) hX2, mul_nonneg (sq_nonneg m) hζ]

theorem abs_gainOverRest_le {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) :
    |gainOverRest m β a z v| ≤ (1 + a ^ 2 + ∑ j, β j ^ 2 + z ^ 2 + 4 * (1 + m) ^ 2) *
      (1 + (∑ i, v.1 i ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)) := by
  unfold gainOverRest
  have h1 := abs_movedVoronoiAffine_le β a z v
  have h2 := abs_rest_le hm v
  have h3 := abs_sub (movedVoronoiAffine β a z v) (m * maxAbs v.1 - m ^ 2 / 2)
  have h4 := abs_nonneg (antipodeGap m v)
  nlinarith

theorem measurable_movedVoronoiAffine {k : ℕ} (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    Measurable (movedVoronoiAffine β a z) := by
  unfold movedVoronoiAffine
  fun_prop

theorem measurable_gainOverRest {k : ℕ} (m : ℝ) (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    Measurable (gainOverRest m β a z) := by
  unfold gainOverRest
  have := measurable_movedVoronoiAffine β a z
  fun_prop

theorem measurable_antipodeGap {k : ℕ} (m : ℝ) :
    Measurable (antipodeGap (k := k) m) := by
  unfold antipodeGap
  fun_prop

theorem integrable_max_gainOverRest {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    Integrable (fun v ↦ max (gainOverRest m β a z v) 0) (productGaussian (k + 1)) :=
  integrable_productGaussian_of_abs_le ((measurable_gainOverRest m β a z).max measurable_const)
    (1 + a ^ 2 + ∑ j, β j ^ 2 + z ^ 2 + 4 * (1 + m) ^ 2) 1 fun v ↦ by
      rw [pow_one, abs_of_nonneg (le_max_right _ _)]
      refine le_trans ?_ (abs_gainOverRest_le hm β a z v)
      exact max_le (le_abs_self _) (abs_nonneg _)

theorem integrable_min_gainOverRest {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    Integrable (fun v ↦ min (max (gainOverRest m β a z v) 0) (antipodeGap m v))
      (productGaussian (k + 1)) :=
  (integrable_max_gainOverRest hm β a z).mono'
    (((measurable_gainOverRest m β a z).max measurable_const).min
      (measurable_antipodeGap m)).aestronglyMeasurable
    (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (antipodeGap_nonneg hm v))]
      exact min_le_left _ _)

theorem integral_max_restVoronoiAffine_eq {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (β : Fin (k + 1) → ℝ)
    (a z : ℝ) :
    ∫ v, max (restVoronoiAffine m v) (movedVoronoiAffine β a z v) ∂productGaussian (k + 1) =
      ∫ v, (m * maxAbs v.1 - m ^ 2 / 2 + antipodeGap m v) ∂productGaussian (k + 1) +
        gainIntegral m β a z - antipodeCorrection m β a z := by
  have hD := measurable_antipodeGap (k := k) m
  have iT : Integrable (fun v ↦ m * maxAbs v.1 - m ^ 2 / 2 + antipodeGap m v)
      (productGaussian (k + 1)) :=
    integrable_productGaussian_of_abs_le (by fun_prop) (4 * (1 + m) ^ 2) 1 fun v ↦ by
      rw [pow_one]
      exact (abs_add_le _ _).trans (abs_rest_le hm v)
  have iW := integrable_max_gainOverRest hm β a z
  have iK := integrable_min_gainOverRest hm β a z
  simp_rw [max_restVoronoiAffine_eq hm β a z]
  have i1 : Integrable (fun v ↦ m * maxAbs v.1 - m ^ 2 / 2 + antipodeGap m v +
      max (gainOverRest m β a z v) 0) (productGaussian (k + 1)) := iT.add iW
  rw [integral_sub i1 iK, integral_add iT iW]
  rfl

theorem antipodeCorrection_center {k : ℕ} {m : ℝ} (hm : 0 < m) :
    antipodeCorrection (k := k) m 0 m 0 = 0 := by
  unfold antipodeCorrection
  refine (integral_congr_ae (ae_of_all _ fun v ↦ ?_)).trans (integral_zero _ _)
  have e : gainOverRest m 0 m 0 v = m * (v.2.1 - maxAbs v.1) := by
    simp [gainOverRest, movedVoronoiAffine]
    ring
  rw [e]
  rcases le_total v.2.1 (maxAbs v.1) with h | h
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith)),
      min_eq_left (antipodeGap_nonneg hm.le v)]
  · have hD : antipodeGap m v = 0 := by
      unfold antipodeGap
      rw [max_eq_right (by linarith [maxAbs_nonneg v.1]), mul_zero]
    rw [hD, min_eq_right (le_max_right _ _)]

theorem distortion_sub_eq {k d : ℕ} (h : k + 3 ≤ d) {m : ℝ} (hm : 0 < m)
    (β : Fin (k + 1) → ℝ) (a z : ℝ) :
    distortion ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) ∪ {planeVector h β a z}) -
      distortion (crossPolytope (k + 2) d (by omega) m) =
      2 * (gainIntegral (k := k) m 0 m 0 - gainIntegral m β a z + antipodeCorrection m β a z) := by
  have hp : EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m ∈
      crossPolytope (k + 2) d (by omega) m := ⟨0, Or.inl rfl⟩
  have h0 := distortion_one_site_planeVector h hm 0 m 0
  rw [planeVector_zero_left, sdiff_union_of_subset (singleton_subset_iff.2 hp)] at h0
  rw [distortion_one_site_planeVector h hm, h0, integral_max_restVoronoiAffine_eq hm.le,
    integral_max_restVoronoiAffine_eq hm.le, antipodeCorrection_center hm]
  ring

theorem gainOverRest_eq {k : ℕ} (m : ℝ) (β : Fin (k + 1) → ℝ) (a z : ℝ)
    (v : (Fin (k + 1) → ℝ) × (ℝ × ℝ)) :
    gainOverRest m β a z v = a * v.2.1 + z * v.2.2 + reducedArg m √(a ^ 2 + z ^ 2) β v.1 := by
  unfold gainOverRest movedVoronoiAffine reducedArg
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem gainIntegral_eq_reducedGain {k : ℕ} {m : ℝ} (hm : 0 ≤ m) (β : Fin (k + 1) → ℝ) {a z : ℝ}
    (h : 0 < a ^ 2 + z ^ 2) : gainIntegral m β a z = reducedGain m √(a ^ 2 + z ^ 2) β := by
  unfold gainIntegral reducedGain
  have hi := integrable_max_gainOverRest hm β a z
  simp_rw [gainOverRest_eq] at hi ⊢
  rw [productGaussian, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  beta_reduce
  dsimp only
  exact integral_max_linear_prod h (reducedArg m √(a ^ 2 + z ^ 2) β U)

end B0071
