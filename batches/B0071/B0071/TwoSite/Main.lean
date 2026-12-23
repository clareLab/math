module

public import B0071.TwoSite.Symmetry

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem measurePreserving_euclidean_split {k d : ℕ} (h : k + 3 ≤ d) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x ⟨0, by omega⟩, (x ⟨1, by omega⟩, fun j : Fin (k + 1) ↦ x ⟨j + 2, by omega⟩)))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianPi (k + 1)))) := by
  have h1 := measurePreserving_cons_split (k + 1)
  have h2 := (MeasurePreserving.id (gaussianReal 0 1)).prod h1
  have h3 := measurePreserving_cons_split (k + 2)
  exact (h2.comp h3).comp (measurePreserving_euclidean_castLE h)

theorem measurePreserving_euclidean_eval {d : ℕ} (l : Fin d) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x l)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) :=
  (measurePreserving_eval_gaussianPi l).comp (measurePreserving_ofLp d)

theorem measurableSet_strip (k : ℕ) (t : ℝ) :
    MeasurableSet {p : ℝ × (ℝ × (Fin (k + 1) → ℝ)) | p.1 ∈ Ioo 1 2 ∧
      p.2.1 - p.1 ∈ Ioo (t / 2) t ∧
      p.2.2 ∈ univ.pi fun j : Fin (k + 1) ↦ if j = Fin.last k then Ioo (1 : ℝ) 2 else Ioo (-1) 1} :=
  (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_Ioo.preimage (by fun_prop :
      Measurable fun p : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ p.2.1 - p.1)).inter
    ((MeasurableSet.univ_pi fun j ↦ by split_ifs <;> exact measurableSet_Ioo).preimage
      (by fun_prop : Measurable fun p : ℝ × (ℝ × (Fin (k + 1) → ℝ)) ↦ p.2.2)))

theorem measureReal_strip_ge (k : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t / 2 * phi 3 * ((2 * phi 1) ^ k * phi 2) * phi 2 ≤
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianPi (k + 1)))).real
        {p | p.1 ∈ Ioo 1 2 ∧ p.2.1 - p.1 ∈ Ioo (t / 2) t ∧
          p.2.2 ∈ univ.pi fun j : Fin (k + 1) ↦
            if j = Fin.last k then Ioo (1 : ℝ) 2 else Ioo (-1) 1} := by
  have hS := measurableSet_strip k t
  set B : Set (Fin (k + 1) → ℝ) :=
    univ.pi fun j : Fin (k + 1) ↦ if j = Fin.last k then Ioo (1 : ℝ) 2 else Ioo (-1) 1
    with hB_def
  set S : Set (ℝ × (ℝ × (Fin (k + 1) → ℝ))) :=
    {p | p.1 ∈ Ioo 1 2 ∧ p.2.1 - p.1 ∈ Ioo (t / 2) t ∧ p.2.2 ∈ B} with hS_def
  have hslice : ∀ a ∈ Ioo (1 : ℝ) 2, Prod.mk a ⁻¹' S = Ioo (a + t / 2) (a + t) ×ˢ B := by
    intro a ha
    ext q
    simp only [hS_def, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨-, ⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨ha, ⟨by linarith, by linarith⟩, h3⟩
  have hlow : ∀ a, (Ioo (1 : ℝ) 2).indicator
      (fun _ ↦ ENNReal.ofReal (t / 2 * phi 3) * gaussianPi (k + 1) B) a ≤
      ((gaussianReal 0 1).prod (gaussianPi (k + 1))) (Prod.mk a ⁻¹' S) := by
    intro a
    by_cases ha : a ∈ Ioo (1 : ℝ) 2
    · rw [indicator_of_mem ha, hslice a ha, Measure.prod_prod]
      have := gaussianReal_real_Ioo_ge (a := a + t / 2) (b := a + t) (c := 3) (by linarith)
        fun x hx ↦ by nlinarith [hx.1, hx.2, ha.1, ha.2]
      have e : a + t - (a + t / 2) = t / 2 := by ring
      rw [e] at this
      gcongr
      exact ENNReal.ofReal_le_of_le_toReal this
    · rw [indicator_of_notMem ha]
      exact zero_le
  have hν : ENNReal.ofReal (t / 2 * phi 3) * gaussianPi (k + 1) B * gaussianReal 0 1 (Ioo 1 2) ≤
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianPi (k + 1)))) S := by
    rw [Measure.prod_apply hS, ← lintegral_indicator_const measurableSet_Ioo]
    exact lintegral_mono hlow
  have p1 := phi_pos 1
  have p2 := phi_pos 2
  have p3 := phi_pos 3
  have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hν
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
  have hBreal : (gaussianPi (k + 1) B).toReal =
      (gaussianReal 0 1 (Ioo (-1) 1)).toReal ^ k * (gaussianReal 0 1 (Ioo 1 2)).toReal := by
    rw [hB_def, gaussianPi, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_castSucc]
    simp [Fin.castSucc_ne_last]
  have g1 : 2 * phi 1 ≤ (gaussianReal 0 1 (Ioo (-1) 1)).toReal := by
    have := gaussianReal_real_Ioo_ge (a := -1) (b := 1) (c := 1) (by norm_num)
      fun x hx ↦ by nlinarith [hx.1, hx.2]
    have e : (1 : ℝ) - -1 = 2 := by norm_num
    rw [e] at this
    exact this
  have g2 : phi 2 ≤ (gaussianReal 0 1 (Ioo 1 2)).toReal := by
    have := gaussianReal_real_Ioo_ge (a := 1) (b := 2) (c := 2) (by norm_num)
      fun x hx ↦ by nlinarith [hx.1, hx.2]
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    rw [e, one_mul] at this
    exact this
  rw [hBreal] at h1
  refine le_trans ?_ h1
  have n1 := (ENNReal.toReal_nonneg : 0 ≤ (gaussianReal 0 1 (Ioo (-1) 1)).toReal)
  have n2 := (ENNReal.toReal_nonneg : 0 ≤ (gaussianReal 0 1 (Ioo 1 2)).toReal)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) g1 k)
    g2 (by positivity) (pow_nonneg n1 _)) (by positivity)) g2 (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg n1 _) n2))

theorem one_site_perpendicular (k : ℕ) : ∃ C > 0, ∀ (d : ℕ) (h : k + 3 ≤ d) (s : ℝ), 0 < s →
    s ≤ 1 → s ≤ expectedMaxAbs (k + 2) / 2 →
    distortion ((crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2)) \
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2))}) ∪
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2)) +
          s • EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) 1}) -
      distortion (crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2))) ≤ C * s ^ 3 := by
  have hm := expectedMaxAbs_pos k
  obtain ⟨CK, hCK, hKle⟩ := antipodeCorrection_le k hm
  set m := expectedMaxAbs (k + 2)
  refine ⟨1 / (4 * m ^ 2) + 2 * CK, by positivity, fun d h s hs hs1 hsm ↦ ?_⟩
  rw [← planeVector_zero_eq h m s, distortion_sub_eq h hm 0 m s, gainIntegral_center hm,
    gainIntegral_eq_reducedGain hm.le 0 (by positivity : 0 < m ^ 2 + s ^ 2)]
  set u := √(m ^ 2 + s ^ 2) with hu_def
  have hu : u ^ 2 = m ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hmu : m ≤ u := by
    calc m = √(m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ ≤ u := Real.sqrt_le_sqrt (by nlinarith)
  have h2m : (u - m) * (2 * m) ≤ s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * m ≤ u + m) (sub_nonneg.2 hmu)]
  have hz0 : ∑ j, (0 : Fin (k + 1) → ℝ) j ^ 2 = 0 := by simp
  have hss : s ^ 2 ≤ m ^ 2 / 4 := by nlinarith
  have hN : (u - m) ^ 2 + ∑ j, (0 : Fin (k + 1) → ℝ) j ^ 2 ≤ m ^ 2 / 16 := by
    rw [hz0, add_zero]
    have h4 : u - m ≤ m / 4 := by nlinarith
    nlinarith [sub_nonneg.2 hmu]
  have hup := reducedGain_upper k u 0 hN
  rw [hz0, add_zero] at hup
  have hK := hKle m s (by linarith) hs.le (by nlinarith)
  have hs3 : s ^ (k + 3) ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by omega)
  have h4 : (u - m) ^ 2 * (4 * m ^ 2) ≤ s ^ 3 := by
    have h5 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hmu) (by positivity)) h2m 2
    have h6 : (s ^ 2) ^ 2 ≤ s ^ 3 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hs.le hs1 (by norm_num)
    nlinarith
  have h7 : (u - m) ^ 2 ≤ 1 / (4 * m ^ 2) * s ^ 3 := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact h4
  have h8 := mul_le_mul_of_nonneg_left hs3 hCK.le
  nlinarith

theorem integral_mixedDifference_ge {k d : ℕ} (h : k + 3 ≤ d) {m s : ℝ} (hm : 0 < m)
    (hs : 0 < s) (hs1 : s ≤ 1) (hsm : s ≤ 2 * m) :
    phi 3 * phi 2 ^ 2 * (2 * phi 1) ^ k / (16 * m) * s ^ 2 - phi 0 * s ^ 3 ≤
      (∫ x, maxVoronoiAffine x ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single ⟨0, by omega⟩ m, EuclideanSpace.single ⟨1, by omega⟩ m}) ∪
        {EuclideanSpace.single ⟨0, by omega⟩ m + s • EuclideanSpace.single ⟨k + 2, by omega⟩ 1,
          EuclideanSpace.single ⟨1, by omega⟩ m - s • EuclideanSpace.single ⟨k + 2, by omega⟩ 1})
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) -
      (∫ x, maxVoronoiAffine x ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single ⟨0, by omega⟩ m}) ∪
        {EuclideanSpace.single ⟨0, by omega⟩ m + s • EuclideanSpace.single ⟨k + 2, by omega⟩ 1})
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) -
      (∫ x, maxVoronoiAffine x ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single ⟨1, by omega⟩ m}) ∪
        {EuclideanSpace.single ⟨1, by omega⟩ m - s • EuclideanSpace.single ⟨k + 2, by omega⟩ 1})
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
      ∫ x, maxVoronoiAffine x (crossPolytope (k + 2) d (by omega) m)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hP1 := fun x ↦ maxVoronoiAffine_mixedDifference h hm s x
  set A := crossPolytope (k + 2) d (by omega) m
  set p₁ := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m
  set p₂ := EuclideanSpace.single (⟨1, by omega⟩ : Fin d) m
  set e := EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) (1 : ℝ)
  have hA : A.Finite := crossPolytope_finite _ _ _ _
  have i₀ : Integrable (fun x ↦ maxVoronoiAffine x ((A \ {p₁, p₂}) ∪ {p₁ + s • e, p₂ - s • e}))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_maxVoronoiAffine (hA.sdiff.union ((finite_singleton _).insert _))
      ((insert_nonempty _ _).mono subset_union_right)
  have i₁ : Integrable (fun x ↦ maxVoronoiAffine x ((A \ {p₁}) ∪ {p₁ + s • e}))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_maxVoronoiAffine (hA.sdiff.union (finite_singleton _))
      ((singleton_nonempty _).mono subset_union_right)
  have i₂ : Integrable (fun x ↦ maxVoronoiAffine x ((A \ {p₂}) ∪ {p₂ - s • e}))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_maxVoronoiAffine (hA.sdiff.union (finite_singleton _))
      ((singleton_nonempty _).mono subset_union_right)
  have i₃ : Integrable (fun x ↦ maxVoronoiAffine x A) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_maxVoronoiAffine hA ⟨p₁, ⟨0, Or.inl rfl⟩⟩
  have hint := ((i₀.sub i₁).sub i₂).add i₃
  have p0 := phi_pos 0
  have p1 := phi_pos 1
  have p2 := phi_pos 2
  have p3 := phi_pos 3
  set t := s / (2 * m) with ht_def
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht_def, div_le_one (by positivity)]
    linarith
  have hmt : m * t = s / 2 := by
    rw [ht_def]
    field_simp
  have hS := measurableSet_strip k t
  have hΨ := measurePreserving_euclidean_split h
  have hζ := measurePreserving_euclidean_eval (⟨k + 2, by omega⟩ : Fin d)
  set S : Set (ℝ × (ℝ × (Fin (k + 1) → ℝ))) := {p | p.1 ∈ Ioo 1 2 ∧
      p.2.1 - p.1 ∈ Ioo (t / 2) t ∧
      p.2.2 ∈ univ.pi fun j : Fin (k + 1) ↦ if j = Fin.last k then Ioo (1 : ℝ) 2 else Ioo (-1) 1}
    with hS_def
  set E := (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x ⟨0, by omega⟩, (x ⟨1, by omega⟩, fun j : Fin (k + 1) ↦ x ⟨j + 2, by omega⟩))) ⁻¹' S
    with hE_def
  have hE : MeasurableSet E := hS.preimage hΨ.measurable
  set Z := (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨k + 2, by omega⟩) ⁻¹' Ioo (-(s / 2)) (s / 2)
    with hZ_def
  have hZ : MeasurableSet Z := measurableSet_Ioo.preimage hζ.measurable
  have hss : s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs1 hs.le
  have hpt : ∀ x, Z.indicator (fun _ ↦ -s ^ 2) x + E.indicator (fun _ ↦ s / 4) x ≤
      maxVoronoiAffine x ((A \ {p₁, p₂}) ∪ {p₁ + s • e, p₂ - s • e}) -
        maxVoronoiAffine x ((A \ {p₁}) ∪ {p₁ + s • e}) -
        maxVoronoiAffine x ((A \ {p₂}) ∪ {p₂ - s • e}) + maxVoronoiAffine x A := by
    intro x
    rw [hP1 x]
    by_cases hEx : x ∈ E
    · have hEx' := hEx
      obtain ⟨h0, h01, hBx⟩ := hEx'
      have hζx : x ⟨k + 2, by omega⟩ ∈ Ioo (1 : ℝ) 2 := by
        have := mem_univ_pi.1 hBx (Fin.last k)
        simpa using this
      have hj : ∀ j : Fin k, |x ⟨j + 2, by omega⟩| < 1 := fun j ↦ by
        have := mem_univ_pi.1 hBx j.castSucc
        simpa [Fin.castSucc_ne_last, abs_lt] using this
      have hZx : x ∉ Z := fun hz ↦ by
        have : x ⟨k + 2, by omega⟩ < s / 2 := hz.2
        linarith [hζx.1]
      rw [indicator_of_notMem hZx, indicator_of_mem hEx, zero_add]
      have hrest := maxVoronoiAffine_rest_le h hm h0.1 (by linarith [h01.1]) hj
      have hd := mul_lt_mul_of_pos_left h01.2 hm
      have hd' := mul_lt_mul_of_pos_left h01.1 hm
      have hsζ := mul_lt_mul_of_pos_left hζx.1 hs
      rw [mixedDifference_eq hrest (by linarith) (by linarith) (by nlinarith)]
      linarith
    · rw [indicator_of_notMem hEx, add_zero]
      by_cases hZx : x ∈ Z
      · rw [indicator_of_mem hZx]
        have hz1 : -(s / 2) < x ⟨k + 2, by omega⟩ := hZx.1
        have hz2 : x ⟨k + 2, by omega⟩ < s / 2 := hZx.2
        refine le_trans ?_ (neg_abs_le _)
        refine neg_le_neg ((abs_mixedDifference_le _ _ _ _ _).trans (abs_le.2 ⟨?_, ?_⟩))
        · nlinarith [mul_lt_mul_of_pos_left hz1 hs]
        · nlinarith [mul_lt_mul_of_pos_left hz2 hs]
      · rw [indicator_of_notMem hZx]
        apply mixedDifference_nonneg
        have hn : ¬(-(s / 2) < x ⟨k + 2, by omega⟩ ∧ x ⟨k + 2, by omega⟩ < s / 2) := hZx
        rcases not_and_or.1 hn with h' | h'
        · right
          have := mul_le_mul_of_nonneg_left (not_lt.1 h') hs.le
          constructor <;> nlinarith
        · left
          have := mul_le_mul_of_nonneg_left (not_lt.1 h') hs.le
          constructor <;> nlinarith
  have hmono := integral_mono (((integrable_const (-s ^ 2)).indicator hZ).add
    ((integrable_const (s / 4)).indicator hE)) hint hpt
  rw [integral_add' ((integrable_const (-s ^ 2)).indicator hZ)
    ((integrable_const (s / 4)).indicator hE), integral_indicator_const _ hZ,
    integral_indicator_const _ hE, smul_eq_mul, smul_eq_mul, integral_add' ((i₀.sub i₁).sub i₂) i₃,
    integral_sub' (i₀.sub i₁) i₂, integral_sub' i₀ i₁] at hmono
  have hPZ : (stdGaussian (EuclideanSpace ℝ (Fin d))).real Z =
      (gaussianReal 0 1).real (Ioo (-(s / 2)) (s / 2)) := by
    rw [measureReal_def, measureReal_def, hζ.measure_preimage measurableSet_Ioo.nullMeasurableSet]
  have hPE : (stdGaussian (EuclideanSpace ℝ (Fin d))).real E =
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianPi (k + 1)))).real S := by
    rw [measureReal_def, measureReal_def, hΨ.measure_preimage hS.nullMeasurableSet]
  have hZle : (gaussianReal 0 1).real (Ioo (-(s / 2)) (s / 2)) ≤ phi 0 * s := by
    have := gaussianReal_real_Ioo_le (a := -(s / 2)) (b := s / 2) (by linarith)
    have e : s / 2 - -(s / 2) = s := by ring
    rw [e] at this
    exact this
  have hEge : t / 2 * phi 3 * ((2 * phi 1) ^ k * phi 2) * phi 2 ≤
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianPi (k + 1)))).real S :=
    measureReal_strip_ge k ht ht1
  rw [hPZ, hPE] at hmono
  have e : t / 2 * phi 3 * ((2 * phi 1) ^ k * phi 2) * phi 2 * (s / 4) =
      phi 3 * phi 2 ^ 2 * (2 * phi 1) ^ k / (16 * m) * s ^ 2 := by
    rw [ht_def]
    field_simp
    ring
  have g1 := mul_le_mul_of_nonneg_right hZle (sq_nonneg s)
  have g2 := mul_le_mul_of_nonneg_right hEge (by positivity : (0 : ℝ) ≤ s / 4)
  nlinarith

theorem two_site (k : ℕ) : ∃ c > 0, ∃ s₂ > 0, ∀ (d : ℕ) (h : k + 3 ≤ d) (s : ℝ), 0 < s →
    s ≤ s₂ →
    c * s ^ 2 ≤ distortion (crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2))) -
      distortion ((crossPolytope (k + 2) d (by omega) (expectedMaxAbs (k + 2)) \
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2)),
          EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (expectedMaxAbs (k + 2))}) ∪
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (expectedMaxAbs (k + 2)) +
            s • EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) 1,
          EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (expectedMaxAbs (k + 2)) -
            s • EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) 1}) := by
  have hm := expectedMaxAbs_pos k
  obtain ⟨C, hC, hone⟩ := one_site_perpendicular k
  have p0 := phi_pos 0
  have p1 := phi_pos 1
  have p2 := phi_pos 2
  have p3 := phi_pos 3
  set m := expectedMaxAbs (k + 2)
  set cX := phi 3 * phi 2 ^ 2 * (2 * phi 1) ^ k / (16 * m) with hcX_def
  have hcX : 0 < cX := by positivity
  refine ⟨cX, hcX, min (min 1 (m / 2)) (cX / (2 * phi 0 + 2 * C)),
    lt_min (lt_min one_pos (by linarith)) (by positivity), fun d h s hs hs₂ ↦ ?_⟩
  have hs1 : s ≤ 1 := hs₂.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsm : s ≤ m / 2 := hs₂.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsc : s ≤ cX / (2 * phi 0 + 2 * C) := hs₂.trans (min_le_right _ _)
  have hA : (crossPolytope (k + 2) d (by omega) m).Finite := crossPolytope_finite _ _ _ _
  have h1 := hone d h s hs hs1 hsm
  have h2 := distortion_swap_sites h m s
  have h3 := integral_mixedDifference_ge h hm hs hs1 (by linarith)
  rw [distortion_eq_maxVoronoiAffine hA ⟨_, ⟨0, Or.inl rfl⟩⟩,
    distortion_eq_maxVoronoiAffine (hA.sdiff.union ((finite_singleton _).insert _))
      ((insert_nonempty _ _).mono subset_union_right)]
  rw [distortion_eq_maxVoronoiAffine (hA.sdiff.union (finite_singleton _))
      ((singleton_nonempty _).mono subset_union_right),
    distortion_eq_maxVoronoiAffine hA ⟨_, ⟨0, Or.inl rfl⟩⟩] at h1
  rw [distortion_eq_maxVoronoiAffine (hA.sdiff.union (finite_singleton _))
      ((singleton_nonempty _).mono subset_union_right),
    distortion_eq_maxVoronoiAffine (hA.sdiff.union (finite_singleton _))
      ((singleton_nonempty _).mono subset_union_right)] at h2
  have hsc' : s * (2 * phi 0 + 2 * C) ≤ cX := (le_div_iff₀ (by positivity)).1 hsc
  have h4 := mul_le_mul_of_nonneg_right hsc' (sq_nonneg s)
  nlinarith

end B0071
