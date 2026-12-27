module

public import B0142.Convex.MonotoneAntitone
public import B0142.Coupling.Square
public import B0142.Detection.Reduction
public import B0142.Limit.Divergence

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem ofReal_sq_min_le_lintegral (y : ℝ) :
    ENNReal.ofReal (min (max y 0) 2 ^ 2) ≤
      ∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (y - u) := by
  set y' := min (max y 0) 2 with hy'
  have h0 : 0 ≤ y' := le_min (le_max_right _ _) (by norm_num)
  have h2 : y' ≤ 2 := min_le_right _ _
  rw [ofReal_sq_eq_lintegral_of_nonneg h0, ← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 by norm_num),
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hz : ∫⁻ u in Ioi (2 : ℝ), 2 * (ENNReal.ofReal (y' - u) + ENNReal.ofReal (-y' - u)) =
      0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun u hu ↦ by
      have : (2 : ℝ) < u := hu
      rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos (by linarith)]
      simp]
    simp
  rw [hz, add_zero]
  refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  rw [ENNReal.ofReal_of_nonpos (by linarith : -y' - u ≤ 0), add_zero]
  have : ENNReal.ofReal (y' - u) ≤ ENNReal.ofReal (y - u) := by
    rcases le_total 0 y with hy | hy
    · refine ENNReal.ofReal_le_ofReal ?_
      have : y' ≤ y := (min_le_left _ _).trans (max_eq_left hy).le
      linarith
    · have : y' = 0 := by
        rw [hy', max_eq_right hy]
        norm_num
      rw [this, ENNReal.ofReal_of_nonpos (by linarith)]
      positivity
  exact mul_le_mul' le_rfl this

theorem lintegral_Ioc_le_sq (x : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (x - (1 + u)) ≤ ENNReal.ofReal ((x - 1) ^ 2) := by
  rw [ofReal_sq_eq_lintegral]
  refine (lintegral_mono_set Ioc_subset_Ioi_self).trans (lintegral_mono fun u ↦ ?_)
  rw [sub_sub]
  exact mul_le_mul' le_rfl le_self_add

theorem lintegral_Ioc_le_linear (x : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (x - (1 + u)) ≤ ENNReal.ofReal (4 * (x - 1)) := by
  calc ∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (x - (1 + u))
      ≤ ∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (x - 1) := by
        refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
        have : 0 < u := hu.1
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal (4 * (x - 1)) := by
        rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ← ENNReal.ofReal_ofNat 2, sub_zero, mul_comm, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num

theorem nonneg_of_divergence_bounds {ψ : ℝ → ℝ}
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    {s : ℝ} (hs : 0 < s) : 0 ≤ ψ s := by
  rcases le_total s 2 with h | h
  · exact le_trans (by positivity) (hψ1 s hs h)
  · exact le_trans (by linarith) (hψ2 s h)

theorem lintegral_Ioc_le_divergence {ψ : ℝ → ℝ}
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (s - (1 + u)) ≤ ENNReal.ofReal (32 * ψ s) := by
  rcases le_total s 2 with h | h
  · refine (lintegral_Ioc_le_sq s).trans (ENNReal.ofReal_le_ofReal ?_)
    have := hψ1 s hs h
    have h0 := nonneg_of_divergence_bounds hψ1 hψ2 hs
    linarith
  · refine (lintegral_Ioc_le_linear s).trans (ENNReal.ofReal_le_ofReal ?_)
    have := hψ2 s h
    linarith

theorem lintegral_sq_min_countermonotone_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) {f g : ℝ → ℝ} (hf : Monotone f) (hg : Antitone g)
    (hfA : μ.map f = P.map A) (hgB : μ.map g = P.map B) :
    ∫⁻ z, ENNReal.ofReal (min (max (f z + g z - 1) 0) 2 ^ 2) ∂μ ≤
      ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (A ω + B ω - (1 + u))) ∂P := by
  have hfm := hf.measurable
  have hgm := hg.measurable
  calc ∫⁻ z, ENNReal.ofReal (min (max (f z + g z - 1) 0) 2 ^ 2) ∂μ
      ≤ ∫⁻ z, (∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (f z + g z - (1 + u))) ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        have h := ofReal_sq_min_le_lintegral (f z + g z - 1)
        simp_rw [sub_sub] at h
        exact h
    _ ≤ _ := by
        have m1 : Measurable (Function.uncurry fun (z : ℝ) (u : ℝ) ↦
            2 * ENNReal.ofReal (f z + g z - (1 + u))) := by
          have : Measurable fun p : ℝ × ℝ ↦ f p.1 + g p.1 - (1 + p.2) :=
            ((hfm.comp measurable_fst).add (hgm.comp measurable_fst)).sub
              (measurable_const.add measurable_snd)
          exact measurable_const.mul this.ennreal_ofReal
        have m2 : Measurable (Function.uncurry fun (ω : Ω) (u : ℝ) ↦
            2 * ENNReal.ofReal (A ω + B ω - (1 + u))) := by
          have : Measurable fun p : Ω × ℝ ↦ A p.1 + B p.1 - (1 + p.2) :=
            ((hA.comp measurable_fst).add (hB.comp measurable_fst)).sub
              (measurable_const.add measurable_snd)
          exact measurable_const.mul this.ennreal_ofReal
        rw [lintegral_lintegral_swap m1.aemeasurable, lintegral_lintegral_swap m2.aemeasurable]
        refine lintegral_mono fun u ↦ ?_
        rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact lintegral_posPart_countermonotone_le hA hB hf hg hfA hgB _

variable {d : ℕ}

theorem exists_quantile_domination {M N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hMpos : ∀ x, 0 < M x) (hNpos : ∀ x, 0 < N x) (hMc : Continuous M) (hNc : Continuous N)
    (hMl : ConvexOn ℝ univ fun x ↦ log (M x)) (hNl : ConvexOn ℝ univ fun x ↦ log (N x))
    (hMi : Integrable M (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hNi : Integrable N (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hS : ∫ x, (M x + N x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1)
    {ψ : ℝ → ℝ} (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (M x + N x)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) {D : ℝ}
    (hD : ∫ x, |M x + N x - 1| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ D) :
    ∃ f e : ℝ → ℝ, Measurable f ∧ Measurable e ∧
      (gaussianReal 0 1).map f = (stdGaussian (EuclideanSpace ℝ (Fin d))).map M ∧
      (∀ z, 0 ≤ e z) ∧ (∀ z, e z ≤ 2) ∧
      ∫ z, e z ^ 2 ∂gaussianReal 0 1 ≤
        32 * ∫ x, ψ (M x + N x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      ∀ z, |min (f z) 2 - ∫ x, M x ∂stdGaussian (EuclideanSpace ℝ (Fin d))| ≤
        60000 * (√((∫ x, M x ∂stdGaussian (EuclideanSpace ℝ (Fin d))) * D) + D) * (1 + |z|) +
          e z := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set μ := gaussianReal 0 1 with hμ
  set p := ∫ x, M x ∂γ with hp
  obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := exists_monotone_quantile hMpos hMc hMl
  obtain ⟨g, hg1, hg2, hg3, hg4, hg5⟩ := exists_antitone_quantile hNpos hNc hNl
  have hfm : Measurable f := hf2.measurable
  have hgm : Measurable g := hg2.measurable
  have hMm := hMc.measurable
  have hNm := hNc.measurable
  set e : ℝ → ℝ := fun z ↦ min (max (f z + g z - 1) 0) 2 with he
  have hem : Measurable e := by fun_prop
  have hcoup := lintegral_abs_countermonotone_le (P := γ) (μ := μ) hMm hNm hf2 hg2 hf5 hg5 1
  have hBint : Integrable (fun y ↦ |M y + N y - 1|) γ :=
    ((hMi.add hNi).sub (integrable_const 1)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hBint (ae_of_all _ fun _ ↦ abs_nonneg _)] at hcoup
  have hHm : Measurable fun z ↦ |f z + g z - 1| := by fun_prop
  have hint : Integrable (fun z ↦ |f z + g z - 1|) μ := by
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact hcoup.trans_lt ENNReal.ofReal_lt_top
  have hD0 : 0 ≤ D := le_trans (integral_nonneg fun _ ↦ abs_nonneg _) hD
  have hη : ∫ z, |f z + g z - 1| ∂μ ≤ D := by
    refine le_trans ?_ hD
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact hcoup
  obtain ⟨hfi, hfp⟩ := integrable_and_integral_of_map_eq hMm hfm hf5 hMi
  have pair := abs_sub_integral_le_of_monotone_antitone hf1 hg1 hf2 hg2 hf3 hg3 hf4 hg4 hfi hint hη
  rw [hfp] at pair
  have hp0 : 0 ≤ p := integral_nonneg fun x ↦ (hMpos x).le
  have hN0 : 0 ≤ ∫ x, N x ∂γ := integral_nonneg fun x ↦ (hNpos x).le
  have hp1 : p ≤ 1 := by
    rw [integral_add hMi hNi] at hS
    linarith
  have hψ0 : ∀ x, 0 ≤ ψ (M x + N x) := fun x ↦
    nonneg_of_divergence_bounds hψ1 hψ2 (add_pos (hMpos x) (hNpos x))
  refine ⟨f, e, hfm, hem, hf5, fun z ↦ le_min (le_max_right _ _) (by norm_num),
    fun z ↦ min_le_right _ _, ?_, fun z ↦ ?_⟩
  · have he2 : Integrable (fun z ↦ e z ^ 2) μ := by
      refine Integrable.of_bound (by fun_prop) 4 (ae_of_all _ fun z ↦ ?_)
      have h1 : 0 ≤ e z := le_min (le_max_right _ _) (by norm_num)
      have h2 : e z ≤ 2 := min_le_right _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hl := lintegral_sq_min_countermonotone_le hMm hNm hf2 hg2 hf5 hg5 (P := γ) (μ := μ)
    have hr : ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) 2, 2 * ENNReal.ofReal (M ω + N ω - (1 + u))) ∂γ ≤
        ∫⁻ ω, ENNReal.ofReal (32 * ψ (M ω + N ω)) ∂γ :=
      lintegral_mono fun ω ↦ lintegral_Ioc_le_divergence hψ1 hψ2 (add_pos (hMpos ω) (hNpos ω))
    rw [← ofReal_integral_eq_lintegral_ofReal (hψi.const_mul 32)
      (ae_of_all _ fun x ↦ mul_nonneg (by norm_num) (hψ0 x))] at hr
    rw [← ofReal_integral_eq_lintegral_ofReal he2 (ae_of_all _ fun _ ↦ sq_nonneg _)] at hl
    have := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦
      mul_nonneg (by norm_num) (hψ0 x))).1 (hl.trans hr)
    rwa [integral_const_mul] at this
  · have hu0 : 0 ≤ 60000 * (√(p * D) + D) * (1 + |z|) :=
      mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (sqrt_nonneg _) hD0)) (by positivity)
    have hpz := pair z
    have hm1 : 0 < min (f z) 2 := lt_min (hf1 z) (by norm_num)
    have hm2 : min (f z) 2 ≤ 2 := min_le_right _ _
    rcases le_total (max (f z + g z - 1) 0) 2 with h2 | h2
    · have hez : e z = max (f z + g z - 1) 0 := min_eq_left h2
      rw [hez]
      refine le_trans ?_ hpz
      rcases le_total (f z) 2 with hf | hf
      · rw [min_eq_left hf]
      · rw [min_eq_right hf, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    · have hez : e z = 2 := min_eq_right h2
      rw [hez, abs_le]
      constructor <;> linarith

end B0142
