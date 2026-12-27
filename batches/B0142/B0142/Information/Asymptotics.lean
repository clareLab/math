module

public import B0142.Information.Lower

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {n D : ℕ} {m : Fin n → ℝ}

theorem tendsto_klFun_ratio_div {u : ℝ → ℝ} {a : ℝ}
    (hu : Tendsto (fun t ↦ u t / t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t ↦ klFun (1 + u t) / t ^ 2) (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have h := ht.mul hu
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (htt : 0 < t)
    field_simp
  have hsq : Tendsto (fun t ↦ (u t / t) ^ 2 / 2) (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) :=
    (hu.pow 2).div_const 2
  have hb : Tendsto (fun t ↦ 4 * (u t / t) ^ 2 * |u t|) (𝓝[>] 0) (𝓝 0) := by
    have h := ((hu.pow 2).const_mul 4).mul hu0.abs
    rwa [abs_zero, mul_zero] at h
  have hsm : ∀ᶠ t in 𝓝[>] (0 : ℝ), |u t| ≤ 1 / 2 := by
    filter_upwards [hu0.eventually
      (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with t ht
    simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  have hd : Tendsto (fun t ↦ klFun (1 + u t) / t ^ 2 - (u t / t) ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hsm, self_mem_nhdsWithin] with t h1 (h2 : 0 < t)
    have hk := abs_klFun_sub_le (s := 1 + u t) (by simpa using h1)
    simp only [add_sub_cancel_left] at hk
    have ht2 : 0 < t ^ 2 := by positivity
    have e : klFun (1 + u t) / t ^ 2 - (u t / t) ^ 2 / 2 =
        (klFun (1 + u t) - u t ^ 2 / 2) / t ^ 2 := by
      field_simp
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
    calc |klFun (1 + u t) - u t ^ 2 / 2| ≤ 4 * |u t| ^ 3 := hk
      _ = 4 * (u t / t) ^ 2 * |u t| * t ^ 2 := by
        field_simp
        rw [pow_succ, sq_abs]
        ring
  have h := hd.add hsq
  rw [zero_add] at h
  refine h.congr fun t ↦ ?_
  ring

theorem tendsto_information_integrand (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1)
    {v : Fin n → EuclideanSpace ℝ (Fin D)} (hv : ∀ i, ‖v i‖ ≤ 2) (hv0 : ∑ i, m i • v i = 0)
    (y : EuclideanSpace ℝ (Fin D)) :
    Tendsto (fun t : ℝ ↦ (∑ i, m i * (∑ j, m j * likelihoodRatio (t • v j) y) *
        klFun (likelihoodRatio (t • v i) y / ∑ j, m j * likelihoodRatio (t • v j) y)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (∑ i, m i * (⟪v i, y⟫ ^ 2 / 2))) := by
  obtain ⟨hS1, hSd⟩ := tendsto_atomicMixture_density hm hm1 hv hv0 y
  have hSpos : ∀ t : ℝ, 0 < ∑ j, m j * likelihoodRatio (t • v j) y := fun t ↦
    Finset.sum_pos (fun j _ ↦ mul_pos (hm j) (likelihoodRatio_pos _ _))
      (Finset.univ_nonempty_iff.2 ⟨⟨0, by
        by_contra h
        have hn : n = 0 := by omega
        subst hn
        simp at hm1⟩⟩)
  have hk : ∀ i, Tendsto (fun t : ℝ ↦ klFun (likelihoodRatio (t • v i) y /
      ∑ j, m j * likelihoodRatio (t • v j) y) / t ^ 2) (𝓝[>] 0) (𝓝 (⟪v i, y⟫ ^ 2 / 2)) := by
    intro i
    have hκ := tendsto_likelihoodRatio_sub_div (v i) y
    have hu : Tendsto (fun t : ℝ ↦ (likelihoodRatio (t • v i) y /
        ∑ j, m j * likelihoodRatio (t • v j) y - 1) / t) (𝓝[>] 0) (𝓝 ⟪v i, y⟫) := by
      have h := (hκ.sub hSd).div hS1 one_ne_zero
      rw [sub_zero, div_one] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (htt : 0 < t)
      have := (hSpos t).ne'
      simp only [Pi.div_apply]
      field_simp
      ring
    have h := tendsto_klFun_ratio_div hu
    refine h.congr fun t ↦ ?_
    rw [add_sub_cancel]
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦
    (tendsto_const_nhds (x := m i)).mul (hS1.mul (hk i))
  simp only [one_mul] at h
  refine h.congr fun t ↦ ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem eventually_information_atomicMixture_ge (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1)
    {v : Fin n → EuclideanSpace ℝ (Fin D)} (hv : ∀ i, ‖v i‖ ≤ 2) (hv0 : ∑ i, m i • v i = 0)
    {ζ : ℝ} (hζ : 0 < ζ) (hζb : ζ ≤ ∑ i, m i * (‖v i‖ ^ 2 / 2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ENNReal.ofReal ((∑ i, m i * (‖v i‖ ^ 2 / 2) - ζ) * t ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (∑ i, m i * (∑ j, m j * likelihoodRatio (t • v j) y) *
        klFun (likelihoodRatio (t • v i) y / ∑ j, m j * likelihoodRatio (t • v j) y))
          ∂stdGaussian (EuclideanSpace ℝ (Fin D)) := by
  set b := ∑ i, m i * (‖v i‖ ^ 2 / 2) with hb
  set F : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun t y ↦ ∑ i, m i *
    (∑ j, m j * likelihoodRatio (t • v j) y) *
      klFun (likelihoodRatio (t • v i) y / ∑ j, m j * likelihoodRatio (t • v j) y) with hF
  have hSpos : ∀ (t : ℝ) y, 0 < ∑ j, m j * likelihoodRatio (t • v j) y := fun t y ↦
    (exp_pos _).trans_le
      (atomicMixture_density_bounds (fun i ↦ (hm i).le) hm1 (fun j ↦ t • v j) y).1
  have hF0 : ∀ t y, 0 ≤ F t y := fun t y ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hm i).le (hSpos t y).le)
      (klFun_nonneg (div_nonneg (likelihoodRatio_pos _ _).le (hSpos t y).le))
  have hFc : ∀ t, Continuous (F t) := fun t ↦ continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul (continuous_atomicMixture_density m (fun j ↦ t • v j))).mul
      (continuous_klFun.comp ((continuous_likelihoodRatio.comp
        (continuous_const.prodMk continuous_id)).div
          (continuous_atomicMixture_density m (fun j ↦ t • v j)) fun y ↦ (hSpos t y).ne'))
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      ∫⁻ y, ENNReal.ofReal (F t y / t ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin D)) ≤
        ENNReal.ofReal (b - ζ) := by
    refine hcon.mp (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) hlt ↦ ?_)
    rw [not_le] at hlt
    have ht2 : 0 < t ^ 2 := by positivity
    have e : ∀ y, ENNReal.ofReal (F t y / t ^ 2) =
        ENNReal.ofReal (F t y) * ENNReal.ofReal (t ^ 2)⁻¹ := fun y ↦ by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (hF0 t y)]
    simp_rw [e]
    rw [lintegral_mul_const _ (hFc t).measurable.ennreal_ofReal]
    calc (∫⁻ y, ENNReal.ofReal (F t y) ∂stdGaussian (EuclideanSpace ℝ (Fin D))) *
          ENNReal.ofReal (t ^ 2)⁻¹ ≤ ENNReal.ofReal ((b - ζ) * t ^ 2) *
            ENNReal.ofReal (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hlt.le (by simp)
      _ = ENNReal.ofReal (b - ζ) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) ht2.le), mul_assoc,
            mul_inv_cancel₀ ht2.ne', mul_one]
  have hfat := lintegral_liminf_le' (μ := stdGaussian (EuclideanSpace ℝ (Fin D)))
    (u := 𝓝[>] (0 : ℝ)) (f := fun t y ↦ ENNReal.ofReal (F t y / t ^ 2))
    fun t ↦ ((hFc t).measurable.div_const _).ennreal_ofReal.aemeasurable
  have hlim : ∀ y, liminf (fun t ↦ ENNReal.ofReal (F t y / t ^ 2)) (𝓝[>] 0) =
      ENNReal.ofReal (∑ i, m i * (⟪v i, y⟫ ^ 2 / 2)) := fun y ↦
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_information_integrand hm hm1 hv hv0 y)).liminf_eq
  simp_rw [hlim] at hfat
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin D) ↦ ∑ i, m i * (⟪v i, y⟫ ^ 2 / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin D))) :=
    integrable_finsetSum _ fun i _ ↦ ((integrable_inner_pow (v i) 2).div_const 2).const_mul _
  have hval : ∫ y, ∑ i, m i * (⟪v i, y⟫ ^ 2 / 2) ∂stdGaussian (EuclideanSpace ℝ (Fin D)) = b := by
    rw [integral_finsetSum _ fun i _ ↦ ((integrable_inner_pow (v i) 2).div_const 2).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_div, integral_inner_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ Finset.sum_nonneg
    fun i _ ↦ mul_nonneg (hm i).le (by positivity)), hval] at hfat
  have h2 := hfat.trans (liminf_le_of_frequently_le' hfreq)
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
  linarith

end B0142
