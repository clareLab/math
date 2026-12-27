module

public import B0142.Stein.Covariance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem abs_sq_min_sub_sq_min_le {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    |min |x| c ^ 2 - min |y| c ^ 2| ≤ 2 * c * |x - y| := by
  have h1 : |min |x| c - min |y| c| ≤ |x - y| := by
    have := abs_min_sub_min_le_max |x| c |y| c
    rw [sub_self, abs_zero] at this
    exact this.trans (max_le (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg _))
  have h2 : 0 ≤ min |x| c + min |y| c :=
    add_nonneg (le_min (abs_nonneg _) hc) (le_min (abs_nonneg _) hc)
  have h3 : min |x| c + min |y| c ≤ 2 * c := by
    linarith [min_le_right |x| c, min_le_right |y| c]
  rw [sq, sq, mul_self_sub_mul_self, abs_mul, abs_of_nonneg h2]
  exact mul_le_mul h3 h1 (abs_nonneg _) (by linarith)

theorem sq_min_le_sq {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : min |x| c ^ 2 ≤ x ^ 2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (le_min (abs_nonneg _) hc) (min_le_left _ _) 2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y V : Ω → ℝ}

theorem integral_sq_sub_one_mul_nonneg_of_convexOn_quantile (hY : Measurable Y)
    (hV : Measurable V) (hYlaw : P.map Y = gaussianReal 0 1)
    (hV2 : Integrable (fun ω ↦ V ω ^ 2) P)
    (hcq : ∀ s > 0, ConvexOn ℝ univ
      (fun z ↦ quantile (P.map fun ω ↦ Y ω + s * V ω) (normalCDF z))) :
    0 ≤ ∫ ω, (Y ω ^ 2 - 1) * V ω ∂P := by
  set γ := gaussianReal 0 1 with hγ
  set v := ∫ ω, V ω ^ 2 ∂P with hv
  have hv0 : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  set A := ∫ ω, (Y ω ^ 2 - 1) * V ω ∂P with hA
  set g : ℕ → ℝ → ℝ := fun K x ↦ x ^ 2 - min |x| ((K : ℝ) + 1) ^ 2 with hgdef
  have hc0 : ∀ K : ℕ, (0 : ℝ) ≤ (K : ℝ) + 1 := fun K ↦ by positivity
  have hg0 : ∀ K x, 0 ≤ g K x ∧ g K x ≤ x ^ 2 := fun K x ↦ by
    have := sq_min_le_sq (hc0 K) x
    have h2 := sq_nonneg (min |x| ((K : ℝ) + 1))
    simp only [hgdef]
    constructor <;> linarith
  have hgc : ∀ K, Continuous (g K) := fun K ↦ by simp only [hgdef]; fun_prop
  have hdom : Integrable (fun z : ℝ ↦ (1 + |z|) ^ 4 * exp (0 * |z|)) γ :=
    integrable_one_add_abs_pow_mul_exp 4 0
  have hg2 : ∀ K, Integrable (fun z ↦ g K z ^ 2) γ := by
    intro K
    refine hdom.mono' ((hgc K).pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [zero_mul, exp_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨h1, h2⟩ := hg0 K z
    have h3 : g K z ^ 2 ≤ (z ^ 2) ^ 2 := pow_le_pow_left₀ h1 h2 2
    have h4 : (z ^ 2) ^ 2 ≤ (1 + |z|) ^ 4 := by
      rw [← sq_abs z, ← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4
    linarith
  set ε : ℕ → ℝ := fun K ↦ √(∫ z, g K z ^ 2 ∂γ) with hε
  have hV1 : Integrable V P := integrable_of_sq hV.aestronglyMeasurable hV2
  have hY2 : ∀ K, Integrable (fun ω ↦ g K (Y ω) ^ 2) P := fun K ↦
    integrable_comp_of_map (φ := fun z ↦ g K z ^ 2) hY hYlaw
      ((hgc K).pow 2).aestronglyMeasurable (hg2 K)
  have hYg : ∀ K, ∫ ω, g K (Y ω) ^ 2 ∂P = ∫ z, g K z ^ 2 ∂γ := fun K ↦
    integral_comp_eq_of_map (φ := fun z ↦ g K z ^ 2) hY hYlaw ((hgc K).pow 2).aestronglyMeasurable
  have hsqrt : ∀ K {x : ℝ}, x ^ 2 ≤ (∫ z, g K z ^ 2 ∂γ) * v → |x| ≤ ε K * √v := by
    intro K x hx
    have := Real.abs_le_sqrt hx
    rwa [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at this
  have step : ∀ K : ℕ, ∀ s > 0,
      -2 * ε K * √v - 4 * ((K : ℝ) + 1) * v * s ≤ A := by
    intro K s hs
    set c : ℝ := (K : ℝ) + 1 with hc
    have hcpos : 0 ≤ c := hc0 K
    set ν := P.map fun ω ↦ Y ω + s * V ω with hν
    have hYsm : Measurable fun ω ↦ Y ω + s * V ω := hY.add (hV.const_mul s)
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hYsm.aemeasurable).2 inferInstance
    set Q := fun z ↦ quantile ν (normalCDF z) with hQ
    have hQm : Monotone Q := monotone_quantile_normalCDF
    have hQlaw : γ.map Q = ν := map_quantile_normalCDF
    obtain ⟨hQ2, hQv⟩ := integral_sq_sub_le_of_map hY hV hYlaw hV2 hQm hQlaw
    set D := fun z ↦ (Q z - z) / s with hD
    have hDm : Measurable D := (hQm.measurable.sub measurable_id).div_const s
    have hD2 : Integrable (fun z ↦ D z ^ 2) γ :=
      (hQ2.div_const (s ^ 2)).congr (ae_of_all _ fun z ↦ by simp only [hD]; ring)
    have hDv : ∫ z, D z ^ 2 ∂γ ≤ v := by
      have e : ∫ z, D z ^ 2 ∂γ = (∫ z, (Q z - z) ^ 2 ∂γ) / s ^ 2 := by
        rw [← integral_div]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [hD]
        ring
      rw [e, div_le_iff₀ (by positivity)]
      linarith
    have hDc : ConvexOn ℝ univ D := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have h := (hcq s hs).2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at h ⊢
      simp only [hD]
      rw [div_le_iff₀ hs]
      have e : (a * ((Q x - x) / s) + b * ((Q y - y) / s)) * s =
          a * Q x + b * Q y - (a * x + b * y) := by
        field_simp
        ring
      rw [e]
      linarith
    have T4 : 0 ≤ ∫ z, (z ^ 2 - 1) * D z ∂γ := integral_sq_sub_one_mul_nonneg hDc hD2
    set hK : ℝ → ℝ := fun x ↦ min |x| c ^ 2 - 1 with hhK
    have hKc : Continuous hK := by simp only [hhK]; fun_prop
    have hKL : ∀ x y, |hK x - hK y| ≤ 2 * c * |x - y| := fun x y ↦ by
      simp only [hhK, sub_sub_sub_cancel_right]
      exact abs_sq_min_sub_sq_min_le hcpos x y
    have hKM : ∀ x, |hK x| ≤ c ^ 2 + 1 := fun x ↦ by
      have h1 := sq_nonneg (min |x| c)
      have h2 : min |x| c ^ 2 ≤ c ^ 2 :=
        pow_le_pow_left₀ (le_min (abs_nonneg _) hcpos) (min_le_right _ _) 2
      simp only [hhK]
      rw [abs_le]
      constructor <;> linarith
    have T2 := abs_integral_test_sub_le hY hV hYlaw hV2 hQm hQlaw hQ2 hKc hKL hKM
    have hKD : ∫ z, hK z * D z ∂γ = (∫ z, hK z * (Q z - z) ∂γ) / s := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [hD]
      ring
    have T2' : |∫ z, hK z * D z ∂γ - ∫ ω, hK (Y ω) * V ω ∂P| ≤ 4 * c * v * s := by
      rw [hKD]
      have e : (∫ z, hK z * (Q z - z) ∂γ) / s - ∫ ω, hK (Y ω) * V ω ∂P =
          (∫ z, hK z * (Q z - z) ∂γ - s * ∫ ω, hK (Y ω) * V ω ∂P) / s := by
        field_simp
      rw [e, abs_div, abs_of_pos hs, div_le_iff₀ hs]
      calc _ ≤ 2 * c * (∫ z, (Q z - z) ^ 2 ∂γ + s ^ 2 * v) := T2
        _ ≤ 2 * c * (s ^ 2 * v + s ^ 2 * v) := by gcongr
        _ = 4 * c * v * s * s := by ring
    have hgD : |∫ z, g K z * D z ∂γ| ≤ ε K * √v := by
      refine hsqrt K ?_
      have := sq_integral_mul_le ((hgc K).aestronglyMeasurable) hDm.aestronglyMeasurable
        (hg2 K) hD2
      exact this.trans (mul_le_mul_of_nonneg_left hDv (integral_nonneg fun _ ↦ sq_nonneg _))
    have hgY : |∫ ω, g K (Y ω) * V ω ∂P| ≤ ε K * √v := by
      refine hsqrt K ?_
      have := sq_integral_mul_le (f := fun ω ↦ g K (Y ω))
        ((hgc K).measurable.comp hY).aestronglyMeasurable
        hV.aestronglyMeasurable (hY2 K) hV2
      rwa [hYg K] at this
    have iKY : Integrable (fun ω ↦ hK (Y ω) * V ω) P := by
      refine (hV1.abs.const_mul (c ^ 2 + 1)).mono'
        ((hKc.measurable.comp hY).mul hV).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hKM _) (abs_nonneg _)
    have igY : Integrable (fun ω ↦ g K (Y ω) * V ω) P :=
      integrable_mul_of_sq ((hgc K).measurable.comp hY).aestronglyMeasurable
        hV.aestronglyMeasurable (hY2 K) hV2
    have hD1 : Integrable D γ := integrable_of_sq hDm.aestronglyMeasurable hD2
    have iKD : Integrable (fun z ↦ hK z * D z) γ := by
      refine (hD1.abs.const_mul (c ^ 2 + 1)).mono'
        (hKc.measurable.mul hDm).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hKM _) (abs_nonneg _)
    have igD : Integrable (fun z ↦ g K z * D z) γ :=
      integrable_mul_of_sq (hgc K).aestronglyMeasurable hDm.aestronglyMeasurable (hg2 K) hD2
    have hsplitY : A = ∫ ω, hK (Y ω) * V ω ∂P + ∫ ω, g K (Y ω) * V ω ∂P := by
      rw [hA, ← integral_add iKY igY]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [hhK, hgdef, hc]
      ring
    have hsplitD : ∫ z, (z ^ 2 - 1) * D z ∂γ = ∫ z, hK z * D z ∂γ + ∫ z, g K z * D z ∂γ := by
      rw [← integral_add iKD igD]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [hhK, hgdef, hc]
      ring
    have a1 := (abs_le.1 hgY).1
    have a2 := (abs_le.1 T2').2
    have a3 := (abs_le.1 hgD).2
    linarith
  have hlimS : ∀ K : ℕ, -2 * ε K * √v ≤ A := by
    intro K
    have ht : Tendsto (fun s : ℝ ↦ -2 * ε K * √v - 4 * ((K : ℝ) + 1) * v * s) (𝓝[>] 0)
        (𝓝 (-2 * ε K * √v)) := by
      have h := (tendsto_const_nhds (x := -2 * ε K * √v)).sub
        ((tendsto_const_nhds (x := 4 * ((K : ℝ) + 1) * v)).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
      rw [mul_zero, sub_zero] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    exact le_of_tendsto ht (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact step K s hs)
  have hint0 : Tendsto (fun K : ℕ ↦ ∫ z, g K z ^ 2 ∂γ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := γ)
      (F := fun K : ℕ ↦ fun z ↦ g K z ^ 2) (f := fun _ ↦ 0)
      (fun z ↦ (1 + |z|) ^ 4 * exp (0 * |z|))
      (fun K ↦ ((hgc K).pow 2).aestronglyMeasurable) hdom
      (fun K ↦ ae_of_all _ fun z ↦ by
        rw [zero_mul, exp_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        obtain ⟨h1, h2⟩ := hg0 K z
        have h3 : g K z ^ 2 ≤ (z ^ 2) ^ 2 := pow_le_pow_left₀ h1 h2 2
        have h4 : (z ^ 2) ^ 2 ≤ (1 + |z|) ^ 4 := by
          rw [← sq_abs z, ← pow_mul]
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4
        linarith)
      (ae_of_all _ fun z ↦ by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge |z|
        filter_upwards [eventually_ge_atTop N] with K hK
        have h1 : |z| ≤ (K : ℝ) + 1 := by
          have : (N : ℝ) ≤ K := by exact_mod_cast hK
          linarith
        simp only [hgdef, min_eq_left h1, sq_abs, sub_self]
        norm_num)
    simpa using h
  have hε0 : Tendsto (fun K ↦ -2 * ε K * √v) atTop (𝓝 0) := by
    have h := (hint0.sqrt).const_mul (-2)
    rw [Real.sqrt_zero, mul_zero] at h
    have h2 := h.mul_const √v
    rw [zero_mul] at h2
    exact h2
  exact le_of_tendsto' hε0 hlimS

end B0142
