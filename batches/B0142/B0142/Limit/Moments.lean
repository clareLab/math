module

public import B0142.Limit.Domination
public import B0142.Stein.Covariance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

variable {ψ : ℝ → ℝ}

theorem abs_sub_one_le_divergence (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s) {s : ℝ} (hs : 0 < s) :
    |s - 1| ≤ 2 * √(ψ s) + 8 * ψ s := by
  have h0 := nonneg_of_divergence_bounds hψ1 hψ2 hs
  rcases le_total s 2 with h | h
  · have h1 := hψ1 s hs h
    have h2 : |s - 1| ≤ 2 * √(ψ s) := by
      rw [← sqrt_sq (abs_nonneg _), sq_abs, ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← sqrt_mul
        (by norm_num)]
      exact sqrt_le_sqrt (by linarith)
    linarith
  · have h1 := hψ2 s h
    rw [abs_of_nonneg (by linarith)]
    linarith [sqrt_nonneg (ψ s)]

theorem sq_truncation_le (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s) {s : ℝ} (hs : 0 < s) : (min s 2 - 1) ^ 2 ≤ 4 * ψ s := by
  rcases le_total s 2 with h | h
  · rw [min_eq_left h]
    linarith [hψ1 s hs h]
  · rw [min_eq_right h]
    linarith [hψ2 s h]

theorem indicator_gt_two_le (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s) {s : ℝ} (hs : 0 < s) :
    (Ioi (2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s ≤ 4 * ψ s := by
  by_cases h : s ∈ Ioi (2 : ℝ)
  · rw [indicator_of_mem h]
    have : (2 : ℝ) < s := h
    linarith [hψ2 s this.le]
  · rw [indicator_of_notMem h]
    linarith [nonneg_of_divergence_bounds hψ1 hψ2 hs]

theorem max_sub_two_le (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s) {s : ℝ} (hs : 0 < s) : max (s - 2) 0 ≤ 8 * ψ s := by
  have h0 := nonneg_of_divergence_bounds hψ1 hψ2 hs
  refine max_le ?_ (by linarith)
  rcases le_total s 2 with h | h
  · linarith
  · linarith [hψ2 s h]

theorem integral_abs_sub_one_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : α → ℝ} (hS : ∀ x, 0 < S x) (hSm : Measurable S)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψm : Measurable ψ) (hψi : Integrable (fun x ↦ ψ (S x)) μ) :
    Integrable (fun x ↦ |S x - 1|) μ ∧
      ∫ x, |S x - 1| ∂μ ≤ 2 * √(∫ x, ψ (S x) ∂μ) + 8 * ∫ x, ψ (S x) ∂μ := by
  have h0 : ∀ x, 0 ≤ ψ (S x) := fun x ↦ nonneg_of_divergence_bounds hψ1 hψ2 (hS x)
  have hsq : Integrable (fun x ↦ √(ψ (S x))) μ := by
    refine (hψi.add (integrable_const 1)).mono' (hψm.comp hSm).sqrt.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    have := h0 x
    simp only [Pi.add_apply]
    nlinarith [sq_sqrt this, sqrt_nonneg (ψ (S x)), sq_nonneg (√(ψ (S x)) - 1)]
  have hR : Integrable (fun x ↦ 2 * √(ψ (S x)) + 8 * ψ (S x)) μ :=
    (hsq.const_mul 2).add (hψi.const_mul 8)
  have hI : Integrable (fun x ↦ |S x - 1|) μ :=
    hR.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_sub_one_le_divergence hψ1 hψ2 (hS x))
  refine ⟨hI, ?_⟩
  refine (integral_mono hI hR fun x ↦ abs_sub_one_le_divergence hψ1 hψ2 (hS x)).trans ?_
  rw [integral_add (hsq.const_mul 2) (hψi.const_mul 8), integral_const_mul, integral_const_mul]
  have hcs := sq_integral_mul_le (μ := μ) (f := fun x ↦ √(ψ (S x))) (g := fun _ ↦ (1 : ℝ))
    hsq.aestronglyMeasurable aestronglyMeasurable_const
    (hψi.congr (ae_of_all _ fun x ↦ (sq_sqrt (h0 x)).symm)) (integrable_const _)
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  have e : ∫ x, √(ψ (S x)) ^ 2 ∂μ = ∫ x, ψ (S x) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ sq_sqrt (h0 x))
  rw [e] at hcs
  have hle : ∫ x, √(ψ (S x)) ∂μ ≤ √(∫ x, ψ (S x) ∂μ) := by
    rw [← sqrt_sq (integral_nonneg fun x ↦ sqrt_nonneg _)]
    exact sqrt_le_sqrt hcs
  linarith

variable {d : ℕ}

theorem integrable_tail_bound (R : ℝ) :
    Integrable (fun z : ℝ ↦ max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0) (gaussianReal 0 1) := by
  refine ((((integrable_const 1).add integrable_sq_gaussianReal).const_mul
    (4 * 300000 ^ 2)).add (integrable_const |R|)).mono' (by fun_prop)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  simp only [Pi.add_apply]
  refine max_le ?_ (by positivity)
  have : (1 + |z|) ^ 2 ≤ 2 * (1 + z ^ 2) := by
    nlinarith [sq_nonneg (1 - |z|), sq_abs z]
  nlinarith [neg_abs_le R]

theorem integral_tail_truncation_le {M N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hMpos : ∀ x, 0 < M x) (hNpos : ∀ x, 0 < N x) (hMc : Continuous M) (hNc : Continuous N)
    (hMl : ConvexOn ℝ univ fun x ↦ log (M x)) (hNl : ConvexOn ℝ univ fun x ↦ log (N x))
    (hMi : Integrable M (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hNi : Integrable N (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hS : ∫ x, (M x + N x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (M x + N x)) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hJ : ∫ x, ψ (M x + N x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ τ ^ 4)
    (hD : ∫ x, |M x + N x - 1| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 3 * τ ^ 2) (R : ℝ) :
    ∫ x, max (((min (M x) 2 - ∫ y, M y ∂stdGaussian (EuclideanSpace ℝ (Fin d))) / τ) ^ 2 - R) 0
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 ∂gaussianReal 0 1 + 64 * τ ^ 2 := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set μ := gaussianReal 0 1 with hμ
  set p := ∫ y, M y ∂γ with hp
  obtain ⟨f, e, hfm, hem, hfM, he0, he2, hei, hpt⟩ := exists_quantile_domination hMpos hNpos hMc
    hNc hMl hNl hMi hNi hS hψ1 hψ2 hψi hD
  have hp0 : 0 ≤ p := integral_nonneg fun x ↦ (hMpos x).le
  have hp1 : p ≤ 1 := by
    rw [integral_add hMi hNi] at hS
    linarith [integral_nonneg (μ := γ) fun x ↦ (hNpos x).le]
  set G : ℝ → ℝ := fun y ↦ max (((min y 2 - p) / τ) ^ 2 - R) 0 with hG
  have hGc : Continuous G := by fun_prop
  have hlaw : ∫ x, G (M x) ∂γ = ∫ z, G (f z) ∂μ := by
    rw [← integral_map hMc.measurable.aemeasurable hGc.aestronglyMeasurable, ← hfM,
      integral_map hfm.aemeasurable hGc.aestronglyMeasurable]
  have hGb : ∀ y, 0 < y → G y ≤ 4 / τ ^ 2 + |R| := by
    intro y hy
    refine max_le ?_ (by positivity)
    have h1 : 0 < min y 2 := lt_min hy (by norm_num)
    have h2 : min y 2 ≤ 2 := min_le_right _ _
    have h3 : (min y 2 - p) ^ 2 ≤ 4 := by nlinarith
    rw [div_pow]
    have : (min y 2 - p) ^ 2 / τ ^ 2 ≤ 4 / τ ^ 2 :=
      div_le_div_of_nonneg_right h3 (by positivity)
    linarith [neg_abs_le R]
  have hfpos : ∀ᵐ z ∂μ, 0 < f z := by
    have h1 : μ (f ⁻¹' Iic 0) = 0 := by
      rw [← Measure.map_apply hfm measurableSet_Iic, hfM,
        Measure.map_apply hMc.measurable measurableSet_Iic]
      have : M ⁻¹' Iic 0 = ∅ :=
        eq_empty_iff_forall_notMem.2 fun x hx ↦ absurd (hMpos x) (not_lt.2 hx)
      rw [this, measure_empty]
    rw [ae_iff]
    convert h1 using 2
    ext z
    simp
  have hLi : Integrable (fun z ↦ G (f z)) μ := by
    refine Integrable.of_bound (hGc.measurable.comp hfm).aestronglyMeasurable (4 / τ ^ 2 + |R|)
      (hfpos.mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact hGb _ hz
  have he2i : Integrable (fun z ↦ e z ^ 2) μ :=
    Integrable.of_bound (by fun_prop) 4 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [he0 z, he2 z])
  have hRi : Integrable (fun z ↦ max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 +
      2 / τ ^ 2 * e z ^ 2) μ := (integrable_tail_bound R).add (he2i.const_mul _)
  have hpw : ∀ z, G (f z) ≤ max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 + 2 / τ ^ 2 * e z ^ 2 := by
    intro z
    have hz := hpt z
    rw [← hp] at hz
    have hs3 : √(p * (3 * τ ^ 2)) ≤ 2 * τ := by
      rw [show 2 * τ = √((2 * τ) ^ 2) from (sqrt_sq (by positivity)).symm]
      exact sqrt_le_sqrt (by nlinarith)
    have ha : 60000 * (√(p * (3 * τ ^ 2)) + 3 * τ ^ 2) * (1 + |z|) ≤
        300000 * τ * (1 + |z|) := by
      have : √(p * (3 * τ ^ 2)) + 3 * τ ^ 2 ≤ 5 * τ := by nlinarith
      have h1 : 0 ≤ 1 + |z| := by positivity
      nlinarith
    have hb : |min (f z) 2 - p| ≤ 300000 * τ * (1 + |z|) + e z := by linarith
    have hsq : (min (f z) 2 - p) ^ 2 ≤ 2 * (300000 * τ * (1 + |z|)) ^ 2 + 2 * e z ^ 2 := by
      have h0 : 0 ≤ 300000 * τ * (1 + |z|) + e z := le_trans (abs_nonneg _) hb
      have : (min (f z) 2 - p) ^ 2 ≤ (300000 * τ * (1 + |z|) + e z) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      nlinarith [sq_nonneg (300000 * τ * (1 + |z|) - e z)]
    have hdiv : ((min (f z) 2 - p) / τ) ^ 2 ≤
        2 * 300000 ^ 2 * (1 + |z|) ^ 2 + 2 / τ ^ 2 * e z ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have e1 : (2 * 300000 ^ 2 * (1 + |z|) ^ 2 + 2 / τ ^ 2 * e z ^ 2) * τ ^ 2 =
          2 * (300000 * τ * (1 + |z|)) ^ 2 + 2 * e z ^ 2 := by
        field_simp
      rw [e1]
      exact hsq
    have h2 : 0 ≤ 2 / τ ^ 2 * e z ^ 2 := by positivity
    show max (((min (f z) 2 - p) / τ) ^ 2 - R) 0 ≤ _
    refine max_le ?_ (by positivity)
    calc ((min (f z) 2 - p) / τ) ^ 2 - R
        ≤ (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) + 2 / τ ^ 2 * e z ^ 2 := by linarith
      _ ≤ _ := add_le_add_left (le_max_left _ _) _
  rw [hlaw]
  refine (integral_mono hLi hRi hpw).trans ?_
  rw [integral_add (integrable_tail_bound R) (he2i.const_mul _), integral_const_mul]
  have : 2 / τ ^ 2 * ∫ z, e z ^ 2 ∂μ ≤ 64 * τ ^ 2 := by
    have h1 : 2 / τ ^ 2 * ∫ z, e z ^ 2 ∂μ ≤ 2 / τ ^ 2 * (32 * τ ^ 4) :=
      mul_le_mul_of_nonneg_left (hei.trans (by linarith)) (by positivity)
    have h2 : 2 / τ ^ 2 * (32 * τ ^ 4) = 64 * τ ^ 2 := by
      field_simp
      ring
    linarith
  linarith

theorem tendsto_integral_tail_bound :
    Tendsto (fun R : ℝ ↦ ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 ∂gaussianReal 0 1)
      atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
    (l := atTop) (f := fun _ ↦ (0 : ℝ))
    (F := fun (R : ℝ) (z : ℝ) ↦ max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0)
    (fun z ↦ max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - 0) 0)
    (Eventually.of_forall fun R ↦ by fun_prop)
    (eventually_atTop.2 ⟨0, fun R hR ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith) le_rfl⟩)
    (integrable_tail_bound 0)
    (ae_of_all _ fun z ↦ tendsto_atTop_of_eventually_const
      (i₀ := 2 * 300000 ^ 2 * (1 + |z|) ^ 2) fun R hR ↦ max_eq_right (by linarith))
  rwa [integral_zero] at h

end B0142
