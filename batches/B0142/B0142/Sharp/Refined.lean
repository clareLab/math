module

public import B0142.Limit.Moments
public import B0142.OneDim.Intervals
public import B0142.Sharp.Formula

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

variable {d : ℕ} {ψ : ℝ → ℝ}

theorem integral_sq_min_sub_le {M N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hMpos : ∀ x, 0 < M x) (hNpos : ∀ x, 0 < N x) (hMc : Continuous M) (hNc : Continuous N)
    (hMl : ConvexOn ℝ univ fun x ↦ log (M x)) (hNl : ConvexOn ℝ univ fun x ↦ log (N x))
    (hMi : Integrable M (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hNi : Integrable N (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hS : ∫ x, (M x + N x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun x ↦ ψ (M x + N x)) (stdGaussian (EuclideanSpace ℝ (Fin d)))) {D : ℝ}
    (hD : ∫ x, |M x + N x - 1| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ D) :
    ∫ x, (min (M x) 2 - ∫ y, M y ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      16 * 60000 ^ 2 * ((∫ y, M y ∂stdGaussian (EuclideanSpace ℝ (Fin d))) * D + D ^ 2) +
        64 * ∫ x, ψ (M x + N x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set μ := gaussianReal 0 1 with hμ
  set p := ∫ y, M y ∂γ with hp
  obtain ⟨f, e, hfm, hem, hfM, he0, he2, hei, hpt⟩ := exists_quantile_domination hMpos hNpos hMc
    hNc hMl hNl hMi hNi hS hψ1 hψ2 hψi hD
  have hp0 : 0 ≤ p := integral_nonneg fun x ↦ (hMpos x).le
  have hp1 : p ≤ 1 := by
    rw [integral_add hMi hNi] at hS
    linarith [integral_nonneg (μ := γ) fun x ↦ (hNpos x).le]
  have hD0 : 0 ≤ D := le_trans (integral_nonneg fun x ↦ abs_nonneg _) hD
  set G : ℝ → ℝ := fun y ↦ (min y 2 - p) ^ 2 with hG
  have hGc : Continuous G := by fun_prop
  have hlaw : ∫ x, G (M x) ∂γ = ∫ z, G (f z) ∂μ := by
    rw [← integral_map hMc.measurable.aemeasurable hGc.aestronglyMeasurable, ← hfM,
      integral_map hfm.aemeasurable hGc.aestronglyMeasurable]
  have hGb : ∀ y, 0 < y → G y ≤ 4 := by
    intro y hy
    have h1 : 0 < min y 2 := lt_min hy (by norm_num)
    have h2 : min y 2 ≤ 2 := min_le_right _ _
    show (min y 2 - p) ^ 2 ≤ 4
    nlinarith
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
    refine Integrable.of_bound (hGc.measurable.comp hfm).aestronglyMeasurable 4
      (hfpos.mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hGb _ hz
  have he2i : Integrable (fun z ↦ e z ^ 2) μ :=
    Integrable.of_bound (by fun_prop) 4 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [he0 z, he2 z])
  have hsqb : ∀ z : ℝ, (1 + |z|) ^ 2 ≤ 2 + 2 * z ^ 2 := fun z ↦ by
    nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
  have h2i : Integrable (fun z : ℝ ↦ 2 + 2 * z ^ 2) μ :=
    (integrable_const 2).add (integrable_sq_gaussianReal.const_mul 2)
  have hsqi : Integrable (fun z : ℝ ↦ (1 + |z|) ^ 2) μ := by
    refine h2i.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsqb z
  set A := 60000 * (√(p * D) + D) with hA
  have hA0 : 0 ≤ A := by positivity
  have hRi : Integrable (fun z ↦ 2 * A ^ 2 * (1 + |z|) ^ 2 + 2 * e z ^ 2) μ :=
    (hsqi.const_mul _).add (he2i.const_mul _)
  have hpw : ∀ z, G (f z) ≤ 2 * A ^ 2 * (1 + |z|) ^ 2 + 2 * e z ^ 2 := by
    intro z
    have hz := hpt z
    rw [← hp] at hz
    have h0 : 0 ≤ A * (1 + |z|) + e z := le_trans (abs_nonneg _) hz
    have h3 : (min (f z) 2 - p) ^ 2 ≤ (A * (1 + |z|) + e z) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    show (min (f z) 2 - p) ^ 2 ≤ _
    nlinarith [sq_nonneg (A * (1 + |z|) - e z)]
  show ∫ x, G (M x) ∂γ ≤ _
  rw [hlaw]
  refine (integral_mono hLi hRi hpw).trans ?_
  rw [integral_add (hsqi.const_mul _) (he2i.const_mul _), integral_const_mul, integral_const_mul]
  have hI1 : ∫ z, (1 + |z|) ^ 2 ∂μ ≤ 4 := by
    calc ∫ z, (1 + |z|) ^ 2 ∂μ ≤ ∫ z, (2 + 2 * z ^ 2) ∂μ := integral_mono hsqi h2i hsqb
      _ = 4 := by
        rw [integral_add (integrable_const 2) (integrable_sq_gaussianReal.const_mul 2),
          integral_const_mul, integral_sq_gaussianReal]
        simp only [integral_const, probReal_univ, smul_eq_mul]
        norm_num
  have hA2 : A ^ 2 ≤ 60000 ^ 2 * (2 * (p * D + D ^ 2)) := by
    have hs : √(p * D) ^ 2 = p * D := Real.sq_sqrt (by positivity)
    rw [hA, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (√(p * D) - D), hs]
  have h1 : 2 * A ^ 2 * ∫ z, (1 + |z|) ^ 2 ∂μ ≤ 2 * A ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left hI1 (by positivity)
  nlinarith

theorem sq_sub_mul_div_le_min_add {m s p v : ℝ} (hm0 : 0 ≤ m) (hms : m ≤ s) (hs : 0 < s)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h1 : s ≤ 2 → (s - 1) ^ 2 / 4 ≤ v) (h2 : 2 ≤ s → s / 8 ≤ v) :
    (m - p * s) ^ 2 / s ≤ 4 * (min m 2 - p) ^ 2 + 16 * v := by
  have hv0 : 0 ≤ v := by
    rcases le_total s 2 with h | h
    · linarith [h1 h, sq_nonneg (s - 1)]
    · linarith [h2 h]
  have hps : p * s ≤ s := by nlinarith
  have hb : (m - p * s) ^ 2 ≤ s ^ 2 := by
    have : 0 ≤ p * s := by positivity
    nlinarith
  rw [div_le_iff₀ hs]
  have hmin0 : 0 ≤ 4 * (min m 2 - p) ^ 2 := by positivity
  rcases lt_or_ge 2 s with hs2 | hs2
  · have := h2 hs2.le
    nlinarith
  rcases lt_or_ge s (1 / 2) with hs1 | hs1
  · have h3 := h1 hs2
    have h4 : 1 / 16 ≤ v := by nlinarith
    nlinarith
  · have hmin : min m 2 = m := min_eq_left (by linarith)
    rw [hmin]
    have h3 := h1 hs2
    have h5 : (m - p * s) ^ 2 ≤ 2 * (m - p) ^ 2 + 2 * (p * (s - 1)) ^ 2 := by
      nlinarith [sq_nonneg (m - p + p * (s - 1))]
    have h6 : (p * (s - 1)) ^ 2 ≤ (s - 1) ^ 2 := by
      rw [mul_pow]
      have : p ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (s - 1)]
    have h7 : 0 ≤ 4 * (m - p) ^ 2 + 16 * v := by positivity
    nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)}

theorem likelihood_eq_zero_of_nonneg_integral_eq_zero {W : Ω → ℝ} (hW : Measurable W)
    (hW0 : ∀ ω, 0 ≤ W ω) (hWb : ∀ ω, |W ω| ≤ 1) (h : ∫ ω, W ω ∂P = 0)
    (y : EuclideanSpace ℝ (Fin d)) : likelihood P X W y = 0 := by
  have hWi : Integrable W P :=
    Integrable.of_bound hW.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hWb ω)
  have hWae := (integral_eq_zero_iff_of_nonneg hW0 hWi).1 h
  unfold likelihood
  refine integral_eq_zero_of_ae (hWae.mono fun ω hω ↦ ?_)
  simp only [Pi.zero_apply] at hω ⊢
  rw [hω, zero_mul]

theorem integral_sq_likelihood_sub_le (hX : Measurable X) {W : Ω → ℝ} (hW : Measurable W)
    (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1) (hψm : Measurable ψ)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (marginalDensity P X y))
      (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hJ : ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 1 / 64) :
    ∫ y, likelihood P X (fun ω ↦ W ω - ∫ ω', W ω' ∂P) y ^ 2 / marginalDensity P X y
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      2 ^ 41 * ((∫ ω, W ω ∂P) *
        √(∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
        ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set S := marginalDensity P X with hS
  set J := ∫ y, ψ (S y) ∂γ with hJdef
  set p := ∫ ω, W ω ∂P with hp
  have hWb : ∀ ω, |W ω| ≤ 1 := fun ω ↦ abs_le.2 ⟨by linarith [hW0 ω], hW1 ω⟩
  have hVm : Measurable fun ω ↦ 1 - W ω := measurable_const.sub hW
  have hVb : ∀ ω, |1 - W ω| ≤ 1 := fun ω ↦ abs_le.2 ⟨by linarith [hW1 ω], by linarith [hW0 ω]⟩
  have hV0 : ∀ ω, 0 ≤ 1 - W ω := fun ω ↦ by linarith [hW1 ω]
  have hWi : Integrable W P :=
    Integrable.of_bound hW.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hWb ω)
  set M := likelihood P X W with hM
  set N := likelihood P X (fun ω ↦ 1 - W ω) with hN
  have hsum : ∀ y, M y + N y = S y := by
    intro y
    rw [hM, hN, ← likelihood_add hX hW hVm hWb hVb y, hS]
    unfold likelihood marginalDensity
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp
  have hSpos : ∀ y, 0 < S y := marginalDensity_pos hX
  have hSm : Measurable S := measurable_marginalDensity hX
  have hJ0 : 0 ≤ J := integral_nonneg fun y ↦ nonneg_of_divergence_bounds hψ1 hψ2 (hSpos y)
  have hp0 : 0 ≤ p := integral_nonneg hW0
  have hpV : ∫ ω, (1 - W ω) ∂P = 1 - p := by
    rw [integral_sub (integrable_const 1) hWi]
    simp [hp]
  have hp1 : p ≤ 1 := by
    have := integral_nonneg (μ := P) (f := fun ω ↦ 1 - W ω) hV0
    rw [hpV] at this
    linarith
  have hcen : ∀ y, likelihood P X (fun ω ↦ W ω - p) y = M y - p * S y := fun y ↦
    (likelihood_sub_mul_eq hX hW hWb p y).symm
  simp_rw [hcen]
  have hR0 : 0 ≤ 2 ^ 41 * (p * √J + J) := by positivity
  have hM0 : ∀ y, 0 ≤ M y := likelihood_nonneg hW0
  have hN0 : ∀ y, 0 ≤ N y := likelihood_nonneg hV0
  rcases hp0.eq_or_lt with hp00 | hppos
  · have hz : ∀ y, M y = 0 := likelihood_eq_zero_of_nonneg_integral_eq_zero hW hW0 hWb hp00.symm
    have e : (fun y ↦ (M y - p * S y) ^ 2 / S y) = fun _ ↦ 0 := by
      funext y
      rw [hz y, ← hp00]
      simp
    rw [e, integral_zero]
    exact hR0
  rcases hp1.eq_or_lt with hp11 | hplt
  · have hz : ∀ y, N y = 0 := likelihood_eq_zero_of_nonneg_integral_eq_zero hVm hV0 hVb
      (by rw [hpV, hp11]; ring)
    have e : (fun y ↦ (M y - p * S y) ^ 2 / S y) = fun _ ↦ 0 := by
      funext y
      have h1 : M y = S y := by linarith [hsum y, hz y]
      rw [h1, hp11]
      simp
    rw [e, integral_zero]
    exact hR0
  have hMpos : ∀ y, 0 < M y := likelihood_pos hX hW hWb hW0 hppos
  have hNpos : ∀ y, 0 < N y := likelihood_pos hX hVm hVb hV0 (by rw [hpV]; linarith)
  have hMi : Integrable M γ := integrable_likelihood hX hW hWb
  have hNi : Integrable N γ := integrable_likelihood hX hVm hVb
  have hpM : ∫ y, M y ∂γ = p := integral_likelihood hX hW hWb
  have hsumf : (fun y ↦ M y + N y) = S := funext hsum
  have hS1 : ∫ y, (M y + N y) ∂γ = 1 := by rw [hsumf]; exact integral_marginalDensity hX
  have hψi' : Integrable (fun y ↦ ψ (M y + N y)) γ := by simp_rw [hsum]; exact hψi
  obtain ⟨-, hDle⟩ := integral_abs_sub_one_le hSpos hSm hψ1 hψ2 hψm hψi
  have hsJ : √J ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = √(1 / 64) by
      rw [show (1 : ℝ) / 64 = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hJ
  have hJs : J = √J ^ 2 := (Real.sq_sqrt hJ0).symm
  have hs0 : 0 ≤ √J := Real.sqrt_nonneg _
  have hD : ∫ y, |M y + N y - 1| ∂γ ≤ 3 * √J := by
    simp_rw [hsum]
    refine hDle.trans ?_
    have := mul_le_mul_of_nonneg_left hsJ hs0
    nlinarith
  have hmin := integral_sq_min_sub_le hMpos hNpos (continuous_likelihood hX hW hWb)
    (continuous_likelihood hX hVm hVb) (convexOn_log_likelihood hX hW hWb hW0 hMpos)
    (convexOn_log_likelihood hX hVm hVb hV0 hNpos) hMi hNi hS1 hψ1 hψ2 hψi' hD
  rw [hpM] at hmin
  simp_rw [hsum] at hmin
  have hGi : Integrable (fun y ↦ (min (M y) 2 - p) ^ 2) γ := by
    have hm : Measurable fun y ↦ (min (M y) 2 - p) ^ 2 :=
      (((measurable_likelihood hX hW).min measurable_const).sub_const p).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable 4 (ae_of_all _ fun y ↦ ?_)
    have h1 : 0 < min (M y) 2 := lt_min (hMpos y) (by norm_num)
    have h2 : min (M y) 2 ≤ 2 := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hRi : Integrable (fun y ↦ 4 * (min (M y) 2 - p) ^ 2 + 16 * ψ (S y)) γ :=
    (hGi.const_mul 4).add (hψi.const_mul 16)
  have hpw : ∀ y, (M y - p * S y) ^ 2 / S y ≤ 4 * (min (M y) 2 - p) ^ 2 + 16 * ψ (S y) :=
    fun y ↦ sq_sub_mul_div_le_min_add (hM0 y) (by linarith [hsum y, hN0 y]) (hSpos y) hp0 hp1
      (hψ1 _ (hSpos y)) (hψ2 _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun y ↦ div_nonneg (sq_nonneg _) (hSpos y).le)
    hRi (ae_of_all _ hpw)).trans ?_
  rw [integral_add (hGi.const_mul 4) (hψi.const_mul 16), integral_const_mul, integral_const_mul]
  have e1 : p * (3 * √J) = 3 * (p * √J) := by ring
  have e2 : (3 * √J) ^ 2 = 9 * J := by rw [mul_pow, Real.sq_sqrt hJ0]; ring
  rw [e1, e2] at hmin
  have hpj : 0 ≤ p * √J := by positivity
  nlinarith

end B0142
