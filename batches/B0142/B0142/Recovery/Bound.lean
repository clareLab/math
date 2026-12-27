module

public import B0142.Recovery.Centred

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)}

theorem abs_apply_le_one {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ = 1) (i : Fin (k + 1)) :
    |x i| ≤ 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow] at h
  have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← h] at h1
  rw [← sq_le_one_iff_abs_le_one]
  exact h1

theorem integral_abs_gaussianReal_pos : 0 < ∫ t, |t| ∂gaussianReal 0 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hi : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)).abs
  rw [integral_pos_iff_support_of_nonneg (fun t ↦ abs_nonneg t) hi]
  have hs : Function.support (fun t : ℝ ↦ |t|) = {0}ᶜ := by
    ext t
    simp
  rw [hs, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_singleton,
    measure_univ]
  simp

theorem sum_sq_integral_le (hX : Measurable X) {V : Ω → EuclideanSpace ℝ (Fin (k + 1))}
    (hV : Measurable V) (hV1 : ∀ ω, ‖V ω‖ = 1) (y : EuclideanSpace ℝ (Fin d)) :
    (∫ t, |t| ∂gaussianReal 0 1) ^ 2 * ∑ j : Fin k,
        (∫ ω, V ω (Fin.castSucc j) * (likelihoodRatio (X ω) y - marginalDensity P X y) ∂P) ^ 2 ≤
      ∫ ξ, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
        (likelihoodRatio (X ω) y - marginalDensity P X y) ∂P) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) := by
  set b : Ω → ℝ := fun ω ↦ likelihoodRatio (X ω) y - marginalDensity P X y with hbdef
  have hb : Integrable b P := (integrable_likelihoodRatio_comp hX y).sub (integrable_const _)
  have hbm : Measurable b :=
    (measurable_likelihoodRatio.comp (hX.prodMk measurable_const)).sub measurable_const
  have h := sq_norm_integral_le hV hV1 hbm hb
  have hbV : Integrable (fun ω ↦ b ω • V ω) P := by
    refine hb.norm.mono' (hbm.smul hV).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, hV1, mul_one]
  have hcoord : ∀ i, (∫ ω, b ω • V ω ∂P) i = ∫ ω, V ω i * b ω ∂P := by
    intro i
    have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (k + 1)) i).integral_comp_comm hbV
    simpa [mul_comm] using this.symm
  have hnorm : ∑ j : Fin k, (∫ ω, V ω (Fin.castSucc j) * b ω ∂P) ^ 2 ≤
      ‖∫ ω, b ω • V ω ∂P‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp_rw [hcoord]
    linarith [sq_nonneg (∫ ω, V ω (Fin.last k) * b ω ∂P)]
  exact (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)).trans h

theorem sum_integral_sq_div_le (hX : Measurable X) {V : Ω → EuclideanSpace ℝ (Fin (k + 1))}
    (hV : Measurable V) (hV1 : ∀ ω, ‖V ω‖ = 1) :
    ∑ j : Fin k, ∫ y, (∫ ω, V ω (Fin.castSucc j) *
        (likelihoodRatio (X ω) y - marginalDensity P X y) ∂P) ^ 2 / marginalDensity P X y
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      2 ^ 42 / (∫ t, |t| ∂gaussianReal 0 1) ^ 2 *
        ∫ y, |marginalDensity P X y - 1| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set γd := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγd
  set γm := stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) with hγm
  set c := ∫ t, |t| ∂gaussianReal 0 1 with hc
  set S := marginalDensity P X with hS
  set D := ∫ y, |S y - 1| ∂γd with hD
  have hc0 : 0 < c := integral_abs_gaussianReal_pos
  have hSpos : ∀ y, 0 < S y := marginalDensity_pos hX
  have hSm : Measurable S := measurable_marginalDensity hX
  have hSint : Integrable S γd := integrable_marginalDensity hX
  set F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun y ξ ↦
    ∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
      (likelihoodRatio (X ω) y - S y) ∂P with hFdef
  have hFm : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1)) ↦
      F p.1 p.2 := by
    have h : Measurable fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1))) × Ω ↦
        ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V q.2, q.1.2⟫ - 1) *
          (likelihoodRatio (X q.2) q.1.1 - S q.1.1) :=
      (measurable_indicator_sub_one.comp ((hV.comp measurable_snd).inner
        (measurable_snd.comp measurable_fst))).mul
        ((measurable_likelihoodRatio.comp ((hX.comp measurable_snd).prodMk
          (measurable_fst.comp measurable_fst))).sub
          (hSm.comp (measurable_fst.comp measurable_fst)))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hσm : ∀ ξ, AEStronglyMeasurable (fun ω ↦
      (Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) P := fun ξ ↦
    (measurable_indicator_sub_one.comp (hV.inner measurable_const)).aestronglyMeasurable
  have hFb : ∀ y ξ, |F y ξ| ≤ 2 * S y := fun y ξ ↦
    abs_integral_mul_centred_le hX (hσm ξ) (fun ω ↦ abs_indicator_sub_one_le _) y
  have hQb : ∀ y ξ, F y ξ ^ 2 / S y ≤ 4 * S y := by
    intro y ξ
    rw [div_le_iff₀ (hSpos y)]
    have h1 : F y ξ ^ 2 ≤ (2 * S y) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFb y ξ) 2
    nlinarith
  have hQ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1)) ↦
      F p.1 p.2 ^ 2 / S p.1) (γd.prod γm) := by
    refine ((hSint.const_mul 4).mul_prod (integrable_const (1 : ℝ))).mono'
      ((hFm.pow_const 2).div (hSm.comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hSpos _).le), mul_one]
    exact hQb p.1 p.2
  set n : Fin k → EuclideanSpace ℝ (Fin d) → ℝ := fun j y ↦
    ∫ ω, V ω (Fin.castSucc j) * (likelihoodRatio (X ω) y - S y) ∂P with hndef
  have hnb : ∀ j y, |n j y| ≤ 2 * S y := fun j y ↦
    abs_integral_mul_centred_le hX
      ((measurable_pi_apply _).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hV)
        |>.aestronglyMeasurable) (fun ω ↦ abs_apply_le_one (hV1 ω) _) y
  have hnm : ∀ j, Measurable (n j) := by
    intro j
    have h : Measurable fun q : EuclideanSpace ℝ (Fin d) × Ω ↦
        V q.2 (Fin.castSucc j) * (likelihoodRatio (X q.2) q.1 - S q.1) :=
      (((measurable_pi_apply _).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hV)).comp
        measurable_snd).mul ((measurable_likelihoodRatio.comp ((hX.comp measurable_snd).prodMk
          measurable_fst)).sub (hSm.comp measurable_fst))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hni : ∀ j, Integrable (fun y ↦ n j y ^ 2 / S y) γd := by
    intro j
    refine (hSint.const_mul 4).mono' (((hnm j).pow_const 2).div hSm).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hSpos _).le),
      div_le_iff₀ (hSpos y)]
    have h1 : n j y ^ 2 ≤ (2 * S y) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hnb j y) 2
    nlinarith
  have hy : ∀ y, ∑ j, n j y ^ 2 / S y ≤ (c ^ 2)⁻¹ * ∫ ξ, F y ξ ^ 2 / S y ∂γm := by
    intro y
    have h := sum_sq_integral_le (P := P) hX hV hV1 y
    rw [← Finset.sum_div, integral_div, div_le_iff₀ (hSpos y)]
    rw [mul_assoc, div_mul_cancel₀ _ (hSpos y).ne']
    rw [le_inv_mul_iff₀ (by positivity)]
    exact h
  have hR : Integrable (fun y ↦ (c ^ 2)⁻¹ * ∫ ξ, F y ξ ^ 2 / S y ∂γm) γd :=
    hQ.integral_prod_left.const_mul _
  have hξ : ∀ ξ, ∫ y, F y ξ ^ 2 / S y ∂γd ≤ 4 * (2 ^ 40 * D) := by
    intro ξ
    have e : ∀ y, F y ξ ^ 2 / S y =
        4 * ((likelihood P X ({ω | 0 < ⟪V ω, ξ⟫}.indicator fun _ ↦ (1 : ℝ)) y -
          (∫ ω, {ω | 0 < ⟪V ω, ξ⟫}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * S y) ^ 2 / S y) := by
      intro y
      simp only [hFdef, hS]
      rw [integral_sign_mul_centred hX hV ξ y]
      ring
    simp_rw [e]
    rw [integral_const_mul]
    have hE : MeasurableSet {ω | 0 < ⟪V ω, ξ⟫} :=
      measurableSet_lt measurable_const (hV.inner measurable_const)
    exact mul_le_mul_of_nonneg_left (integral_sq_likelihood_indicator_le hX hE) (by norm_num)
  calc ∑ j, ∫ y, n j y ^ 2 / S y ∂γd = ∫ y, ∑ j, n j y ^ 2 / S y ∂γd :=
        (integral_finsetSum _ fun j _ ↦ hni j).symm
    _ ≤ ∫ y, (c ^ 2)⁻¹ * ∫ ξ, F y ξ ^ 2 / S y ∂γm ∂γd :=
        integral_mono (integrable_finsetSum _ fun j _ ↦ hni j) hR hy
    _ = (c ^ 2)⁻¹ * ∫ ξ, ∫ y, F y ξ ^ 2 / S y ∂γd ∂γm := by
        rw [integral_const_mul, integral_integral_swap hQ]
    _ ≤ (c ^ 2)⁻¹ * ∫ ξ, 4 * (2 ^ 40 * D) ∂γm := by
        refine mul_le_mul_of_nonneg_left (integral_mono hQ.integral_prod_right
          (integrable_const _) hξ) (by positivity)
    _ = 2 ^ 42 / c ^ 2 * D := by
        rw [integral_const, probReal_univ, one_smul]
        ring

end B0142
