module

public import B0142.Event.Bounds
public import B0142.Posterior.Event
public import B0142.Posterior.Mean
public import B0142.Recovery.Average
public import B0142.Recovery.Bound
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)}

theorem integral_Ioi_mul_exp_neg_mul_sq :
    ∫ t in Ioi (0 : ℝ), t * exp (-(1 / 2) * t ^ 2) = 1 := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ -exp (-(1 / 2) * t ^ 2))
      (t * exp (-(1 / 2) * t ^ 2)) t := by
    intro t _
    have h := (((hasDerivAt_pow 2 t).const_mul (-(1 / 2) : ℝ)).exp).neg
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hlim : Tendsto (fun t : ℝ ↦ -exp (-(1 / 2) * t ^ 2)) atTop (𝓝 (-0)) :=
    (tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
      (by norm_num : -(1 / 2 : ℝ) < 0))).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn hlim]
  simp

theorem sq_integral_abs_gaussianReal : (∫ t, |t| ∂gaussianReal 0 1) ^ 2 = 2 / π := by
  have e : ∀ t : ℝ, gaussianPDFReal 0 1 t • |t| =
      (√(2 * π))⁻¹ * (|t| * exp (-(1 / 2) * |t| ^ 2)) := by
    intro t
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    ring_nf
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [e]
  rw [integral_comp_abs (f := fun s ↦ (√(2 * π))⁻¹ * (s * exp (-(1 / 2) * s ^ 2))),
    integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq, mul_one, mul_pow, inv_pow,
    sq_sqrt (by positivity)]
  field_simp

theorem convexOn_likelihood (hX : Measurable X) {W : Ω → ℝ} (hW : Measurable W) {C : ℝ}
    (hC : ∀ ω, |W ω| ≤ C) (hW0 : ∀ ω, 0 ≤ W ω) : ConvexOn ℝ univ (likelihood P X W) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp
  exact (likelihood_convex_comb_le hX hW hC hW0 ha' hb' hab y y').trans
    (geom_mean_le_arith_mean2_weighted ha hb (likelihood_nonneg hW0 y)
      (likelihood_nonneg hW0 y') hab)

omit [MeasurableSpace Ω] in
theorem abs_indicator_one_le {E : Set Ω} (ω : Ω) : |E.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
  by_cases h : ω ∈ E <;> simp [h]

theorem integral_sq_posteriorMean_indicator_le (hX : Measurable X) {E : Set Ω}
    (hE : MeasurableSet E) {ψ : ℝ → ℝ} (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (marginalDensity P X y))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ y, (posteriorMean P X (E.indicator fun _ ↦ 1) y -
        affineProjection (posteriorMean P X (E.indicator fun _ ↦ 1)) y) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      896 * ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have h0 : ∀ F : Set Ω, ∀ ω, 0 ≤ F.indicator (fun _ ↦ (1 : ℝ)) ω := fun F ω ↦ by
    by_cases h : ω ∈ F <;> simp [h]
  have hMN : ∀ y, likelihood P X (E.indicator fun _ ↦ (1 : ℝ)) y +
      likelihood P X (Eᶜ.indicator fun _ ↦ (1 : ℝ)) y = marginalDensity P X y :=
    likelihood_add_compl hX hE
  have hψi' : Integrable (fun y ↦ ψ (likelihood P X (E.indicator fun _ ↦ (1 : ℝ)) y +
      likelihood P X (Eᶜ.indicator fun _ ↦ (1 : ℝ)) y))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa only [hMN] using hψi
  have key := integral_sq_sub_affineProjection_div_le
    (continuous_likelihood hX (measurable_const.indicator hE) abs_indicator_one_le)
    (continuous_likelihood hX (measurable_const.indicator hE.compl) abs_indicator_one_le)
    (convexOn_likelihood hX (measurable_const.indicator hE) abs_indicator_one_le (h0 E))
    (convexOn_likelihood hX (measurable_const.indicator hE.compl) abs_indicator_one_le (h0 Eᶜ))
    (likelihood_nonneg (h0 E)) (likelihood_nonneg (h0 Eᶜ))
    (fun y ↦ by rw [hMN]; exact marginalDensity_pos hX y) hψ1 hψ2 hψi'
  simp only [hMN] at key
  exact key

theorem sum_sq_integral_coordinate_le {V : Ω → EuclideanSpace ℝ (Fin (k + 1))}
    (hV : Measurable V) (hV1 : ∀ ω, ‖V ω‖ = 1) {b : Ω → ℝ} (hbm : Measurable b)
    (hb : Integrable b P) :
    (∫ t, |t| ∂gaussianReal 0 1) ^ 2 * ∑ j : Fin k, (∫ ω, V ω (Fin.castSucc j) * b ω ∂P) ^ 2 ≤
      ∫ ξ, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * b ω ∂P) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) := by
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


noncomputable def affineResidualDensity (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  posteriorDensity P X ω y -
    ∫ x, posteriorDensity P X ω x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) -
    ∫ x, ⟪y, x⟫ * posteriorDensity P X ω x ∂stdGaussian (EuclideanSpace ℝ (Fin d))

theorem measurable_affineResidualDensity (hX : Measurable X) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ affineResidualDensity P X p.1 p.2 := by
  have hr := measurable_posteriorDensity (P := P) hX
  have hA : Measurable fun ω ↦
      ∫ x, posteriorDensity P X ω x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    (hr.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable fun q : (EuclideanSpace ℝ (Fin d) × Ω) × EuclideanSpace ℝ (Fin d) ↦
      posteriorDensity P X q.1.2 q.2 :=
    hr.comp (f := fun q : (EuclideanSpace ℝ (Fin d) × Ω) × EuclideanSpace ℝ (Fin d) ↦
      (q.2, q.1.2)) (measurable_snd.prodMk measurable_fst.snd)
  have h3 : Measurable fun q : (EuclideanSpace ℝ (Fin d) × Ω) × EuclideanSpace ℝ (Fin d) ↦
      ⟪q.1.1, q.2⟫ * posteriorDensity P X q.1.2 q.2 :=
    (measurable_fst.fst.inner measurable_snd).mul h2
  have hB : Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      ∫ x, ⟪p.1, x⟫ * posteriorDensity P X p.2 x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    h3.stronglyMeasurable.integral_prod_right'.measurable
  unfold affineResidualDensity
  exact (hr.sub (hA.comp measurable_snd)).sub hB

theorem integrable_affineResidualDensity (hX : Measurable X) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (affineResidualDensity P X y) P := by
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      1 * posteriorDensity P X p.2 p.1) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod P) :=
    integrable_mul_posteriorDensity hX measurable_const (integrable_const 1)
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      ⟪y, p.1⟫ * posteriorDensity P X p.2 p.1) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod P) :=
    integrable_mul_posteriorDensity hX (continuous_const.inner continuous_id).measurable
      (integrable_inner_stdGaussian y)
  have iA : Integrable (fun ω ↦
      ∫ x, posteriorDensity P X ω x ∂stdGaussian (EuclideanSpace ℝ (Fin d))) P :=
    h1.integral_prod_right.congr (ae_of_all _ fun ω ↦ by simp only [one_mul])
  have iB : Integrable (fun ω ↦
      ∫ x, ⟪y, x⟫ * posteriorDensity P X ω x ∂stdGaussian (EuclideanSpace ℝ (Fin d))) P :=
    h2.integral_prod_right
  exact ((integrable_posteriorDensity hX y).sub iA).sub iB

theorem measurable_affineResidualDensity_left (hX : Measurable X)
    (y : EuclideanSpace ℝ (Fin d)) : Measurable (affineResidualDensity P X y) :=
  Measurable.of_uncurry_left (f := affineResidualDensity P X)
    (measurable_affineResidualDensity (P := P) hX)

theorem posteriorMean_sub_affineProjection_eq (hX : Measurable X) {w : Ω → ℝ}
    (hw : Measurable w) (hw1 : ∀ ω, |w ω| ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    posteriorMean P X w y - affineProjection (posteriorMean P X w) y =
      ∫ ω, w ω * affineResidualDensity P X y ω ∂P :=
  posteriorMean_sub_affineProjection hX hw hw1 y

theorem integral_affineResidualDensity (hX : Measurable X) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, affineResidualDensity P X y ω ∂P = 0 := by
  have h := posteriorMean_sub_affineProjection_eq (P := P) hX (w := fun _ ↦ (1 : ℝ))
    measurable_const (fun _ ↦ by simp) y
  have hone : posteriorMean P X (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    funext (posteriorMean_one (P := P) hX)
  rw [hone, affineProjection_const, sub_self] at h
  calc ∫ ω, affineResidualDensity P X y ω ∂P
      = ∫ ω, (fun _ ↦ (1 : ℝ)) ω * affineResidualDensity P X y ω ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ (one_mul _).symm)
    _ = 0 := h.symm

theorem integral_indicator_mul_affineResidualDensity (hX : Measurable X) {E : Set Ω}
    (hE : MeasurableSet E) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (2 * E.indicator (fun _ ↦ (1 : ℝ)) ω - 1) * affineResidualDensity P X y ω ∂P =
      2 * (posteriorMean P X (E.indicator fun _ ↦ 1) y -
        affineProjection (posteriorMean P X (E.indicator fun _ ↦ 1)) y) := by
  have hK := integrable_affineResidualDensity (P := P) hX y
  have h1 : posteriorMean P X (E.indicator fun _ ↦ 1) y -
      affineProjection (posteriorMean P X (E.indicator fun _ ↦ 1)) y =
      ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * affineResidualDensity P X y ω ∂P :=
    posteriorMean_sub_affineProjection_eq (P := P) hX (measurable_const.indicator hE)
      abs_indicator_one_le y
  have hIE : Integrable
      (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * affineResidualDensity P X y ω) P := by
    refine (hK.indicator hE).congr (ae_of_all _ fun ω ↦ ?_)
    by_cases h : ω ∈ E <;> simp [h]
  calc ∫ ω, (2 * E.indicator (fun _ ↦ (1 : ℝ)) ω - 1) * affineResidualDensity P X y ω ∂P
      = ∫ ω, (2 * (E.indicator (fun _ ↦ (1 : ℝ)) ω * affineResidualDensity P X y ω) -
          affineResidualDensity P X y ω) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only
        ring
    _ = 2 * ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * affineResidualDensity P X y ω ∂P -
          ∫ ω, affineResidualDensity P X y ω ∂P := by
        rw [integral_sub (hIE.const_mul 2) hK, integral_const_mul]
    _ = _ := by rw [integral_affineResidualDensity (P := P) hX y, sub_zero, h1]

omit [MeasurableSpace Ω] in
theorem indicator_two_sub_one_eq {V : Ω → EuclideanSpace ℝ (Fin (k + 1))}
    (ξ : EuclideanSpace ℝ (Fin (k + 1))) (ω : Ω) :
    (Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1 =
      2 * {ω' | 0 < ⟪V ω', ξ⟫}.indicator (fun _ ↦ (1 : ℝ)) ω - 1 := by
  by_cases h : 0 < ⟪V ω, ξ⟫
  · simp [h]
  · simp [h]

theorem integral_sign_mul_affineResidualDensity (hX : Measurable X)
    {V : Ω → EuclideanSpace ℝ (Fin (k + 1))} (hV : Measurable V)
    (y : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
        affineResidualDensity P X y ω ∂P =
      2 * (posteriorMean P X ({ω | 0 < ⟪V ω, ξ⟫}.indicator fun _ ↦ 1) y -
        affineProjection (posteriorMean P X ({ω | 0 < ⟪V ω, ξ⟫}.indicator fun _ ↦ 1)) y) := by
  rw [← integral_indicator_mul_affineResidualDensity (P := P) hX
    (measurableSet_lt measurable_const (hV.inner measurable_const)) y]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [indicator_two_sub_one_eq (V := V) ξ ω]

theorem sq_integral_sign_mul_affineResidualDensity_le (hX : Measurable X)
    {V : Ω → EuclideanSpace ℝ (Fin (k + 1))} (hV : Measurable V)
    (y : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
        affineResidualDensity P X y ω ∂P) ^ 2 ≤ 4 * (2 + ‖y‖) ^ 2 := by
  rw [integral_sign_mul_affineResidualDensity (P := P) hX hV y ξ]
  have hE : MeasurableSet {ω | 0 < ⟪V ω, ξ⟫} :=
    measurableSet_lt measurable_const (hV.inner measurable_const)
  have hm : Measurable ({ω | 0 < ⟪V ω, ξ⟫}.indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator hE
  have hb := abs_sub_affineProjection_le (measurable_posteriorMean (P := P) hX hm)
    (abs_posteriorMean_le (P := P) hX abs_indicator_one_le) y
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h2
  nlinarith [h2]

theorem measurable_integral_sign_mul_affineResidualDensity (hX : Measurable X)
    {V : Ω → EuclideanSpace ℝ (Fin (k + 1))} (hV : Measurable V) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1)) ↦
      ∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, p.2⟫ - 1) *
        affineResidualDensity P X p.1 ω ∂P := by
  have hKm := measurable_affineResidualDensity (P := P) hX
  have hσm : Measurable fun q : EuclideanSpace ℝ (Fin (k + 1)) × Ω ↦
      (Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V q.2, q.1⟫ - 1 :=
    measurable_indicator_sub_one.comp ((hV.comp measurable_snd).inner measurable_fst)
  have h1 : Measurable fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1))) × Ω ↦
      (Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V q.2, q.1.2⟫ - 1 :=
    hσm.comp (f := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1))) × Ω ↦
      (q.1.2, q.2)) (measurable_fst.snd.prodMk measurable_snd)
  have h2 : Measurable fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1))) × Ω ↦
      affineResidualDensity P X q.1.1 q.2 :=
    hKm.comp (f := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1))) × Ω ↦
      (q.1.1, q.2)) (measurable_fst.fst.prodMk measurable_snd)
  exact (h1.mul h2).stronglyMeasurable.integral_prod_right'.measurable

theorem integral_sq_integral_sign_mul_le (hX : Measurable X)
    {V : Ω → EuclideanSpace ℝ (Fin (k + 1))} (hV : Measurable V)
    {ψ : ℝ → ℝ} (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (marginalDensity P X y))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) (ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ y, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
        affineResidualDensity P X y ω ∂P) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      4 * (896 * ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hE : MeasurableSet {ω | 0 < ⟪V ω, ξ⟫} :=
    measurableSet_lt measurable_const (hV.inner measurable_const)
  have h := integral_sq_posteriorMean_indicator_le (P := P) hX hE hψ1 hψ2 hψi
  have e : ∀ y, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
      affineResidualDensity P X y ω ∂P) ^ 2 =
      4 * (posteriorMean P X ({ω | 0 < ⟪V ω, ξ⟫}.indicator fun _ ↦ 1) y -
        affineProjection (posteriorMean P X ({ω | 0 < ⟪V ω, ξ⟫}.indicator fun _ ↦ 1)) y) ^ 2 := by
    intro y
    rw [integral_sign_mul_affineResidualDensity (P := P) hX hV y ξ]
    ring
  simp only [e]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem sum_sq_posteriorMean_sub_affineProjection_le (hX : Measurable X)
    {V : Ω → EuclideanSpace ℝ (Fin (k + 1))} (hV : Measurable V) (hV1 : ∀ ω, ‖V ω‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∫ t, |t| ∂gaussianReal 0 1) ^ 2 * ∑ j : Fin k,
      (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2 ≤
      ∫ ξ, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
        affineResidualDensity P X y ω ∂P) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) := by
  have hj : ∀ j : Fin k, posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
      affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y =
      ∫ ω, V ω (Fin.castSucc j) * affineResidualDensity P X y ω ∂P := fun j ↦
    posteriorMean_sub_affineProjection_eq (P := P) hX
      ((EuclideanSpace.proj (Fin.castSucc j)).continuous.measurable.comp hV)
      (fun ω ↦ abs_apply_le_one (hV1 ω) _) y
  simp only [hj]
  exact sum_sq_integral_coordinate_le (P := P) (b := affineResidualDensity P X y) hV hV1
    (measurable_affineResidualDensity_left (P := P) hX y)
    (integrable_affineResidualDensity (P := P) hX y)

theorem sum_integral_sq_posteriorMean_le (hX : Measurable X)
    {V : Ω → EuclideanSpace ℝ (Fin (k + 1))} (hV : Measurable V) (hV1 : ∀ ω, ‖V ω‖ = 1)
    {ψ : ℝ → ℝ} (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (marginalDensity P X y))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∑ j : Fin k, ∫ y, (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      5630 * ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hc2 : (∫ t, |t| ∂gaussianReal 0 1) ^ 2 = 2 / π := sq_integral_abs_gaussianReal
  have hc0 : 0 < (∫ t, |t| ∂gaussianReal 0 1) ^ 2 := by rw [hc2]; positivity
  have hJ0 : 0 ≤ ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    refine integral_nonneg fun y ↦ ?_
    have hs := marginalDensity_pos (P := P) hX y
    show 0 ≤ ψ (marginalDensity P X y)
    rcases le_total (marginalDensity P X y) 2 with h | h
    · have h1 := hψ1 _ hs h
      nlinarith [sq_nonneg (marginalDensity P X y - 1)]
    · have h1 := hψ2 _ h
      linarith
  have hGm := measurable_integral_sign_mul_affineResidualDensity (P := P) hX hV
  have hG2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 1)) ↦
      (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, p.2⟫ - 1) *
        affineResidualDensity P X p.1 ω ∂P) ^ 2)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (k + 1))))) := by
    refine ((integrable_two_add_norm_sq.const_mul 4).mul_prod (integrable_const (1 : ℝ))).mono'
      (hGm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_one]
    exact sq_integral_sign_mul_affineResidualDensity_le (P := P) hX hV p.1 p.2
  have hj2 : ∀ j : Fin k, Integrable (fun y ↦
      (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun j ↦
    integrable_sq_sub_affineProjection
      (measurable_posteriorMean (P := P) hX
        ((EuclideanSpace.proj (Fin.castSucc j)).continuous.measurable.comp hV))
      (abs_posteriorMean_le (P := P) hX fun ω ↦ abs_apply_le_one (hV1 ω) _)
  have hy : ∀ y, ∑ j : Fin k, (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
      affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2 ≤
      ((∫ t, |t| ∂gaussianReal 0 1) ^ 2)⁻¹ *
        ∫ ξ, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
          affineResidualDensity P X y ω ∂P) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) := by
    intro y
    rw [le_inv_mul_iff₀ hc0]
    exact sum_sq_posteriorMean_sub_affineProjection_le (P := P) hX hV hV1 y
  have hξ := integral_sq_integral_sign_mul_le (P := P) hX hV hψ1 hψ2 hψi
  calc ∑ j : Fin k, ∫ y, (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      = ∫ y, ∑ j : Fin k, (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j)) y -
        affineProjection (posteriorMean P X (fun ω ↦ V ω (Fin.castSucc j))) y) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        (integral_finsetSum _ fun j _ ↦ hj2 j).symm
    _ ≤ ∫ y, ((∫ t, |t| ∂gaussianReal 0 1) ^ 2)⁻¹ *
          ∫ ξ, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
            affineResidualDensity P X y ω ∂P) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        integral_mono (integrable_finsetSum _ fun j _ ↦ hj2 j)
          (hG2.integral_prod_left.const_mul _) hy
    _ = ((∫ t, |t| ∂gaussianReal 0 1) ^ 2)⁻¹ *
          ∫ ξ, ∫ y, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) *
            affineResidualDensity P X y ω ∂P) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))
          ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) := by
        rw [integral_const_mul, integral_integral_swap hG2]
    _ ≤ ((∫ t, |t| ∂gaussianReal 0 1) ^ 2)⁻¹ *
          ∫ ξ, 4 * (896 * ∫ y, ψ (marginalDensity P X y)
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)))
          ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) :=
        mul_le_mul_of_nonneg_left (integral_mono hG2.integral_prod_right
          (integrable_const _) hξ) (inv_nonneg.2 hc0.le)
    _ ≤ 5630 * ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [integral_const, probReal_univ, one_smul, hc2, inv_div]
        have hπ := mul_le_mul_of_nonneg_right pi_lt_d4.le hJ0
        nlinarith

end B0142
