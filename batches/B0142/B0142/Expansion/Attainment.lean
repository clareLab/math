module

public import B0142.Expansion.Convergence
public import B0142.Expansion.Covariance
public import B0142.Model.Entropy
public import B0142.Model.LogConvex
public import B0142.Statements.Main
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem likelihood_sub_mul_eq {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {w : Ω → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ ω, |w ω| ≤ C) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    likelihood P X w y - a * marginalDensity P X y =
      ∫ ω, (w ω - a) * likelihoodRatio (X ω) y ∂P := by
  unfold likelihood marginalDensity
  rw [← integral_const_mul, ← integral_sub
    (integrable_mul_likelihoodRatio hw.aestronglyMeasurable hC hX y)
    ((integrable_likelihoodRatio_comp hX y).const_mul a)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  ring

theorem tendsto_ratio_of_limits {R J : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hR : Tendsto (fun t ↦ R t / t ^ 2) (𝓝[>] 0) (𝓝 (σ ^ 2)))
    (hJ : Tendsto (fun t ↦ J t / t ^ 4) (𝓝[>] 0) (𝓝 (σ ^ 2 / 4))) :
    Tendsto (fun t ↦ R t / (2 * σ * √(J t))) (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun t ↦ 2 * σ * √(J t / t ^ 4)) (𝓝[>] 0) (𝓝 (2 * σ * (σ / 2))) := by
    have e : √(σ ^ 2 / 4) = σ / 2 := by
      rw [show σ ^ 2 / 4 = (σ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [← e]
    exact hJ.sqrt.const_mul (2 * σ)
  have hne : 2 * σ * (σ / 2) ≠ 0 := by positivity
  have h := hR.div hs hne
  have e1 : σ ^ 2 / (2 * σ * (σ / 2)) = 1 := by
    field_simp
  rw [e1] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  simp only [Pi.div_apply]
  have h4 : √(t ^ 4) = t ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_div' _ (by positivity), h4]
  by_cases hz : √(J t) = 0
  · simp [hz]
  · field_simp

variable {V G : Ω → EuclideanSpace ℝ (Fin d)}

theorem toReal_klDiv_shift_eq (hV : Measurable V) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G V P) (t : ℝ) :
    (klDiv (P.map fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω)
        (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal =
      ∫ y, klFun (marginalDensity P (fun ω ↦ t • (V ω - ∫ x, V x ∂P)) y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
    (klDiv (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (P.map fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω)).toReal =
      ∫ y, (marginalDensity P (fun ω ↦ t • (V ω - ∫ x, V x ∂P)) y - 1 -
        log (marginalDensity P (fun ω ↦ t • (V ω - ∫ x, V x ∂P)) y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set c := ∫ x, V x ∂P
  have hχm : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦ t • (v - c) :=
    (measurable_id.sub_const c).const_smul t
  have hX : Measurable fun ω ↦ t • (V ω - c) := (hV.sub_const c).const_smul t
  have hmap := map_add_eq_withDensity (T := V) (χ := fun v ↦ t • (v - c)) hV hG hχm hGlaw hind
  simp only at hmap
  set S := marginalDensity P (fun ω ↦ t • (V ω - c))
  have hmap' : P.map (fun ω ↦ t • (V ω - c) + G ω) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity fun y ↦ ENNReal.ofReal (S y) := hmap
  have hSm : Measurable S := measurable_marginalDensity hX
  have hSpos : ∀ y, 0 < S y := marginalDensity_pos hX
  have : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).withDensity
      fun y ↦ ENNReal.ofReal (S y)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_marginalDensity hX).hasFiniteIntegral
  rw [hmap', klDiv_withDensity_left hSm fun y ↦ (hSpos y).le,
    klDiv_withDensity_right hSm hSpos]
  constructor
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ klFun_nonneg (hSpos y).le)
      (measurable_klFun.comp hSm).aestronglyMeasurable]
  · have hm2 : Measurable fun y ↦ S y - 1 - log (S y) :=
      (hSm.sub_const 1).sub (measurable_log.comp hSm)
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun y ↦ S y - 1 - log (S y))
      (ae_of_all _ fun y ↦ by
        have := log_le_sub_one_of_pos (hSpos y)
        simp only [Pi.zero_apply]
        linarith) hm2.aestronglyMeasurable]

theorem varianceCondExp_shift_eq (hV : Measurable V) (hV1 : ∀ ω, ‖V ω‖ ≤ 1)
    (hG : Measurable G) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G V P) (t : ℝ) :
    varianceCondExp P V (fun ω ↦ t • (V ω - ∫ x, V x ∂P) + G ω) =
      ∑ j, ∫ y, (∫ ω, ⟪EuclideanSpace.basisFun (Fin d) ℝ j, V ω - ∫ x, V x ∂P⟫ *
          likelihoodRatio (t • (V ω - ∫ x, V x ∂P)) y ∂P) ^ 2 /
        marginalDensity P (fun ω ↦ t • (V ω - ∫ x, V x ∂P)) y
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  set c := ∫ x, V x ∂P with hc
  set e := EuclideanSpace.basisFun (Fin d) ℝ with he
  have hχm : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦ t • (v - c) :=
    (measurable_id.sub_const c).const_smul t
  have hX : Measurable fun ω ↦ t • (V ω - c) := (hV.sub_const c).const_smul t
  have hYm : Measurable fun ω ↦ t • (V ω - c) + G ω := hX.add hG
  have hmle : MeasurableSpace.comap (fun ω ↦ t • (V ω - c) + G ω) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := hYm.comap_le
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable 1 (ae_of_all _ hV1)
  have he1 : ∀ j, ‖e j‖ = 1 := fun j ↦ e.orthonormal.1 j
  set w : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j v ↦ max (-1) (min 1 ⟪e j, v⟫)
    with hwdef
  have hwV : ∀ j ω, w j (V ω) = ⟪e j, V ω⟫ := by
    intro j ω
    have h1 : |⟪e j, V ω⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (e j) (V ω)
      rw [he1 j, one_mul] at this
      exact this.trans (hV1 ω)
    rw [abs_le] at h1
    simp only [hwdef]
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hwm : ∀ j, Measurable (w j) := fun j ↦
    measurable_const.max (measurable_const.min (continuous_const.inner continuous_id).measurable)
  have hwb : ∀ j v, |w j v| ≤ 1 := by
    intro j v
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hint : ∀ j, ∫ ω, w j (V ω) ∂P = ⟪e j, c⟫ := by
    intro j
    simp_rw [hwV]
    exact integral_inner hVi (e j)
  set Z := P[V | MeasurableSpace.comap (fun ω ↦ t • (V ω - c) + G ω) inferInstance] with hZ
  have hZm : Measurable Z := (stronglyMeasurable_condExp.mono hmle).measurable
  have hcomm : ∀ j, ∀ᵐ ω ∂P, ⟪e j, Z ω - c⟫ =
      P[fun ω ↦ w j (V ω) | MeasurableSpace.comap (fun ω ↦ t • (V ω - c) + G ω) inferInstance] ω -
        ∫ ω, w j (V ω) ∂P := by
    intro j
    have h := (innerSL ℝ (e j)).comp_condExp_comm
      (m := MeasurableSpace.comap (fun ω ↦ t • (V ω - c) + G ω) inferInstance) hVi
    have hfun : (fun ω ↦ w j (V ω)) = ⇑(innerSL ℝ (e j)) ∘ V := by
      funext ω
      simp [hwV]
    rw [hint, hfun]
    filter_upwards [h] with ω hω
    simp only [Function.comp_apply, innerSL_apply_apply] at hω
    rw [inner_sub_right, hZ, hω]
  have hintsq : ∀ j, Integrable (fun ω ↦ ⟪e j, Z ω - c⟫ ^ 2) P := by
    intro j
    have hb := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := P) (R := (1 : ℝ))
      (m := MeasurableSpace.comap (fun ω ↦ t • (V ω - c) + G ω) inferInstance)
      (f := fun ω ↦ w j (V ω)) (ae_of_all _ fun ω ↦ hwb j (V ω))
    have hc1 : |∫ ω, w j (V ω) ∂P| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
        (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hwb j (V ω)))
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    have hm3 : Measurable fun ω ↦ ⟪e j, Z ω - c⟫ ^ 2 :=
      (measurable_const.inner (hZm.sub_const c)).pow_const 2
    refine Integrable.of_bound hm3.aestronglyMeasurable 4 ?_
    filter_upwards [hb, hcomm j] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), h2]
    have h3 : |P[fun ω ↦ w j (V ω) | MeasurableSpace.comap (fun ω ↦ t • (V ω - c) + G ω)
        inferInstance] ω - ∫ ω, w j (V ω) ∂P| ≤ 2 := by
      have := abs_sub (P[fun ω ↦ w j (V ω) | MeasurableSpace.comap
        (fun ω ↦ t • (V ω - c) + G ω) inferInstance] ω) (∫ ω, w j (V ω) ∂P)
      linarith
    rw [← sq_abs]
    nlinarith [abs_nonneg (P[fun ω ↦ w j (V ω) | MeasurableSpace.comap
        (fun ω ↦ t • (V ω - c) + G ω) inferInstance] ω - ∫ ω, w j (V ω) ∂P)]
  have hstep : ∀ j, ∫ ω, ⟪e j, Z ω - c⟫ ^ 2 ∂P =
      ∫ y, (∫ ω, ⟪e j, V ω - c⟫ * likelihoodRatio (t • (V ω - c)) y ∂P) ^ 2 /
        marginalDensity P (fun ω ↦ t • (V ω - c)) y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    intro j
    have h1 := integral_sq_condExp_sub_eq (T := V) (χ := fun v ↦ t • (v - c)) hV hG hχm hGlaw
      hind (hwm j) (C := 1) (hwb j)
    simp only at h1
    have h2 : ∫ ω, ⟪e j, Z ω - c⟫ ^ 2 ∂P = ∫ ω, (P[fun ω ↦ w j (V ω) | MeasurableSpace.comap
        (fun ω ↦ t • (V ω - c) + G ω) inferInstance] ω - ∫ ω, w j (V ω) ∂P) ^ 2 ∂P :=
      integral_congr_ae ((hcomm j).mono fun ω h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h)
    rw [h2, h1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [likelihood_sub_mul_eq hX (w := fun ω ↦ w j (V ω)) ((hwm j).comp hV) (C := 1)
      (fun ω ↦ hwb j (V ω))]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [hwV, hint, inner_sub_right]
  unfold varianceCondExp
  rw [← hZ]
  have hsq : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = ∑ j, ⟪e j, x⟫ ^ 2 := fun x ↦
    (e.sum_sq_inner_right x).symm
  simp_rw [hsq]
  rw [integral_finsetSum _ fun j _ ↦ hintsq j]
  exact Finset.sum_congr rfl fun j _ ↦ hstep j

end B0142
