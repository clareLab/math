module

public import B0197.Embedding.BorelLift

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

def bumpDerivL2 (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    Lp ℝ 2 (volume : Measure (Heis k)) :=
  (memLp_bumpDerivAt j x p).toLp _

theorem inner_bumpDerivL2 (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (f : Lp ℝ 2 (volume : Measure (Heis k))) :
    inner ℝ (bumpDerivL2 j x p) f = ∫ z, bumpDerivAt j x p z * f z := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_bumpDerivAt j x p).coeFn_toLp] with z hz
  rw [bumpDerivL2, hz, Real.inner_apply]

theorem synthesisDeriv_single (j : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k))) (x : Heis k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    synthesisDeriv (Finsupp.single j b) x p = scale j * inner ℝ (bumpDerivL2 j x p) b := by
  rw [synthesisDeriv, Finsupp.sum_single_index (by rw [integral_bumpDerivAt_mul_zero, mul_zero]),
    inner_bumpDerivL2]

theorem integral_horizontalDeriv_bump_sq_le (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : (Fin k → ℝ) × (Fin k → ℝ),
      ∫ g, horizontalDeriv (bump k) g p ^ 2 ≤ C * horizNorm p ^ 2 := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨L, hL0, hL⟩ := horizontalDeriv_bump_le (k := k)
  set S := Metric.closedBall (1 : Heis k) (1 / 8)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hSfin : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨L ^ 2 * volume.real S, by positivity, fun p => ?_⟩
  have hint : Integrable (S.indicator fun _ => (L * horizNorm p) ^ 2) volume :=
    (integrableOn_const hSfin).integrable_indicator hS
  have hpt : ∀ g, horizontalDeriv (bump k) g p ^ 2 ≤
      S.indicator (fun _ => (L * horizNorm p) ^ 2) g := by
    intro g
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg]
      have h1 := hL g p
      rw [Real.norm_eq_abs] at h1
      have h2 : 0 ≤ L * horizNorm p := mul_nonneg hL0 (horizNorm_nonneg p)
      nlinarith [abs_nonneg (horizontalDeriv (bump k) g p),
        sq_abs (horizontalDeriv (bump k) g p)]
    · rw [Set.indicator_of_notMem hg]
      have h1 : 1 / 8 ≤ heisDist 1 g := by
        rw [Metric.mem_closedBall, dist_eq_heisDist, heisDist_comm] at hg
        linarith
      rw [horizontalDeriv_bump_eq_zero hk h1]
      norm_num
  calc ∫ g, horizontalDeriv (bump k) g p ^ 2 ≤
        ∫ g, S.indicator (fun _ => (L * horizNorm p) ^ 2) g :=
        integral_mono_of_nonneg (ae_of_all _ fun g => sq_nonneg _) hint (ae_of_all _ hpt)
    _ = L ^ 2 * volume.real S * horizNorm p ^ 2 := by
        rw [integral_indicator_const _ hS, smul_eq_mul]
        ring

theorem integral_bumpDerivAt_sq (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∫ z, bumpDerivAt j x p z ^ 2 =
      (scale j)⁻¹ ^ 2 * ∫ g, horizontalDeriv (bump k) g p ^ 2 := by
  have hr := scale_pos j
  have e : (fun z => bumpDerivAt j x p z ^ 2) = fun z => (scale j)⁻¹ ^ 2 *
      ((scale j)⁻¹ ^ (2 * k + 2) *
        (fun w => horizontalDeriv (bump k) w p ^ 2) (chart (scale j) x z)) := by
    funext z
    simp only [bumpDerivAt]
    ring
  rw [e, integral_const_mul, integral_const_mul,
    integral_comp_chart hr x (F := fun w => horizontalDeriv (bump k) w p ^ 2)
      ((continuous_horizontalDeriv_bump p).pow 2).aestronglyMeasurable,
    ← mul_assoc ((scale j)⁻¹ ^ (2 * k + 2)), ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]

theorem norm_bumpDerivL2_sq (j : ℤ) (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ‖bumpDerivL2 j x p‖ ^ 2 = (scale j)⁻¹ ^ 2 * ∫ g, horizontalDeriv (bump k) g p ^ 2 := by
  rw [bumpDerivL2, norm_toLp_sq, integral_bumpDerivAt_sq]

theorem exists_layer_bound (hk : 0 < k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k))),
      ‖gradientField hk (Finsupp.single j b)‖ ≤ C * ‖b‖ := by
  obtain ⟨C, hC0, hC⟩ := integral_horizontalDeriv_bump_sq_le hk
  refine ⟨√C, Real.sqrt_nonneg C, fun j b => ?_⟩
  have hr := scale_pos j
  have hb0 : 0 ≤ √C * ‖b‖ := by positivity
  refine (norm_gradientField_le_iff hk _ hb0).2 fun x => ?_
  refine (norm_horizontalGradient_le_iff _ x hb0).2 fun p => ?_
  have h1 : ‖bumpDerivL2 j x p‖ ≤ (scale j)⁻¹ * (√C * horizNorm p) := by
    have h2 : ‖bumpDerivL2 j x p‖ ^ 2 ≤ ((scale j)⁻¹ * (√C * horizNorm p)) ^ 2 := by
      rw [norm_bumpDerivL2_sq, mul_pow, mul_pow, Real.sq_sqrt hC0]
      exact mul_le_mul_of_nonneg_left (hC p) (by positivity)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (by have := horizNorm_nonneg p; positivity) two_ne_zero).1 h2
  rw [synthesisDeriv_single, norm_mul, Real.norm_eq_abs, abs_of_pos hr]
  calc scale j * ‖inner ℝ (bumpDerivL2 j x p) b‖ ≤
        scale j * (‖bumpDerivL2 j x p‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hr.le
    _ ≤ scale j * ((scale j)⁻¹ * (√C * horizNorm p) * ‖b‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg b)) hr.le
    _ = √C * ‖b‖ * horizNorm p := by
        field_simp

def layerBound (hk : 0 < k) : ℝ := (exists_layer_bound hk).choose

theorem layerBound_nonneg (hk : 0 < k) : 0 ≤ layerBound hk :=
  (exists_layer_bound hk).choose_spec.1

theorem norm_gradientField_single_le (hk : 0 < k) (j : ℤ)
    (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    ‖gradientField hk (Finsupp.single j b)‖ ≤ layerBound hk * ‖b‖ :=
  (exists_layer_bound hk).choose_spec.2 j b

def layerField (hk : 0 < k) (j : ℤ) :
    Lp ℝ 2 (volume : Measure (Heis k)) →L[ℝ] HorizontalFields k :=
  (gradientFieldLinear hk ∘ₗ Finsupp.lsingle j).mkContinuous (layerBound hk)
    (norm_gradientField_single_le hk j)

theorem layerField_apply (hk : 0 < k) (j : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    layerField hk j b = gradientField hk (Finsupp.single j b) := rfl

theorem norm_layerField_le (hk : 0 < k) (j : ℤ) : ‖layerField hk j‖ ≤ layerBound hk :=
  LinearMap.mkContinuous_norm_le _ (layerBound_nonneg hk) _

theorem inner_layerField_apply (hk : 0 < k) (j : ℤ) (b : Lp ℝ 2 (volume : Measure (Heis k)))
    (x : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    inner ℝ (layerField hk j b x) (horizontalEquiv k p) =
      scale j * inner ℝ (bumpDerivL2 j x p) b := by
  rw [layerField_apply, gradientField_apply, inner_horizontalGradient, synthesisDeriv_single]

def layerTransform (hk : 0 < k) (j : ℤ) (Λ : StrongDual ℝ (HorizontalFields k)) :
    Lp ℝ 2 (volume : Measure (Heis k)) :=
  (InnerProductSpace.toDual ℝ _).symm (Λ.comp (layerField hk j))

theorem inner_layerTransform (hk : 0 < k) (j : ℤ) (Λ : StrongDual ℝ (HorizontalFields k))
    (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    inner ℝ (layerTransform hk j Λ) b = Λ (layerField hk j b) := by
  rw [layerTransform, InnerProductSpace.toDual_symm_apply]
  rfl

theorem layerTransform_add (hk : 0 < k) (j : ℤ) (Λ Λ' : StrongDual ℝ (HorizontalFields k)) :
    layerTransform hk j (Λ + Λ') = layerTransform hk j Λ + layerTransform hk j Λ' :=
  ext_inner_right ℝ fun b => by
    rw [inner_add_left, inner_layerTransform, inner_layerTransform, inner_layerTransform]
    rfl

theorem layerTransform_smul (hk : 0 < k) (j : ℤ) (c : ℝ)
    (Λ : StrongDual ℝ (HorizontalFields k)) :
    layerTransform hk j (c • Λ) = c • layerTransform hk j Λ :=
  ext_inner_right ℝ fun b => by
    rw [real_inner_smul_left, inner_layerTransform, inner_layerTransform]
    rfl

theorem layerTransform_neg (hk : 0 < k) (j : ℤ) (Λ : StrongDual ℝ (HorizontalFields k)) :
    layerTransform hk j (-Λ) = -layerTransform hk j Λ := by
  rw [← neg_one_smul ℝ Λ, layerTransform_smul, neg_one_smul]

theorem layerTransform_sub (hk : 0 < k) (j : ℤ) (Λ Λ' : StrongDual ℝ (HorizontalFields k)) :
    layerTransform hk j (Λ - Λ') = layerTransform hk j Λ - layerTransform hk j Λ' := by
  rw [sub_eq_add_neg Λ Λ', layerTransform_add, layerTransform_neg, ← sub_eq_add_neg]

theorem norm_layerTransform_le (hk : 0 < k) (j : ℤ) (Λ : StrongDual ℝ (HorizontalFields k)) :
    ‖layerTransform hk j Λ‖ ≤ layerBound hk * ‖Λ‖ := by
  rw [layerTransform, LinearIsometryEquiv.norm_map]
  refine (Λ.opNorm_comp_le _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_layerField_le hk j) (norm_nonneg Λ)

def layerEnergy (hk : 0 < k) (J : Finset ℤ) (Λ : StrongDual ℝ (HorizontalFields k)) : ℝ :=
  ∑ j ∈ J, ‖layerTransform hk j Λ‖ ^ 2

theorem layerEnergy_nonneg (hk : 0 < k) (J : Finset ℤ) (Λ : StrongDual ℝ (HorizontalFields k)) :
    0 ≤ layerEnergy hk J Λ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gradientField_smul (hk : 0 < k) (c : ℝ) (a : Test k) :
    gradientField hk (c • a) = c • gradientField hk a :=
  (gradientFieldLinear hk).map_smul c a

theorem gradientField_zero (hk : 0 < k) : gradientField hk (0 : Test k) = 0 :=
  (gradientFieldLinear hk).map_zero

theorem pairing_eq_zero_iff (hk : 0 < k) (y : LiftSpace k) : pairing hk y = 0 ↔
    ∀ a : Test k, inner ℝ y.layer (layerSequence k a) + y.functional (gradientField hk a) = 0 := by
  constructor
  · intro h a
    by_cases ha : a = 0
    · rw [ha, map_zero, inner_zero_right, zero_add, gradientField_zero, map_zero]
    have hn : 0 < ‖testEmbedding hk a‖ := by
      rw [norm_pos_iff]
      intro h0
      exact ha (testEmbedding_injective hk (h0.trans (map_zero _).symm))
    have hmem : (‖testEmbedding hk a‖)⁻¹ • a ∈ testBall k := by
      rw [testBall_iff_norm, map_smul, norm_smul, norm_inv, norm_norm]
      exact (inv_mul_cancel₀ hn.ne').le
    have h1 : pairing hk y ⟨_, hmem⟩ = 0 := by
      rw [h]
      rfl
    simp only [pairing_apply] at h1
    rw [map_smul, real_inner_smul_right, gradientField_smul, map_smul,
      smul_eq_mul, ← mul_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hn.ne')
  · intro h
    exact lp.ext (funext fun a => by
      rw [pairing_apply, h a.1]
      rfl)

theorem layerTransform_eq_neg_layer (hk : 0 < k) {y : LiftSpace k} (hy : pairing hk y = 0)
    (j : ℤ) : layerTransform hk j y.functional = -y.layer j :=
  ext_inner_right ℝ fun b => by
    rw [inner_layerTransform, inner_neg_left,
      inner_layer_eq_of_representation hk ((pairing_eq_zero_iff hk y).1 hy) j b, neg_neg]
    rfl

theorem layerEnergy_le_of_pairing_eq_zero (hk : 0 < k) {y : LiftSpace k} (hy : pairing hk y = 0)
    (J : Finset ℤ) : layerEnergy hk J y.functional ≤ ‖y.layer‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y.layer J
  have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h2, Real.rpow_natCast] at h
  refine le_of_eq_of_le ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [layerTransform_eq_neg_layer hk hy, norm_neg]

end

end B0197
