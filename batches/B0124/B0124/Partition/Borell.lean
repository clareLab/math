module

public import B0124.Interpolation.TwoSets
public import B0124.OrnsteinUhlenbeck.HalfSpaceNoiseStability
public import B0124.Statements.Main
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem integral_comp_neg_stdGaussian {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) :
    ∫ y, g (-y) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  conv_rhs => rw [← stdGaussian_map_neg]
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]

theorem stdGaussian_real_neg_preimage {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real ((fun x ↦ -x) ⁻¹' A) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (by fun_prop) hA,
    stdGaussian_map_neg]

theorem ornsteinUhlenbeck_neg {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck (-r) g x = ornsteinUhlenbeck r (fun z ↦ g (-z)) x := by
  unfold ornsteinUhlenbeck
  rw [neg_sq, ← integral_comp_neg_stdGaussian
    (g := fun y ↦ g ((-r) • x + √(1 - r ^ 2) • y)) (hg.comp (by fun_prop))]
  congr 1
  ext y
  simp only [neg_smul, smul_neg, neg_add]

theorem noiseStability_neg_eq {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (r : ℝ) :
    noiseStability (-r) A = ∫ x, A.indicator 1 x *
      ornsteinUhlenbeck r (((fun x ↦ -x) ⁻¹' A).indicator 1) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  unfold noiseStability
  congr 1
  ext x
  rw [ornsteinUhlenbeck_neg (measurable_one.indicator hA)]
  congr 2

theorem halfSpaceNoiseStability_le_noiseStability {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {ρ : ℝ} (hρ : ρ ∈ Ioc (-1 : ℝ) 0) :
    halfSpaceNoiseStability ρ ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A) ≤
      noiseStability ρ A := by
  have hp0 : 0 ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := measureReal_nonneg
  have hp1 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ≤ 1 := measureReal_le_one
  rcases eq_or_lt_of_le hρ.2 with h0 | hneg
  · rw [h0, noiseStability_zero _ hA, halfSpaceNoiseStability_zero ⟨hp0, hp1⟩]
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ -r = ρ :=
    ⟨-ρ, ⟨by linarith, by linarith [hρ.1]⟩, neg_neg ρ⟩
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hnr : -r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hA' : MeasurableSet ((fun x ↦ -x) ⁻¹' A) := measurable_neg hA
  rw [noiseStability_neg_eq hA r]
  rcases eq_or_lt_of_le hp0 with hp | hp
  · rw [← hp, halfSpaceNoiseStability_of_nonpos le_rfl]
    refine integral_nonneg fun x ↦ mul_nonneg ?_ ?_
    · by_cases h : x ∈ A <;> simp [h]
    · exact (ornsteinUhlenbeck_indicator_mem_Icc hA' r x).1
  set C := ((fun x ↦ -x) ⁻¹' A)ᶜ with hCdef
  have hC : MeasurableSet C := hA'.compl
  have hind : ∀ z, ((fun x ↦ -x) ⁻¹' A).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z =
      1 - C.indicator 1 z := by
    intro z
    by_cases h : -z ∈ A <;> simp [C, Set.indicator, h]
  have hT : ∀ x, ornsteinUhlenbeck r (((fun x ↦ -x) ⁻¹' A).indicator 1) x =
      1 - ornsteinUhlenbeck r (C.indicator 1) x := by
    intro x
    rw [show ((fun x ↦ -x) ⁻¹' A).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun z ↦ 1 - C.indicator 1 z from funext hind,
      ornsteinUhlenbeck_sub (linearGrowth_const 1) (linearGrowth_indicator hC),
      ornsteinUhlenbeck_const]
  have hint1 := (linearGrowth_indicator hA).integrable
  have hint2 := (linearGrowth_indicator hA).integrable_mul
    (linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hC) (abs_le.2 ⟨hr'.1.le, hr'.2.le⟩))
  have heq : ∫ x, A.indicator 1 x * ornsteinUhlenbeck r (((fun x ↦ -x) ⁻¹' A).indicator 1) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real A -
        ∫ x, A.indicator 1 x * ornsteinUhlenbeck r (C.indicator 1) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp_rw [hT, mul_sub, mul_one]
    rw [integral_sub hint1 hint2, integral_indicator_one hA]
  rw [heq]
  have hCm : (stdGaussian (EuclideanSpace ℝ (Fin n))).real C =
      1 - (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    rw [hCdef, measureReal_compl hA', probReal_univ, stdGaussian_real_neg_preimage hA]
  rcases eq_or_lt_of_le hp1 with hq | hq
  · have hC0' : (stdGaussian (EuclideanSpace ℝ (Fin n))).real C = 0 := by
      rw [hCm, hq, sub_self]
    have hC0 : (stdGaussian (EuclideanSpace ℝ (Fin n))) C = 0 :=
      (measureReal_eq_zero_iff).1 hC0'
    have hae : C.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[stdGaussian
        (EuclideanSpace ℝ (Fin n))] fun _ ↦ 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hC0] with x hx
      simp [hx]
    have hz : ∀ x, ornsteinUhlenbeck r (C.indicator 1) x = 0 := fun x ↦ by
      rw [ornsteinUhlenbeck_congr_ae hr' hae x, ornsteinUhlenbeck_const]
    simp_rw [hz, mul_zero, integral_zero, sub_zero]
    rw [hq, halfSpaceNoiseStability_of_one_le le_rfl]
  have hpI : (stdGaussian (EuclideanSpace ℝ (Fin n))).real A ∈ Ioo (0 : ℝ) 1 := ⟨hp, hq⟩
  have hU := integral_indicator_mul_ornsteinUhlenbeck_le hA hC hp hq
    (by rw [hCm]; linarith) (by rw [hCm]; linarith) hr
  rw [hCm, normalQuantile_one_sub hpI, neg_neg] at hU
  have hb : 1 - normalCdf (-normalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A)) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real A := by
    rw [normalCdf_neg, normalCdf_normalQuantile hpI]
    ring
  have key := sub_upperOrthantProbability_neg hr'
    (-normalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A))
  rw [neg_neg, upperOrthantProbability_self hnr, hb] at key
  linarith

theorem convexOn_halfSpaceNoiseStability {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    ConvexOn ℝ (Icc 0 1) (halfSpaceNoiseStability a) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
    (continuous_halfSpaceNoiseStability ha).continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun q hq ↦
      (hasDerivAt_halfSpaceNoiseStability_right ha hq).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro p hp q hq hpq
    rw [(hasDerivAt_halfSpaceNoiseStability_right ha hp).deriv,
      (hasDerivAt_halfSpaceNoiseStability_right ha hq).deriv]
    have h1 := one_add_pos_of_mem ha
    have hl : 0 ≤ √(1 - a ^ 2) / (1 + a) := by positivity
    have h2 := strictMonoOn_normalQuantile.monotoneOn hp hq hpq
    have h3 := strictMono_normalCdf.monotone (mul_le_mul_of_nonneg_left h2 hl)
    linarith

theorem mul_noiseStability_halfSpace_le_sum_noiseStability :
    ∀ ρ : ℝ, -1 < ρ → ρ ≤ 0 → ∀ (d k : ℕ) (A : Fin k → Set (EuclideanSpace ℝ (Fin d)))
      (u : EuclideanSpace ℝ (Fin d)) (b : ℝ), IsPartition A → ‖u‖ = 1 →
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (halfSpace u b) = 1 / (k : ℝ) →
      k * noiseStability ρ (halfSpace u b) ≤ ∑ i, noiseStability ρ (A i) := by
  intro ρ hρ1 hρ0 d k A u b hA hu hH
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hρ : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ1, by linarith⟩
  rw [noiseStability_halfSpace_of_mem_Ioo hu b hρ, hH]
  have hsum : ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) = 1 := by
    rw [← measureReal_iUnion_fintype hA.2.1 hA.1, hA.2.2, probReal_univ]
  have hJ := (convexOn_halfSpaceNoiseStability hρ).map_sum_le (t := Finset.univ)
    (w := fun _ ↦ 1 / (k : ℝ)) (p := fun i ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i))
    (fun i _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun i _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hJ
  have hS : ∀ i, halfSpaceNoiseStability ρ
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i)) ≤
      noiseStability ρ (A i) := fun i ↦
        halfSpaceNoiseStability_le_noiseStability (hA.1 i) ⟨hρ1, hρ0⟩
  calc (k : ℝ) * halfSpaceNoiseStability ρ (1 / k) ≤
      k * (1 / k * ∑ i, halfSpaceNoiseStability ρ
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i))) :=
        mul_le_mul_of_nonneg_left hJ hkR.le
    _ = ∑ i, halfSpaceNoiseStability ρ ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i)) := by
        field_simp
    _ ≤ ∑ i, noiseStability ρ (A i) := Finset.sum_le_sum fun i _ ↦ hS i

end B0124
