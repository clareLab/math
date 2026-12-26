module

public import B0129.Rotation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Basic.Real.Sign

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped RealInnerProductSpace
open B0070

variable {m : ℕ}

theorem measurable_sign : Measurable Real.sign := by
  have h : Real.sign = fun r ↦ if r < 0 then -1 else if 0 < r then 1 else 0 := rfl
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

theorem sign_mul_abs_eq (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · rw [h]
    simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    ring

theorem abs_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num

theorem integral_sign_gaussianReal : ∫ t, Real.sign t ∂gaussianReal 0 1 = 0 := by
  have h : ∫ t, Real.sign (-t) ∂gaussianReal 0 1 = ∫ t, Real.sign t ∂gaussianReal 0 1 := by
    rw [← integral_map (φ := fun t : ℝ ↦ -t) measurable_neg.aemeasurable
      measurable_sign.aestronglyMeasurable, gaussianReal_map_neg, neg_zero]
  simp only [Real.sign_neg, integral_neg] at h
  linarith

theorem inner_single_one (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
  simp [EuclideanSpace.inner_single_left]

theorem continuous_euclidean_apply (i : Fin m) :
    Continuous fun x : EuclideanSpace ℝ (Fin m) ↦ x i := by
  have h : (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) =
      fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫ := funext fun x ↦ (inner_single_one i x).symm
  rw [h]
  exact continuous_const.inner continuous_id

theorem ae_coord_ne_zero : ∀ᵐ x ∂γ[m], ∀ i, x i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have h := stdGaussian_inner_eq (E := EuclideanSpace ℝ (Fin m))
    (u := EuclideanSpace.single i (1 : ℝ)) (by simp) 0
  simp only [inner_single_one] at h
  rw [ae_iff]
  simpa using h

theorem measurableSet_prod_nonneg :
    MeasurableSet {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i} :=
  measurableSet_le measurable_const
    (Finset.measurable_prod _ fun i _ ↦ (continuous_euclidean_apply i).measurable)

theorem indicator_prod_nonneg_eq {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ i, x i ≠ 0) :
    {z : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, z i}.indicator 1 x =
      1 / 2 + 1 / 2 * ∏ i, Real.sign (x i) := by
  have hp : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hx i
  have key : (∏ i, Real.sign (x i)) * |∏ i, x i| = ∏ i, x i := by
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ sign_mul_abs_eq (x i)
  rcases lt_or_gt_of_ne hp with h | h
  · rw [abs_of_neg h] at key
    have h2 : (∏ i, Real.sign (x i) + 1) * ∏ i, x i = 0 := by linear_combination -key
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [indicator_of_notMem (show x ∉ {z : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, z i} from
        not_le.2 h)]
      linear_combination -h3 / 2
    · exact absurd h3 hp
  · rw [abs_of_pos h] at key
    have h2 : (∏ i, Real.sign (x i) - 1) * ∏ i, x i = 0 := by linear_combination key
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [indicator_of_mem (show x ∈ {z : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, z i} from
        h.le)]
      simp only [Pi.one_apply]
      linear_combination -h3 / 2
    · exact absurd h3 hp

theorem measurable_prod_sign :
    Measurable fun z : EuclideanSpace ℝ (Fin m) ↦ ∏ i, Real.sign (z i) :=
  Finset.measurable_prod _ fun i _ ↦ measurable_sign.comp (continuous_euclidean_apply i).measurable

theorem abs_prod_sign_le_one (z : EuclideanSpace ℝ (Fin m)) : |∏ i, Real.sign (z i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ abs_sign_le_one _

theorem linearGrowth_prod_sign :
    LinearGrowth fun z : EuclideanSpace ℝ (Fin m) ↦ ∏ i, Real.sign (z i) :=
  ⟨measurable_prod_sign, 1, fun x ↦ by
    have := abs_prod_sign_le_one x
    have := norm_nonneg x
    linarith⟩

theorem measurePreserving_toLp :
    MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
      (Measure.pi fun _ ↦ gaussianReal 0 1) (γ[m]) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

theorem integral_stdGaussian_eq_integral_pi {F : EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : AEStronglyMeasurable F (γ[m])) :
    ∫ x, F x ∂γ[m] =
      ∫ v, F (WithLp.toLp 2 v) ∂Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
  rw [← measurePreserving_toLp.map_eq] at hF ⊢
  exact integral_map measurePreserving_toLp.measurable.aemeasurable hF

theorem ornsteinUhlenbeck_prod_sign (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x =
      ∏ i, ∫ y, Real.sign (σ * x i + √(1 - σ ^ 2) * y) ∂gaussianReal 0 1 := by
  have hF : Measurable fun y : EuclideanSpace ℝ (Fin m) ↦
      ∏ i, Real.sign ((σ • x + √(1 - σ ^ 2) • y) i) :=
    measurable_prod_sign.comp (by fun_prop)
  unfold ornsteinUhlenbeck
  rw [integral_stdGaussian_eq_integral_pi hF.aestronglyMeasurable]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact integral_fintype_prod_eq_prod (fun i y ↦ Real.sign (σ * x i + √(1 - σ ^ 2) * y))

theorem integral_prod_sign (hm : 1 ≤ m) :
    ∫ x, ∏ i : Fin m, Real.sign (x i) ∂γ[m] = 0 := by
  rw [integral_stdGaussian_eq_integral_pi measurable_prod_sign.aestronglyMeasurable]
  simp only []
  rw [integral_fintype_prod_eq_prod (fun _ t ↦ Real.sign t), integral_sign_gaussianReal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact zero_pow (by omega)

theorem integral_prod_sign_mul_ornsteinUhlenbeck (σ : ℝ) :
    ∫ x, (∏ i, Real.sign (x i)) * ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x ∂γ[m] =
      (∫ t, Real.sign t * ∫ y, Real.sign (σ * t + √(1 - σ ^ 2) * y) ∂gaussianReal 0 1
        ∂gaussianReal 0 1) ^ m := by
  have hF : Measurable fun x : EuclideanSpace ℝ (Fin m) ↦
      (∏ i, Real.sign (x i)) * ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x :=
    measurable_prod_sign.mul (measurable_ornsteinUhlenbeck measurable_prod_sign σ)
  rw [integral_stdGaussian_eq_integral_pi hF.aestronglyMeasurable]
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin m ↦ gaussianReal 0 1)
    (fun _ t ↦ Real.sign t * ∫ y, Real.sign (σ * t + √(1 - σ ^ 2) * y) ∂gaussianReal 0 1)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [ornsteinUhlenbeck_prod_sign, ← Finset.prod_mul_distrib]

theorem indicator_prod_nonneg_ae_eq :
    {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i}.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[γ[m]] fun z ↦ 1 / 2 + 1 / 2 * ∏ i, Real.sign (z i) := by
  filter_upwards [ae_coord_ne_zero] with x hx
  exact indicator_prod_nonneg_eq hx

theorem stdGaussian_real_prod_nonneg (hm : 1 ≤ m) :
    (γ[m]).real {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i} = 1 / 2 := by
  rw [← integral_indicator_one measurableSet_prod_nonneg,
    integral_congr_ae indicator_prod_nonneg_ae_eq,
    integral_add (integrable_const _) (linearGrowth_prod_sign.integrable.const_mul _),
    integral_const_mul, integral_prod_sign hm]
  simp

theorem noiseStability_prod_nonneg (hm : 1 ≤ m) {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    noiseStability σ {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i} =
      (1 + (∫ t, Real.sign t * ∫ y, Real.sign (σ * t + √(1 - σ ^ 2) * y) ∂gaussianReal 0 1
        ∂gaussianReal 0 1) ^ m) / 4 := by
  have hA := measurableSet_prod_nonneg (m := m)
  have hP := linearGrowth_prod_sign (m := m)
  have hf : LinearGrowth fun z : EuclideanSpace ℝ (Fin m) ↦
      1 / 2 + 1 / 2 * ∏ i, Real.sign (z i) := (linearGrowth_const _).add (hP.const_mul _)
  have hT : LinearGrowth (ornsteinUhlenbeck σ fun z : EuclideanSpace ℝ (Fin m) ↦
      ∏ i, Real.sign (z i)) := linearGrowth_ornsteinUhlenbeck hP (abs_le.2 ⟨hσ.1, hσ.2⟩)
  have hae := indicator_prod_nonneg_ae_eq (m := m)
  have h1 : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i}.indicator
        (1 : EuclideanSpace ℝ (Fin m) → ℝ) p.1) =ᵐ[(γ[m]).prod (γ[m])]
      fun p ↦ 1 / 2 + 1 / 2 * ∏ i, Real.sign (p.1 i) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hae
  have hae' : {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i}.indicator
      (1 : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[((γ[m]).prod (γ[m])).map
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          σ • p.1 + √(1 - σ ^ 2) • p.2)]
      fun z ↦ 1 / 2 + 1 / 2 * ∏ i, Real.sign (z i) := by
    rw [map_prod_add_stdGaussian hσ]
    exact hae
  have h2 : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i}.indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ)
        (σ • p.1 + √(1 - σ ^ 2) • p.2)) =ᵐ[(γ[m]).prod (γ[m])]
      fun p ↦ 1 / 2 + 1 / 2 * ∏ i, Real.sign ((σ • p.1 + √(1 - σ ^ 2) • p.2) i) :=
    ae_eq_comp (by fun_prop) hae'
  have hS : noiseStability σ {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i} =
      ∫ x, (1 / 2 + 1 / 2 * ∏ i, Real.sign (x i)) *
        ornsteinUhlenbeck σ (fun z ↦ 1 / 2 + 1 / 2 * ∏ i, Real.sign (z i)) x ∂γ[m] := by
    unfold noiseStability
    rw [integral_mul_ornsteinUhlenbeck_eq (linearGrowth_indicator hA) (linearGrowth_indicator hA)
      hσ, integral_mul_ornsteinUhlenbeck_eq hf hf hσ]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with p hp1 hp2
    exact congrArg₂ (· * ·) hp1 hp2
  have hTf : ∀ x : EuclideanSpace ℝ (Fin m),
      ornsteinUhlenbeck σ (fun z ↦ 1 / 2 + 1 / 2 * ∏ i, Real.sign (z i)) x =
      1 / 2 + 1 / 2 * ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x := by
    intro x
    rw [ornsteinUhlenbeck_add (linearGrowth_const _) (hP.const_mul _), ornsteinUhlenbeck_const,
      ornsteinUhlenbeck_const_mul]
  have e : ∀ x : EuclideanSpace ℝ (Fin m),
      (1 / 2 + 1 / 2 * ∏ i, Real.sign (x i)) *
        (1 / 2 + 1 / 2 * ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x) =
      1 / 4 + (1 / 4 * ∏ i, Real.sign (x i) +
        (1 / 4 * ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x +
          1 / 4 * ((∏ i, Real.sign (x i)) *
            ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x))) := fun x ↦ by ring
  rw [hS]
  simp_rw [hTf, e]
  have i1 : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ 1 / 4 * ∏ i, Real.sign (x i)) (γ[m]) :=
    hP.integrable.const_mul _
  have i2 : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      1 / 4 * ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x) (γ[m]) :=
    hT.integrable.const_mul _
  have i3 : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ 1 / 4 * ((∏ i, Real.sign (x i)) *
      ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x)) (γ[m]) :=
    (hP.integrable_mul hT).const_mul _
  have i23 : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦
      1 / 4 * ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x +
        1 / 4 * ((∏ i, Real.sign (x i)) *
          ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x)) (γ[m]) := i2.add i3
  have i123 : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ 1 / 4 * ∏ i, Real.sign (x i) +
      (1 / 4 * ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x +
        1 / 4 * ((∏ i, Real.sign (x i)) *
          ornsteinUhlenbeck σ (fun z ↦ ∏ i, Real.sign (z i)) x))) (γ[m]) := i1.add i23
  rw [integral_add (integrable_const _) i123, integral_add i1 i23, integral_add i2 i3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_prod_sign hm,
    integral_ornsteinUhlenbeck hP hσ, integral_prod_sign hm,
    integral_prod_sign_mul_ornsteinUhlenbeck]
  simp
  ring

theorem integral_sign_mul_integral_sign {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    ∫ t, Real.sign t * ∫ y, Real.sign (σ * t + √(1 - σ ^ 2) * y) ∂gaussianReal 0 1
      ∂gaussianReal 0 1 = 2 / π * arcsin σ := by
  have h1 := noiseStability_prod_nonneg (m := 1) le_rfl hσ
  have hset : {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ ∏ i, x i} =
      halfSpace (EuclideanSpace.single 0 1) 0 := by
    ext x
    simp [halfSpace, inner_single_one]
  rw [hset, noiseStability_halfSpace_zero (by simp) hσ, pow_one] at h1
  have h2 : ∫ t, Real.sign t * ∫ y, Real.sign (σ * t + √(1 - σ ^ 2) * y) ∂gaussianReal 0 1
      ∂gaussianReal 0 1 = 4 * (1 / 4 + arcsin σ / (2 * π)) - 1 := by linarith
  rw [h2]
  field_simp
  ring

theorem noiseStability_deficit_prod_nonneg (hm : 1 ≤ m) {u : EuclideanSpace ℝ (Fin m)}
    (hu : ‖u‖ = 1) {b : ℝ} (hb : (γ[m]).real (halfSpace u b) = 1 / 2) {σ : ℝ}
    (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    noiseStability σ (halfSpace u b) -
      noiseStability σ {x : EuclideanSpace ℝ (Fin m) | 0 ≤ ∏ i, x i} =
      (2 / π * arcsin σ - (2 / π * arcsin σ) ^ m) / 4 := by
  obtain rfl := eq_zero_of_stdGaussian_real_halfSpace hu hb
  rw [noiseStability_halfSpace_zero hu hσ, noiseStability_prod_nonneg hm hσ,
    integral_sign_mul_integral_sign hσ]
  field_simp
  ring

end B0129
