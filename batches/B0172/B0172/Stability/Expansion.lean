module

public import B0172.Kernel.Comparison
public import B0172.Stability.NoiseExpansion

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def smoothedIndicator (ρ : ℝ) (P : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ρ = 0 then ⟪moment P, x⟫ else ρ⁻¹ * (ornsteinUhlenbeck ρ (P.indicator 1) x - (γ).real P)

noncomputable def chaosRemainder (A P : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (A.indicator 1 x - P.indicator 1 x) - ((γ).real A - (γ).real P) - ⟪moment A - moment P, x⟫

noncomputable def noiseStabilityRemainder (ρ : ℝ) (A P : Fin k → Set (EuclideanSpace ℝ (Fin n))) :
    ℝ :=
  if ρ = 0 then 0 else
    ρ⁻¹ * ∑ m, ∫ x, chaosRemainder (A m) (P m) x *
      ornsteinUhlenbeck ρ (chaosRemainder (A m) (P m)) x ∂γ

theorem linearGrowth_indicator_sub {A P : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hP : MeasurableSet P) :
    LinearGrowth (fun x ↦ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - P.indicator 1 x) :=
  (linearGrowth_indicator hA).sub (linearGrowth_indicator hP)

theorem linearGrowth_chaosRemainder {A P : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hP : MeasurableSet P) : LinearGrowth (chaosRemainder A P) :=
  ((linearGrowth_indicator_sub hA hP).sub (linearGrowth_const _)).sub (linearGrowth_inner _)

theorem integral_indicator_sub {A P : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hP : MeasurableSet P) :
    ∫ x, (A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - P.indicator 1 x) ∂γ =
      (γ).real A - (γ).real P := by
  rw [integral_sub (linearGrowth_indicator hA).integrable (linearGrowth_indicator hP).integrable,
    integral_indicator_one hA, integral_indicator_one hP]

theorem integral_indicator_sub_smul {A P : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hP : MeasurableSet P) :
    ∫ x, (A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - P.indicator 1 x) • x ∂γ =
      moment A - moment P := by
  simp_rw [sub_smul]
  rw [integral_sub (integrable_smul_id (linearGrowth_indicator hA))
    (integrable_smul_id (linearGrowth_indicator hP)), integral_indicator_smul_id hA,
    integral_indicator_smul_id hP]

theorem integral_indicator_sub_mul_inner {A P : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hP : MeasurableSet P) (w : EuclideanSpace ℝ (Fin n)) :
    ∫ x, (A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - P.indicator 1 x) * ⟪w, x⟫ ∂γ =
      ⟪w, moment A - moment P⟫ := by
  rw [← integral_indicator_sub_smul hA hP, inner_integral_smul_id
    (linearGrowth_indicator_sub hA hP)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

theorem cell_term_sub {A P : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hP : MeasurableSet P) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hρ0 : ρ ≠ 0) :
    (∫ x, A.indicator 1 x * ornsteinUhlenbeck ρ (A.indicator 1) x ∂γ - (γ).real A ^ 2) -
      (∫ x, P.indicator 1 x * ornsteinUhlenbeck ρ (P.indicator 1) x ∂γ - (γ).real P ^ 2) =
    ρ * (2 * ∫ x, (A.indicator 1 x - P.indicator 1 x) * smoothedIndicator ρ P x ∂γ +
      ‖moment A - moment P‖ ^ 2) +
      ∫ x, chaosRemainder A P x * ornsteinUhlenbeck ρ (chaosRemainder A P) x ∂γ := by
  have hg := linearGrowth_indicator hP
  have he := linearGrowth_indicator_sub hA hP
  have hsplit : (A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) =
      fun y ↦ P.indicator 1 y + (A.indicator 1 y - P.indicator 1 y) := by
    funext y
    ring
  have hadd : ∫ x, A.indicator 1 x * ornsteinUhlenbeck ρ (A.indicator 1) x ∂γ =
      ∫ x, P.indicator 1 x * ornsteinUhlenbeck ρ (P.indicator 1) x ∂γ +
        2 * ∫ x, (A.indicator 1 x - P.indicator 1 x) *
          ornsteinUhlenbeck ρ (P.indicator 1) x ∂γ +
        ∫ x, (A.indicator 1 x - P.indicator 1 x) *
          ornsteinUhlenbeck ρ (fun y ↦ A.indicator 1 y - P.indicator 1 y) x ∂γ := by
    rw [← integral_add_mul_ornsteinUhlenbeck_add hg he hρ]
    congr 1
    funext x
    rw [← hsplit]
    ring
  have hea := integral_indicator_sub hA hP
  have hew := integral_indicator_sub_smul hA hP
  have heq : ∫ x, (A.indicator 1 x - P.indicator 1 x) *
      ornsteinUhlenbeck ρ (fun y ↦ A.indicator 1 y - P.indicator 1 y) x ∂γ =
      ((γ).real A - (γ).real P) ^ 2 + ρ * ‖moment A - moment P‖ ^ 2 +
        ∫ x, chaosRemainder A P x * ornsteinUhlenbeck ρ (chaosRemainder A P) x ∂γ :=
    integral_mul_ornsteinUhlenbeck_eq_add he hea hew hρ
  have hU : ∫ x, (A.indicator 1 x - P.indicator 1 x) * smoothedIndicator ρ P x ∂γ =
      ρ⁻¹ * (∫ x, (A.indicator 1 x - P.indicator 1 x) *
        ornsteinUhlenbeck ρ (P.indicator 1) x ∂γ - (γ).real P * ((γ).real A - (γ).real P)) := by
    have hT := linearGrowth_ornsteinUhlenbeck hg (abs_le.2 hρ)
    simp only [smoothedIndicator, ite_eq_right hρ0]
    have e : (fun x ↦ (A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - P.indicator 1 x) *
        (ρ⁻¹ * (ornsteinUhlenbeck ρ (P.indicator 1) x - (γ).real P))) =
        fun x ↦ ρ⁻¹ * ((A.indicator 1 x - P.indicator 1 x) *
          ornsteinUhlenbeck ρ (P.indicator 1) x - (γ).real P *
            (A.indicator 1 x - P.indicator 1 x)) := by
      funext x
      ring
    rw [e, integral_const_mul, integral_sub (he.integrable_mul hT)
      (he.integrable.const_mul _), integral_const_mul, hea]
  rw [hadd, hU, heq]
  field_simp
  ring

theorem noiseStabilitySlope_sub {A P : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ m, MeasurableSet (A m)) (hP : ∀ m, MeasurableSet (P m)) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    noiseStabilitySlope ρ A - noiseStabilitySlope ρ P =
      ∑ m, (2 * ∫ x, ((A m).indicator 1 x - (P m).indicator 1 x) *
        smoothedIndicator ρ (P m) x ∂γ + ‖moment (A m) - moment (P m)‖ ^ 2) +
        noiseStabilityRemainder ρ A P := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    simp only [noiseStabilitySlope, noiseStabilityRemainder, smoothedIndicator, ↓reduceIte,
      add_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_indicator_sub_mul_inner (hA m) (hP m), norm_sub_sq_real, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm (moment (A m)) (moment (P m))]
    ring
  · simp only [noiseStabilitySlope, noiseStabilityRemainder, ite_eq_right hρ0]
    have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hρ
    have hc := fun m ↦ cell_term_sub (hA m) (hP m) hρ' hρ0
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hρ0,
      one_mul]

end B0172
