module

public import B0142.Recovery.Signs
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem sq_integral_mul_le_of_norm (γ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure γ]
    {F φ : EuclideanSpace ℝ (Fin m) → ℝ} (hF2 : Integrable (fun ξ ↦ F ξ ^ 2) γ)
    (hFφ : Integrable (fun ξ ↦ F ξ * φ ξ) γ) (hφ2 : Integrable (fun ξ ↦ φ ξ ^ 2) γ)
    (hφ : ∫ ξ, φ ξ ^ 2 ∂γ = 1) : (∫ ξ, F ξ * φ ξ ∂γ) ^ 2 ≤ ∫ ξ, F ξ ^ 2 ∂γ := by
  set a := ∫ ξ, F ξ * φ ξ ∂γ
  have h0 : 0 ≤ ∫ ξ, (F ξ - a * φ ξ) ^ 2 ∂γ := integral_nonneg fun ξ ↦ sq_nonneg _
  have e : ∀ ξ, (F ξ - a * φ ξ) ^ 2 = F ξ ^ 2 - 2 * a * (F ξ * φ ξ) + a ^ 2 * φ ξ ^ 2 :=
    fun ξ ↦ by ring
  simp_rw [e] at h0
  have i1 : Integrable (fun ξ ↦ F ξ ^ 2 - 2 * a * (F ξ * φ ξ)) γ := hF2.sub (hFφ.const_mul _)
  have i2 : Integrable (fun ξ ↦ a ^ 2 * φ ξ ^ 2) γ := hφ2.const_mul _
  have i3 : Integrable (fun ξ ↦ 2 * a * (F ξ * φ ξ)) γ := hFφ.const_mul _
  rw [integral_add i1 i2,
    integral_sub hF2 i3, integral_const_mul, integral_const_mul, hφ] at h0
  nlinarith

theorem sq_norm_integral_le {V : Ω → EuclideanSpace ℝ (Fin m)} (hV : Measurable V)
    (hV1 : ∀ ω, ‖V ω‖ = 1) {b : Ω → ℝ} (hbm : Measurable b) (hb : Integrable b P) :
    (∫ t, |t| ∂gaussianReal 0 1) ^ 2 * ‖∫ ω, b ω • V ω ∂P‖ ^ 2 ≤
      ∫ ξ, (∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * b ω ∂P) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m)) with hγ
  set c := ∫ t, |t| ∂gaussianReal 0 1 with hc
  set n := ∫ ω, b ω • V ω ∂P with hn
  set F : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun ξ ↦ ∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * b ω ∂P with hFdef
  have hG : Measurable (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin m)) (ω : Ω) ↦
      ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * b ω) :=
    (measurable_indicator_sub_one.comp ((hV.comp measurable_snd).inner measurable_fst)).mul
      (hbm.comp measurable_snd)
  have hFm : Measurable F := hG.stronglyMeasurable.integral_prod_right.measurable
  set B := ∫ ω, |b ω| ∂P
  have hFb : ∀ ξ, |F ξ| ≤ B := by
    intro ξ
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun ω ↦ abs_nonneg _) hb.abs (ae_of_all _ fun ω ↦ ?_))
    simp only
    rw [abs_mul]
    nlinarith [abs_indicator_sub_one_le ⟪V ω, ξ⟫, abs_nonneg (b ω)]
  have hF2 : Integrable (fun ξ ↦ F ξ ^ 2) γ := by
    refine Integrable.of_bound (hFm.pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hFb ξ) 2
  by_cases hn0 : n = 0
  · rw [hn0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact integral_nonneg fun ξ ↦ sq_nonneg _
  set e := ‖n‖⁻¹ • n with he
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
  have hen : ⟪e, n⟫ = ‖n‖ := by
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hbV : Integrable (fun ω ↦ b ω • V ω) P := by
    refine hb.norm.mono' (hbm.smul hV).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, hV1, mul_one]
  have hprod : Integrable (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin m)) (ω : Ω) ↦
      ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * b ω * ⟪e, ξ⟫) (γ.prod P) := by
    refine ((integrable_inner_stdGaussian e).norm.mul_prod hb.norm).mono'
      ((hG.mul ((measurable_const.inner measurable_fst))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    show |((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V p.2, p.1⟫ - 1) * b p.2 * ⟪e, p.1⟫| ≤
      ‖⟪e, p.1⟫‖ * ‖b p.2‖
    rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_indicator_sub_one_le ⟪V p.2, p.1⟫, abs_nonneg (b p.2),
      abs_nonneg ⟪e, p.1⟫, mul_nonneg (abs_nonneg (b p.2)) (abs_nonneg ⟪e, p.1⟫)]
  have key : ∫ ξ, F ξ * ⟪e, ξ⟫ ∂γ = c * ‖n‖ := by
    have h1 : ∀ ξ, F ξ * ⟪e, ξ⟫ =
        ∫ ω, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * b ω * ⟪e, ξ⟫ ∂P :=
      fun ξ ↦ (integral_mul_const _ _).symm
    simp_rw [h1]
    rw [integral_integral_swap hprod]
    have h2 : ∀ ω, ∫ ξ, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * b ω *
        ⟪e, ξ⟫ ∂γ = c * ⟪e, b ω • V ω⟫ := by
      intro ω
      have h3 : ∀ ξ, ((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * b ω * ⟪e, ξ⟫ =
          b ω * (((Ioi (0 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) ⟪V ω, ξ⟫ - 1) * ⟪e, ξ⟫) :=
        fun ξ ↦ by ring
      simp_rw [h3]
      rw [integral_const_mul, integral_sign_inner (hV1 ω) e]
      simp only [he, hc, real_inner_smul_right, real_inner_smul_left]
      rw [real_inner_comm (V ω) n]
      ring
    simp_rw [h2]
    rw [integral_const_mul, integral_inner hbV e, hen]
  have hFφ : Integrable (fun ξ ↦ F ξ * ⟪e, ξ⟫) γ := by
    refine ((integrable_inner_stdGaussian e).norm.const_mul B).mono'
      (hFm.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hFb ξ) (abs_nonneg _)
  have hcs := sq_integral_mul_le_of_norm γ hF2 hFφ (integrable_inner_sq_stdGaussian e)
    (by rw [integral_inner_sq_stdGaussian, he1, one_pow])
  rw [key] at hcs
  calc c ^ 2 * ‖n‖ ^ 2 = (c * ‖n‖) ^ 2 := by ring
    _ ≤ ∫ ξ, F ξ ^ 2 ∂γ := hcs

end B0142
