module

public import B0142.GaussianRotation.Exponential
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

theorem map_smul_add_smul_stdGaussian {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun p ↦ a • p.1 + b • p.2) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a • p.1 + b • p.2) := by fun_prop
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_stdGaussian]
  have e : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Complex.exp (⟪a • p.1 + b • p.2, t⟫ * Complex.I) =
        Complex.exp (⟪p.1, a • t⟫ * Complex.I) * Complex.exp (⟪p.2, b • t⟫ * Complex.I) := by
    intro p
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    push_cast
    ring_nf
  simp_rw [e]
  rw [integral_prod_mul (fun x ↦ Complex.exp (⟪x, a • t⟫ * Complex.I))
    (fun x ↦ Complex.exp (⟪x, b • t⟫ * Complex.I)), ← charFun_apply, ← charFun_apply,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hn : ‖a • t‖ ^ 2 + ‖b • t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    linear_combination ‖t‖ ^ 2 * h
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hn
  push_cast at hc
  linear_combination (-1 / 2 : ℂ) * hc

theorem measurePreserving_smul_add_smul {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a • p.1 + b • p.2) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  ⟨by fun_prop, map_smul_add_smul_stdGaussian h⟩

theorem inv_sqrt_two_sq : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem measurePreserving_add_div_sqrt_two :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (√2)⁻¹ • (p.1 + p.2)) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h := measurePreserving_smul_add_smul (d := d) (a := (√2)⁻¹) (b := (√2)⁻¹)
    (by rw [inv_sqrt_two_sq]; norm_num)
  simpa only [smul_add] using h

theorem measurePreserving_sub_div_sqrt_two :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (√2)⁻¹ • (p.1 - p.2)) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h := measurePreserving_smul_add_smul (d := d) (a := (√2)⁻¹) (b := -(√2)⁻¹)
    (by rw [neg_sq, inv_sqrt_two_sq]; norm_num)
  simpa only [smul_sub, neg_smul, ← sub_eq_add_neg] using h

theorem measurePreserving_add_fst_div_sqrt_two :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ (√2)⁻¹ • (p.1 + p.2.1))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  measurePreserving_add_div_sqrt_two.comp
    ((MeasurePreserving.id (stdGaussian (EuclideanSpace ℝ (Fin d)))).prod measurePreserving_fst)

theorem measurePreserving_add_snd_div_sqrt_two :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ (√2)⁻¹ • (p.1 + p.2.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  measurePreserving_add_div_sqrt_two.comp
    ((MeasurePreserving.id (stdGaussian (EuclideanSpace ℝ (Fin d)))).prod measurePreserving_snd)

theorem norm_inv_sqrt_two_smul_sq (x : EuclideanSpace ℝ (Fin d)) :
    ‖(√2)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_sqrt_two_sq]
  ring

theorem exp_rotation_mul_exp_rotation (t s u z : EuclideanSpace ℝ (Fin d)) :
    (exp ⟪t, (√2)⁻¹ • (u + z)⟫ + exp ⟪t, (√2)⁻¹ • (u - z)⟫) *
      (exp ⟪s, (√2)⁻¹ • (u + z)⟫ + exp ⟪s, (√2)⁻¹ • (u - z)⟫) =
    exp (⟪(√2)⁻¹ • (t + s), u⟫ + ⟪(√2)⁻¹ • (t + s), z⟫) +
      exp (⟪(√2)⁻¹ • (t + s), u⟫ + ⟪(√2)⁻¹ • (t - s), z⟫) +
      exp (⟪(√2)⁻¹ • (t + s), u⟫ + ⟪(√2)⁻¹ • (s - t), z⟫) +
      exp (⟪(√2)⁻¹ • (t + s), u⟫ + ⟪-((√2)⁻¹ • (t + s)), z⟫) := by
  rw [add_mul, mul_add, mul_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
    real_inner_smul_left, real_inner_smul_right]
  ring_nf

theorem integrable_exp_inner_add_inner (v w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      exp (⟪v, p.1⟫ + ⟪w, p.2⟫)) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  simp_rw [exp_add]
  exact (integrable_exp_inner v).mul_prod (integrable_exp_inner w)

theorem integrable_exp_rotation (t s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (exp ⟪t, (√2)⁻¹ • (p.1 + p.2)⟫ + exp ⟪t, (√2)⁻¹ • (p.1 - p.2)⟫) *
        (exp ⟪s, (√2)⁻¹ • (p.1 + p.2)⟫ + exp ⟪s, (√2)⁻¹ • (p.1 - p.2)⟫))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  simp_rw [exp_rotation_mul_exp_rotation]
  exact (((integrable_exp_inner_add_inner _ _).add (integrable_exp_inner_add_inner _ _)).add
    (integrable_exp_inner_add_inner _ _)).add (integrable_exp_inner_add_inner _ _)

theorem integral_exp_rotation (t s : EuclideanSpace ℝ (Fin d)) :
    ∫ p, (exp ⟪t, (√2)⁻¹ • (p.1 + p.2)⟫ + exp ⟪t, (√2)⁻¹ • (p.1 - p.2)⟫) *
        (exp ⟪s, (√2)⁻¹ • (p.1 + p.2)⟫ + exp ⟪s, (√2)⁻¹ • (p.1 - p.2)⟫)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) =
    2 * exp (‖t‖ ^ 2 / 2 + ‖s‖ ^ 2 / 2 + ⟪t, s⟫) + 2 * exp (‖t‖ ^ 2 / 2 + ‖s‖ ^ 2 / 2) := by
  simp_rw [exp_rotation_mul_exp_rotation]
  have h1 := integrable_exp_inner_add_inner (d := d)
  rw [integral_add ?_ (h1 _ _), integral_add ?_ (h1 _ _), integral_add (h1 _ _) (h1 _ _),
    integral_exp_inner_prod, integral_exp_inner_prod, integral_exp_inner_prod,
    integral_exp_inner_prod]
  · rw [norm_neg]
    simp only [norm_inv_sqrt_two_smul_sq]
    rw [norm_add_sq_real, norm_sub_sq_real, norm_sub_sq_real, real_inner_comm t s]
    ring_nf
  all_goals first
    | exact (h1 _ _).add (h1 _ _)
    | exact ((h1 _ _).add (h1 _ _)).add (h1 _ _)

theorem integral_exp_rotation_fst_snd (t s : EuclideanSpace ℝ (Fin d)) :
    ∫ p, exp ⟪t, (√2)⁻¹ • (p.1 + p.2.1)⟫ * exp ⟪s, (√2)⁻¹ • (p.1 + p.2.2)⟫
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) =
    exp (‖t‖ ^ 2 / 2 + ‖s‖ ^ 2 / 2 + ⟪t, s⟫ / 2) := by
  have e : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      exp ⟪t, (√2)⁻¹ • (p.1 + p.2.1)⟫ * exp ⟪s, (√2)⁻¹ • (p.1 + p.2.2)⟫ =
        exp (⟪(√2)⁻¹ • (t + s), p.1⟫ + ⟪(√2)⁻¹ • t, p.2.1⟫ + ⟪(√2)⁻¹ • s, p.2.2⟫) := by
    intro p
    rw [← exp_add]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring_nf
  simp_rw [e]
  rw [integral_exp_inner_prod_prod]
  simp only [norm_inv_sqrt_two_smul_sq]
  rw [norm_add_sq_real]
  ring_nf

theorem integrable_exp_rotation_fst_snd (t s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ exp ⟪t, (√2)⁻¹ • (p.1 + p.2.1)⟫ *
        exp ⟪s, (√2)⁻¹ • (p.1 + p.2.2)⟫)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))))) := by
  have e : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      exp ⟪t, (√2)⁻¹ • (p.1 + p.2.1)⟫ * exp ⟪s, (√2)⁻¹ • (p.1 + p.2.2)⟫ =
        exp ⟪(√2)⁻¹ • (t + s), p.1⟫ * (exp ⟪(√2)⁻¹ • t, p.2.1⟫ * exp ⟪(√2)⁻¹ • s, p.2.2⟫) := by
    intro p
    simp only [← exp_add, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring_nf
  simp_rw [e]
  exact (integrable_exp_inner _).mul_prod ((integrable_exp_inner _).mul_prod
    (integrable_exp_inner _))

theorem exp_norm_add_sq (t s : EuclideanSpace ℝ (Fin d)) :
    exp (‖t + s‖ ^ 2 / 2) = exp (‖t‖ ^ 2 / 2) * exp (‖s‖ ^ 2 / 2) * exp ⟪t, s⟫ := by
  rw [← exp_add, ← exp_add, norm_add_sq_real]
  ring_nf

end B0142
