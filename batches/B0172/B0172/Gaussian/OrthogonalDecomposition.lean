module

public import B0172.Gaussian.Subspace

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def complementProjection (u v x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - ⟪u, x⟫ • u - ⟪v, x⟫ • v

noncomputable def orthogonalSum (u v : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin n) :=
  p.2 0 • u + p.2 1 • v + complementProjection u v p.1

theorem continuous_complementProjection (u v : EuclideanSpace ℝ (Fin n)) :
    Continuous (complementProjection u v) := by
  unfold complementProjection
  fun_prop

theorem continuous_orthogonalSum (u v : EuclideanSpace ℝ (Fin n)) :
    Continuous (orthogonalSum u v) := by
  unfold orthogonalSum
  have := continuous_complementProjection u v
  fun_prop

theorem measurable_orthogonalSum (u v : EuclideanSpace ℝ (Fin n)) :
    Measurable (orthogonalSum u v) :=
  (continuous_orthogonalSum u v).measurable

theorem inner_toLp_two (y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪y, (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))⟫ = y 0 * a + y 1 * b := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

theorem norm_toLp_two_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem inner_complementProjection_comm (u v x t : EuclideanSpace ℝ (Fin n)) :
    ⟪complementProjection u v x, t⟫ = ⟪x, complementProjection u v t⟫ := by
  simp only [complementProjection, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm x u, real_inner_comm x v]
  ring

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

omit hv in
theorem inner_complementProjection_left (x : EuclideanSpace ℝ (Fin n)) :
    ⟪u, complementProjection u v x⟫ = 0 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [complementProjection, inner_sub_right, real_inner_smul_right, huu, huv]
  ring

omit hu in
theorem inner_complementProjection_right (x : EuclideanSpace ℝ (Fin n)) :
    ⟪v, complementProjection u v x⟫ = 0 := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  simp only [complementProjection, inner_sub_right, real_inner_smul_right, hvv, hvu]
  ring

omit hv in
theorem inner_orthogonalSum_left (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    ⟪u, orthogonalSum u v p⟫ = p.2 0 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [orthogonalSum, inner_add_right, real_inner_smul_right, huu, huv,
    inner_complementProjection_left hu huv]
  ring

omit hu in
theorem inner_orthogonalSum_right (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    ⟪v, orthogonalSum u v p⟫ = p.2 1 := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  simp only [orthogonalSum, inner_add_right, real_inner_smul_right, hvv, hvu,
    inner_complementProjection_right hv huv]
  ring

theorem complementProjection_orthogonalSum
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    complementProjection u v (orthogonalSum u v p) = complementProjection u v p.1 := by
  rw [complementProjection, inner_orthogonalSum_left hu huv,
    inner_orthogonalSum_right hv huv, orthogonalSum]
  abel

theorem norm_complementProjection_sq (t : EuclideanSpace ℝ (Fin n)) :
    ‖complementProjection u v t‖ ^ 2 = ‖t‖ ^ 2 - ⟪u, t⟫ ^ 2 - ⟪v, t⟫ ^ 2 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq t]
  simp only [complementProjection, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, huu, hvv, huv, hvu, real_inner_comm t u, real_inner_comm t v]
  ring

omit hu hv huv in
theorem inner_orthogonalSum (t : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    ⟪orthogonalSum u v p, t⟫ = ⟪p.1, complementProjection u v t⟫ +
      ⟪p.2, (WithLp.toLp 2 ![⟪u, t⟫, ⟪v, t⟫] : EuclideanSpace ℝ (Fin 2))⟫ := by
  rw [inner_toLp_two, orthogonalSum, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_complementProjection_comm]
  ring

theorem map_orthogonalSum_stdGaussian :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin 2)))).map (orthogonalSum u v) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hm := measurable_orthogonalSum u v
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), charFun_stdGaussian]
  simp_rw [inner_orthogonalSum (u := u) (v := v), Complex.ofReal_add, add_mul, Complex.exp_add]
  have key := integral_prod_mul (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (ν := stdGaussian (EuclideanSpace ℝ (Fin 2)))
    (fun x ↦ Complex.exp (⟪x, complementProjection u v t⟫ * Complex.I))
    (fun y ↦ Complex.exp (⟪y, (WithLp.toLp 2 ![⟪u, t⟫, ⟪v, t⟫] :
      EuclideanSpace ℝ (Fin 2))⟫ * Complex.I))
  beta_reduce at key
  rw [key, ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have hr : ‖complementProjection u v t‖ ^ 2 +
      ‖(WithLp.toLp 2 ![⟪u, t⟫, ⟪v, t⟫] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [norm_complementProjection_sq hu hv huv, norm_toLp_two_sq]
    ring
  have hc : (‖complementProjection u v t‖ : ℂ) ^ 2 +
      (‖(WithLp.toLp 2 ![⟪u, t⟫, ⟪v, t⟫] : EuclideanSpace ℝ (Fin 2))‖ : ℂ) ^ 2 =
        (‖t‖ : ℂ) ^ 2 := by
    exact_mod_cast hr
  congr 1
  linear_combination (-1 / 2 : ℂ) * hc

theorem integrable_slices {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun p ↦ f (orthogonalSum u v p))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))) := by
  have hm := measurable_orthogonalSum u v
  have hmap := map_orthogonalSum_stdGaussian hu hv huv
  rw [← hmap] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).1 hf

theorem integral_eq_integral_slices {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, ∫ y, f (orthogonalSum u v (x, y)) ∂stdGaussian (EuclideanSpace ℝ (Fin 2))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hm := measurable_orthogonalSum u v
  have hmap := map_orthogonalSum_stdGaussian hu hv huv
  have hi := integrable_slices hu hv huv hf
  rw [← hmap] at hf
  conv_lhs => rw [← hmap]
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hi

theorem ae_slices {p : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), p x) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ᵐ y ∂stdGaussian (EuclideanSpace ℝ (Fin 2)), p (orthogonalSum u v (x, y)) := by
  have hm := measurable_orthogonalSum u v
  have hmap := map_orthogonalSum_stdGaussian hu hv huv
  rw [← hmap] at h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map hm.aemeasurable h)

end Orthonormal

end B0172
