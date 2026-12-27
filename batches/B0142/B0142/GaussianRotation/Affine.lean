module

public import B0142.GaussianRotation.Form

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

noncomputable def affineProjection (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) +
    ⟪∫ x, f x • x ∂stdGaussian (EuclideanSpace ℝ (Fin d)), y⟫

theorem integrable_smul_id_of_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Integrable (fun x ↦ f x • x) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (IsGaussian.integrable_id.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem integrable_of_abs_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]; exact hC x)

theorem integral_mul_inner_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ⟪v, y⟫ * f y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ⟪v, ∫ x, f x • x ∂stdGaussian (EuclideanSpace ℝ (Fin d))⟫ := by
  rw [← integral_inner (integrable_smul_id_of_bound hf hC) v]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [real_inner_smul_right, mul_comm]

theorem integral_sq_sub_affineProjection {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    ∫ y, (f y - affineProjection f y) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ y, f y ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) -
        (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 -
        ‖∫ x, f x • x ∂stdGaussian (EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set a := ∫ y, f y ∂γ with ha
  set c := ∫ x, f x • x ∂γ with hc
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hfi : Integrable f γ := integrable_of_abs_le_const hf hC
  have hf2 : Integrable (fun y ↦ f y ^ 2) γ :=
    integrable_of_abs_le_const (hf.pow_const 2) (C := C ^ 2) fun y ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
  have hl1 : Integrable (fun y ↦ ⟪c, y⟫) γ := integrable_inner_stdGaussian c
  have hl2 : Integrable (fun y ↦ ⟪c, y⟫ ^ 2) γ := integrable_inner_sq_stdGaussian c
  have hfl : Integrable (fun y ↦ ⟪c, y⟫ * f y) γ := by
    refine (hl1.norm.const_mul C).mono' (hl1.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (hC y) (abs_nonneg _))
  have e1 : ∫ y, ⟪c, y⟫ * f y ∂γ = ‖c‖ ^ 2 := by
    rw [integral_mul_inner_eq hf hC c, real_inner_self_eq_norm_sq]
  have e2 : ∫ y, ⟪c, y⟫ ^ 2 ∂γ = ‖c‖ ^ 2 := integral_inner_sq_stdGaussian c
  have e3 : ∫ y, ⟪c, y⟫ ∂γ = 0 := integral_inner_stdGaussian c
  have hpt : (fun y ↦ (f y - affineProjection f y) ^ 2) = fun y ↦
      f y ^ 2 + (a ^ 2 + (⟪c, y⟫ ^ 2 + (2 * a * ⟪c, y⟫ -
        (2 * a * f y + 2 * (⟪c, y⟫ * f y))))) := by
    funext y
    simp only [affineProjection]
    ring
  rw [hpt, integral_add hf2 ((integrable_const _).fun_add (hl2.fun_add ((hl1.const_mul _).sub'
      ((hfi.const_mul _).fun_add (hfl.const_mul _))))),
    integral_add (integrable_const _) (hl2.fun_add ((hl1.const_mul _).sub'
      ((hfi.const_mul _).fun_add (hfl.const_mul _)))),
    integral_add hl2 ((hl1.const_mul _).sub' ((hfi.const_mul _).fun_add (hfl.const_mul _))),
    integral_sub (hl1.const_mul _) ((hfi.const_mul _).fun_add (hfl.const_mul _)),
    integral_add (hfi.const_mul _) (hfl.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, e1, e2, e3, integral_const, probReal_univ, one_smul, ← ha]
  ring

theorem norm_sq_integral_smul_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    ‖∫ x, f x • x ∂stdGaussian (EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
      ∫ y, f y ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have h := integral_sq_sub_affineProjection hf hC
  have h0 : 0 ≤ ∫ y, (f y - affineProjection f y) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_nonneg fun y ↦ sq_nonneg _
  nlinarith [sq_nonneg (∫ y, f y ∂stdGaussian (EuclideanSpace ℝ (Fin d)))]

theorem integral_sq_sub_sq_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    (c : ℝ) : ∫ x, g x ^ 2 ∂ν - (∫ x, g x ∂ν) ^ 2 ≤ ∫ x, (g x - c) ^ 2 ∂ν := by
  have hgi : Integrable g ν := integrable_of_abs_le_const hg hC
  have hg2 : Integrable (fun x ↦ g x ^ 2) ν :=
    integrable_of_abs_le_const (hg.pow_const 2) (C := C ^ 2) fun y ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
  have e : (fun x ↦ (g x - c) ^ 2) = fun x ↦ g x ^ 2 + (c ^ 2 - 2 * c * g x) := by
    funext x
    ring
  rw [e, integral_add hg2 ((integrable_const _).sub' (hgi.const_mul _)),
    integral_sub (integrable_const _) (hgi.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  nlinarith [sq_nonneg (∫ x, g x ∂ν - c)]

theorem integral_comp_neg_stdGaussian (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z, g (-z) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ z, g z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have h : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (MeasurableEquiv.neg _) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have := stdGaussian_map (E := EuclideanSpace ℝ (Fin d))
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
    simpa using this
  conv_rhs => rw [← h]
  rw [integral_map_equiv]
  rfl

theorem integral_sq_sub_affineProjection_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Measurable c) {C' : ℝ} (hC' : ∀ u, |c u| ≤ C') :
    ∫ y, (f y - affineProjection f y) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ∫ p, (f ((√2)⁻¹ • (p.1 + p.2)) + f ((√2)⁻¹ • (p.1 - p.2)) - c p.1) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hL : MemLp f 2 γ := MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
  have key := rotation_form_nonneg (hL.toLp f)
  obtain ⟨e4, e5⟩ := rotation_form_of_ae_eq (MemLp.coeFn_toLp hL)
  have hin : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : MemLp g 2 γ),
      ⟪hg.toLp g, hL.toLp f⟫ = ∫ y, g y * f y ∂γ :=
    fun g hg ↦ inner_eq_integral_of_ae_eq (MemLp.coeFn_toLp hg) (MemLp.coeFn_toLp hL)
  rw [e4, e5, norm_sq_eq_integral_of_ae_eq (MemLp.coeFn_toLp hL)] at key
  simp only [hin, one_mul] at key
  have hcoord : ∑ i, (∫ y, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫ * f y ∂γ) ^ 2 =
      ‖∫ x, f x • x ∂γ‖ ^ 2 := by
    have e : ∀ i, ∫ y, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫ * f y ∂γ =
        ⟪EuclideanSpace.basisFun (Fin d) ℝ i, ∫ x, f x • x ∂γ⟫ :=
      fun i ↦ integral_mul_inner_eq hf hC _
    simp_rw [e]
    rw [← real_inner_self_eq_norm_sq,
      ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner (∫ x, f x • x ∂γ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, real_inner_comm]
  rw [hcoord, ← integral_sq_sub_affineProjection hf hC] at key
  refine key.trans ?_
  set D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ f ((√2)⁻¹ • (p.1 + p.2)) + f ((√2)⁻¹ • (p.1 - p.2)) with hD
  have hDm : Measurable D := by
    simp only [hD]
    fun_prop
  have hDb : ∀ p, |D p| ≤ 2 * C := fun p ↦
    (abs_add_le _ _).trans (by linarith [hC ((√2)⁻¹ • (p.1 + p.2)), hC ((√2)⁻¹ • (p.1 - p.2))])
  set T : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∫ z, f ((√2)⁻¹ • (u + z)) ∂γ with hT
  have hfm1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f ((√2)⁻¹ • (p.1 + p.2)) := by fun_prop
  have hTm : Measurable T := (hfm1.stronglyMeasurable.integral_prod_right').measurable
  have hTb : ∀ u, |T u| ≤ C := fun u ↦ by
    have := norm_integral_le_of_norm_le_const (μ := γ) (C := C)
      (f := fun z ↦ f ((√2)⁻¹ • (u + z))) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact hC _)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact this
  have hDT : ∀ u, ∫ z, D (u, z) ∂γ = 2 * T u := by
    intro u
    simp only [hD]
    rw [integral_add (integrable_of_abs_le_const (by fun_prop) fun z ↦ hC _)
      (integrable_of_abs_le_const (by fun_prop) fun z ↦ hC _)]
    have := integral_comp_neg_stdGaussian (d := d) (fun z ↦ f ((√2)⁻¹ • (u + z)))
    simp only [← sub_eq_add_neg] at this
    rw [this]
    simp only [hT]
    ring
  have h3 : ∫ p, f ((√2)⁻¹ • (p.1 + p.2.1)) * f ((√2)⁻¹ • (p.1 + p.2.2)) ∂γ.prod (γ.prod γ) =
      ∫ u, T u ^ 2 ∂γ := by
    rw [integral_prod _ (integrable_of_abs_le_const (by fun_prop) (C := C * C) fun p ↦ by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only
    rw [integral_prod_mul (fun z ↦ f ((√2)⁻¹ • (u + z))) (fun z ↦ f ((√2)⁻¹ • (u + z))), sq]
  have hD2 : Integrable (fun p ↦ D p ^ 2) (γ.prod γ) :=
    integrable_of_abs_le_const (hDm.pow_const 2) (C := (2 * C) ^ 2) fun p ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hDb p) 2
  have hDc : Integrable (fun p ↦ (D p - c p.1) ^ 2) (γ.prod γ) :=
    integrable_of_abs_le_const ((hDm.sub (hc.comp measurable_fst)).pow_const 2)
      (C := (2 * C + C') ^ 2) fun p ↦ by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
        linarith [hDb p, hC' p.1]
  rw [h3, integral_prod _ hD2, integral_prod _ hDc]
  have hT2 : Integrable (fun u ↦ T u ^ 2) γ :=
    integrable_of_abs_le_const (hTm.pow_const 2) (C := C ^ 2) fun u ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hTb u) 2
  have hI1 : Integrable (fun u ↦ ∫ z, D (u, z) ^ 2 ∂γ) γ := hD2.integral_prod_left
  have hI2 : Integrable (fun u ↦ ∫ z, (D (u, z) - c u) ^ 2 ∂γ) γ := hDc.integral_prod_left
  rw [← integral_const_mul, ← integral_sub hI1 (hT2.const_mul 4)]
  refine integral_mono (hI1.sub (hT2.const_mul 4)) hI2 fun u ↦ ?_
  simp only
  have hv := integral_sq_sub_sq_integral_le (ν := γ) (g := fun z ↦ D (u, z))
    (hDm.comp measurable_prodMk_left) (fun z ↦ hDb (u, z)) (c u)
  rw [hDT u] at hv
  have e : (2 * T u) ^ 2 = 4 * T u ^ 2 := by ring
  linarith

end B0142
