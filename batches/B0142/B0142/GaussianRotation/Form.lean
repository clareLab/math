module

public import B0142.GaussianRotation.Density
public import B0142.GaussianRotation.Kernel
public import B0142.GaussianRotation.Rotation

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

theorem integral_sum_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
    (F : Fin m → Fin m → α → ℝ) (hF : ∀ k l, Integrable (F k l) μ) :
    ∫ p, ∑ k, ∑ l, F k l p ∂μ = ∑ k, ∑ l, ∫ p, F k l p ∂μ := by
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hF k l]
  exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hF k l

theorem sq_sum_eq_sum_sum {α : Type*} {m : ℕ} (f : Fin m → α → ℝ) (p : α) :
    (∑ k, f k p) ^ 2 = ∑ k, ∑ l, f k p * f l p := by
  rw [sq, Finset.sum_mul_sum]

theorem sum_sq_inner_basisFun {m : ℕ} (c : Fin m → ℝ) (t : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i, (∑ k, c k * ⟪EuclideanSpace.basisFun (Fin d) ℝ i, t k⟫) ^ 2 =
      ∑ k, ∑ l, c k * c l * ⟪t k, t l⟫ := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner (t k) (t l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (t k) (EuclideanSpace.basisFun (Fin d) ℝ i)]
  ring

theorem exp_sum_rotation_form {m : ℕ} (a : Fin m → ℝ) (t : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ y, (∑ k, a k * exp ⟪t k, y⟫) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) -
      (∫ y, 1 * ∑ k, a k * exp ⟪t k, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 -
      ∑ i, (∫ y, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫ * ∑ k, a k * exp ⟪t k, y⟫
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
    ∫ p, ((∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 + p.2)⟫) +
        ∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 - p.2)⟫) ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) -
    4 * ∫ p, (∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 + p.2.1)⟫) *
        ∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 + p.2.2)⟫
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  set w : Fin m → ℝ := fun k ↦ exp (‖t k‖ ^ 2 / 2) with hw
  set c : Fin m → ℝ := fun k ↦ a k * w k with hc
  have h1 : ∫ y, (∑ k, a k * exp ⟪t k, y⟫) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∑ k, ∑ l, c k * c l * exp ⟪t k, t l⟫ := by
    simp_rw [sq_sum_eq_sum_sum (fun k y ↦ a k * exp ⟪t k, y⟫)]
    have hi : ∀ k l, Integrable (fun y ↦ a k * exp ⟪t k, y⟫ * (a l * exp ⟪t l, y⟫))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      intro k l
      simp_rw [mul_mul_mul_comm (a k)]
      exact (integrable_exp_inner_mul (memLp_exp_inner (t l)) (t k)).const_mul _
    rw [integral_sum_sum _ hi]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [mul_mul_mul_comm (a k)]
    rw [integral_const_mul, integral_exp_inner_mul_exp_inner, exp_norm_add_sq]
    simp only [hc, hw]
    ring
  have h2 : ∫ y, 1 * ∑ k, a k * exp ⟪t k, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∑ k, c k := by
    simp_rw [one_mul]
    have hi : ∀ k ∈ (Finset.univ : Finset (Fin m)), Integrable (fun y ↦ a k * exp ⟪t k, y⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun k _ ↦
      (integrable_exp_inner (t k)).const_mul _
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_exp_inner]
  have h3 : ∀ i, ∫ y, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫ * ∑ k, a k * exp ⟪t k, y⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∑ k, c k * ⟪EuclideanSpace.basisFun (Fin d) ℝ i, t k⟫ := by
    intro i
    simp_rw [Finset.mul_sum]
    have e : ∀ k y, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫ * (a k * exp ⟪t k, y⟫) =
        a k * (exp ⟪t k, y⟫ * ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫) := fun k y ↦ by ring
    simp_rw [e]
    have hi : ∀ k ∈ (Finset.univ : Finset (Fin m)), Integrable
        (fun y ↦ a k * (exp ⟪t k, y⟫ * ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun k _ ↦
      (integrable_exp_inner_mul (memLp_inner_stdGaussian _) (t k)).const_mul _
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_exp_inner_mul_inner]
    simp only [hc, hw]
    ring
  have h4 : ∫ p, ((∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 + p.2)⟫) +
        ∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 - p.2)⟫) ^ 2
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∑ k, ∑ l, c k * c l * (2 * exp ⟪t k, t l⟫ + 2) := by
    have e : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ((∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 + p.2)⟫) +
          ∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 - p.2)⟫) ^ 2 =
        ∑ k, ∑ l, a k * a l * ((exp ⟪t k, (√2)⁻¹ • (p.1 + p.2)⟫ +
          exp ⟪t k, (√2)⁻¹ • (p.1 - p.2)⟫) * (exp ⟪t l, (√2)⁻¹ • (p.1 + p.2)⟫ +
          exp ⟪t l, (√2)⁻¹ • (p.1 - p.2)⟫)) := by
      intro p
      rw [← Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [e]
    have hi : ∀ k l, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        a k * a l * ((exp ⟪t k, (√2)⁻¹ • (p.1 + p.2)⟫ + exp ⟪t k, (√2)⁻¹ • (p.1 - p.2)⟫) *
          (exp ⟪t l, (√2)⁻¹ • (p.1 + p.2)⟫ + exp ⟪t l, (√2)⁻¹ • (p.1 - p.2)⟫)))
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))) := fun k l ↦
      (integrable_exp_rotation (t k) (t l)).const_mul _
    rw [integral_sum_sum _ hi]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, integral_exp_rotation, exp_add, exp_add]
    simp only [hc, hw]
    ring
  have h5 : ∫ p, (∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 + p.2.1)⟫) *
        ∑ k, a k * exp ⟪t k, (√2)⁻¹ • (p.1 + p.2.2)⟫
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ∑ k, ∑ l, c k * c l * exp (⟪t k, t l⟫ / 2) := by
    simp_rw [Finset.sum_mul_sum]
    have e : ∀ k l (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)), a k * exp ⟪t k, (√2)⁻¹ • (p.1 + p.2.1)⟫ *
          (a l * exp ⟪t l, (√2)⁻¹ • (p.1 + p.2.2)⟫) =
        a k * a l * (exp ⟪t k, (√2)⁻¹ • (p.1 + p.2.1)⟫ *
          exp ⟪t l, (√2)⁻¹ • (p.1 + p.2.2)⟫) := fun k l p ↦ by ring
    simp_rw [e]
    have hi : ∀ k l, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ a k * a l * (exp ⟪t k, (√2)⁻¹ • (p.1 + p.2.1)⟫ *
          exp ⟪t l, (√2)⁻¹ • (p.1 + p.2.2)⟫))
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((stdGaussian
          (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) :=
      fun k l ↦ (integrable_exp_rotation_fst_snd (t k) (t l)).const_mul _
    rw [integral_sum_sum _ hi]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, integral_exp_rotation_fst_snd, exp_add, exp_add]
    simp only [hc, hw]
    ring
  rw [h1, h2, h4, h5]
  simp_rw [h3]
  rw [sum_sq_inner_basisFun c t, sq, Finset.sum_mul_sum]
  have hK := sum_mul_mul_rotationSeries_nonneg c t
  have hsum : ∑ k, ∑ l, c k * c l * (exp ⟪t k, t l⟫ + 3 + ⟪t k, t l⟫ -
      4 * exp (⟪t k, t l⟫ / 2)) =
      (∑ k, ∑ l, c k * c l * (2 * exp ⟪t k, t l⟫ + 2)) -
        4 * (∑ k, ∑ l, c k * c l * exp (⟪t k, t l⟫ / 2)) -
        ((∑ k, ∑ l, c k * c l * exp ⟪t k, t l⟫) - (∑ k, ∑ l, c k * c l) -
          ∑ k, ∑ l, c k * c l * ⟪t k, t l⟫) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  linarith

theorem exists_exp_sum_of_mem_span {x : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))}
    (hx : x ∈ Submodule.span ℝ (Set.range fun t : EuclideanSpace ℝ (Fin d) ↦
      (memLp_exp_inner t).toLp (fun y ↦ exp ⟪t, y⟫))) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (t : Fin m → EuclideanSpace ℝ (Fin d)),
      x =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] fun y ↦ ∑ k, a k * exp ⟪t k, y⟫ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    refine ⟨1, fun _ ↦ 1, fun _ ↦ t, (MemLp.coeFn_toLp _).trans (ae_of_all _ fun y ↦ ?_)⟩
    simp
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, (Lp.coeFn_zero _ _ _).trans (ae_of_all _ fun y ↦ ?_)⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨m, a, t, hm⟩ := hx
    obtain ⟨n, b, s, hn⟩ := hy
    refine ⟨m + n, Fin.append a b, Fin.append t s, ?_⟩
    filter_upwards [Lp.coeFn_add x y, hm, hn] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  | smul c x _ hx =>
    obtain ⟨m, a, t, hm⟩ := hx
    refine ⟨m, fun k ↦ c * a k, t, ?_⟩
    filter_upwards [Lp.coeFn_smul c x, hm] with z h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, Finset.mul_sum]
    simp_rw [mul_assoc]

theorem rotation_form_of_ae_eq {x : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hx : x =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] g) :
    ‖Lp.compMeasurePreserving _ measurePreserving_add_div_sqrt_two x +
        Lp.compMeasurePreserving _ measurePreserving_sub_div_sqrt_two x‖ ^ 2 =
      ∫ p, (g ((√2)⁻¹ • (p.1 + p.2)) + g ((√2)⁻¹ • (p.1 - p.2))) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    ⟪Lp.compMeasurePreserving _ measurePreserving_add_fst_div_sqrt_two x,
        Lp.compMeasurePreserving _ measurePreserving_add_snd_div_sqrt_two x⟫ =
      ∫ p, g ((√2)⁻¹ • (p.1 + p.2.1)) * g ((√2)⁻¹ • (p.1 + p.2.2))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  constructor
  · refine norm_sq_eq_integral_of_ae_eq ?_
    filter_upwards [Lp.coeFn_add
        (Lp.compMeasurePreserving _ measurePreserving_add_div_sqrt_two x)
        (Lp.compMeasurePreserving _ measurePreserving_sub_div_sqrt_two x),
      Lp.coeFn_compMeasurePreserving x measurePreserving_add_div_sqrt_two,
      Lp.coeFn_compMeasurePreserving x measurePreserving_sub_div_sqrt_two,
      measurePreserving_add_div_sqrt_two.quasiMeasurePreserving.ae_eq_comp hx,
      measurePreserving_sub_div_sqrt_two.quasiMeasurePreserving.ae_eq_comp hx]
      with p h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3]
    exact congrArg₂ (· + ·) h4 h5
  · refine inner_eq_integral_of_ae_eq ?_ ?_
    · exact (Lp.coeFn_compMeasurePreserving x measurePreserving_add_fst_div_sqrt_two).trans
        (measurePreserving_add_fst_div_sqrt_two.quasiMeasurePreserving.ae_eq_comp hx)
    · exact (Lp.coeFn_compMeasurePreserving x measurePreserving_add_snd_div_sqrt_two).trans
        (measurePreserving_add_snd_div_sqrt_two.quasiMeasurePreserving.ae_eq_comp hx)

theorem rotation_form_nonneg : ∀ x : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin d))),
    ‖x‖ ^ 2 - ⟪(memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)), x⟫ ^ 2 -
      ∑ i, ⟪(memLp_inner_stdGaussian (EuclideanSpace.basisFun (Fin d) ℝ i)).toLp
        (fun y ↦ ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫), x⟫ ^ 2 ≤
    ‖Lp.compMeasurePreserving _ measurePreserving_add_div_sqrt_two x +
        Lp.compMeasurePreserving _ measurePreserving_sub_div_sqrt_two x‖ ^ 2 -
      4 * ⟪Lp.compMeasurePreserving _ measurePreserving_add_fst_div_sqrt_two x,
        Lp.compMeasurePreserving _ measurePreserving_add_snd_div_sqrt_two x⟫ := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  intro x
  set Φ : Lp ℝ 2 γ → ℝ := fun x ↦
    ‖Lp.compMeasurePreserving _ measurePreserving_add_div_sqrt_two x +
        Lp.compMeasurePreserving _ measurePreserving_sub_div_sqrt_two x‖ ^ 2 -
      4 * ⟪Lp.compMeasurePreserving _ measurePreserving_add_fst_div_sqrt_two x,
        Lp.compMeasurePreserving _ measurePreserving_add_snd_div_sqrt_two x⟫ -
    (‖x‖ ^ 2 - ⟪(memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)), x⟫ ^ 2 -
      ∑ i, ⟪(memLp_inner_stdGaussian (EuclideanSpace.basisFun (Fin d) ℝ i)).toLp
        (fun y ↦ ⟪EuclideanSpace.basisFun (Fin d) ℝ i, y⟫), x⟫ ^ 2) with hΦ
  suffices h : 0 ≤ Φ x from sub_nonneg.1 h
  have hc1 := (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_div_sqrt_two (d := d)) :
    Lp ℝ 2 γ →ₗᵢ[ℝ] Lp ℝ 2 (γ.prod γ)).continuous
  have hc2 := (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_div_sqrt_two (d := d)) :
    Lp ℝ 2 γ →ₗᵢ[ℝ] Lp ℝ 2 (γ.prod γ)).continuous
  have hc3 := (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_fst_div_sqrt_two (d := d)) :
    Lp ℝ 2 γ →ₗᵢ[ℝ] Lp ℝ 2 (γ.prod (γ.prod γ))).continuous
  have hc4 := (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_snd_div_sqrt_two (d := d)) :
    Lp ℝ 2 γ →ₗᵢ[ℝ] Lp ℝ 2 (γ.prod (γ.prod γ))).continuous
  have hcont : Continuous Φ := by
    refine (((hc1.add hc2).norm.pow 2).sub (continuous_const.mul (hc3.inner hc4))).sub
      (((continuous_norm.pow 2).sub ((continuous_const.inner continuous_id).pow 2)).sub
        (continuous_finsetSum _ fun i _ ↦ (continuous_const.inner continuous_id).pow 2))
  set S := Submodule.span ℝ (Set.range fun t : EuclideanSpace ℝ (Fin d) ↦
    (memLp_exp_inner t).toLp (fun y ↦ exp ⟪t, y⟫)) with hS
  have hsub : (S : Set (Lp ℝ 2 γ)) ⊆ {x | 0 ≤ Φ x} := by
    intro x hx
    obtain ⟨m, a, t, hm⟩ := exists_exp_sum_of_mem_span hx
    obtain ⟨e4, e5⟩ := rotation_form_of_ae_eq hm
    have h := exp_sum_rotation_form a t
    have hin : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : MemLp f 2 γ),
        ⟪hf.toLp f, x⟫ = ∫ y, f y * ∑ k, a k * exp ⟪t k, y⟫ ∂γ :=
      fun f hf ↦ inner_eq_integral_of_ae_eq (MemLp.coeFn_toLp hf) hm
    simp only [Set.mem_ofPred_eq, hΦ]
    rw [e4, e5, norm_sq_eq_integral_of_ae_eq hm]
    simp only [hin]
    linarith
  have hcl : closure (S : Set (Lp ℝ 2 γ)) ⊆ {x | 0 ≤ Φ x} :=
    closure_minimal hsub (isClosed_le continuous_const hcont)
  rw [← Submodule.topologicalClosure_coe, hS, span_exp_inner_dense] at hcl
  exact hcl (Submodule.mem_top)

end B0142
