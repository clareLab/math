module

public import B0142.GaussianRotation.Exponential
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

theorem inner_eq_integral_of_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x y : Lp ℝ 2 μ} {f g : α → ℝ} (hx : x =ᵐ[μ] f) (hy : y =ᵐ[μ] g) :
    ⟪x, y⟫ = ∫ a, f a * g a ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx, hy] with a h1 h2
  rw [Real.inner_apply, h1, h2]

theorem norm_sq_eq_integral_of_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x : Lp ℝ 2 μ} {f : α → ℝ} (hx : x =ᵐ[μ] f) :
    ‖x‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae_eq hx hx]
  simp_rw [sq]

theorem abs_max_zero_le (a : ℝ) : |max a 0| ≤ |a| := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem integrable_exp_inner_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))) (t : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ exp ⟪t, y⟫ * f y) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (memLp_exp_inner t).integrable_mul hf

theorem integral_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ a, 0 ≤ f a) (g : α → ℝ) :
    ∫ a, g a ∂μ.withDensity (fun a ↦ ENNReal.ofReal (f a)) = ∫ a, f a * g a ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hf0 a)]

theorem map_inner_eq_of_integral_exp_inner_eq {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t, Integrable (fun y ↦ exp ⟪t, y⟫) μ)
    (h : ∀ t, ∫ y, exp ⟪t, y⟫ ∂μ = ∫ y, exp ⟪t, y⟫ ∂ν) (t : EuclideanSpace ℝ (Fin d)) :
    μ.map (fun x ↦ ⟪x, t⟫) = ν.map (fun x ↦ ⟪x, t⟫) := by
  have hφ : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, t⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hmgf : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ),
      mgf id (ρ.map fun x ↦ ⟪x, t⟫) s = ∫ y, exp ⟪s • t, y⟫ ∂ρ := by
    intro ρ s
    rw [mgf, integral_map hφ.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [id]
    rw [real_inner_smul_left, real_inner_comm]
  have hint : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ t, Integrable (fun y ↦ exp ⟪t, y⟫) ρ) →
      integrableExpSet id (ρ.map fun x ↦ ⟪x, t⟫) = Set.univ := by
    intro ρ hρ
    refine Set.eq_univ_of_forall fun s ↦ ?_
    show Integrable (fun y ↦ exp (s * id y)) (ρ.map fun x ↦ ⟪x, t⟫)
    rw [integrable_map_measure (by fun_prop) hφ.aemeasurable]
    refine (hρ (s • t)).congr (ae_of_all _ fun y ↦ ?_)
    simp only [Function.comp_apply, id]
    rw [real_inner_smul_left, real_inner_comm]
  have hm : mgf id (μ.map fun x ↦ ⟪x, t⟫) = mgf id (ν.map fun x ↦ ⟪x, t⟫) := by
    funext s
    rw [hmgf, hmgf, h]
  have hz : μ.map (fun x ↦ ⟪x, t⟫) = 0 ↔ ν.map (fun x ↦ ⟪x, t⟫) = 0 := by
    have h0 := congrFun hm 0
    rw [mgf_zero', mgf_zero'] at h0
    constructor
    · intro hμ0
      rw [hμ0] at h0
      simp only [FunLike.coe_zero, Pi.zero_apply, measureReal_def, ENNReal.toReal_zero] at h0
      exact Measure.measure_univ_eq_zero.1
        ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm)
    · intro hν0
      rw [hν0] at h0
      simp only [FunLike.coe_zero, Pi.zero_apply, measureReal_def, ENNReal.toReal_zero] at h0
      exact Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0)
  have heq := eqOn_complexMGF_of_mgf' hm hz
  rw [hint μ hμ, interior_univ] at heq
  exact Measure.ext_of_complexMGF_id_eq (funext fun z ↦ heq (Set.mem_univ z.re))

theorem eq_of_integral_exp_inner_eq {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t, Integrable (fun y ↦ exp ⟪t, y⟫) μ)
    (h : ∀ t, ∫ y, exp ⟪t, y⟫ ∂μ = ∫ y, exp ⟪t, y⟫ ∂ν) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have e : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)),
      charFun ρ t = charFun (ρ.map fun x ↦ ⟪x, t⟫) 1 := by
    intro ρ
    have := charFun_map_eq_charFun_map_inner_one (μ := ρ) (Y := id) aemeasurable_id t
    simpa [Measure.map_id] using this
  rw [e μ, e ν, map_inner_eq_of_integral_exp_inner_eq hμ h t]

theorem ae_eq_zero_of_integral_exp_inner_mul {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Measurable h) (hh : MemLp h 2 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (H : ∀ t, ∫ y, exp ⟪t, y⟫ * h y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0) :
    h =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] 0 := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (h y) 0 with hf₁
  set f₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (-h y) 0 with hf₂
  have hm₁ : Measurable f₁ := hm.max measurable_const
  have hm₂ : Measurable f₂ := hm.neg.max measurable_const
  have hL₁ : MemLp f₁ 2 γ := hh.mono hm₁.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simp only [Real.norm_eq_abs, hf₁]; exact abs_max_zero_le _)
  have hL₂ : MemLp f₂ 2 γ := hh.neg.mono hm₂.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, hf₂, Pi.neg_apply]; exact abs_max_zero_le _)
  have hd : ∀ t, ∫ y, exp ⟪t, y⟫ * f₁ y ∂γ = ∫ y, exp ⟪t, y⟫ * f₂ y ∂γ := by
    intro t
    rw [← sub_eq_zero, ← integral_sub (integrable_exp_inner_mul hL₁ t)
      (integrable_exp_inner_mul hL₂ t), ← H t]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hf₁, hf₂]
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  set μ₁ := γ.withDensity (fun y ↦ ENNReal.ofReal (f₁ y)) with hμ₁
  set μ₂ := γ.withDensity (fun y ↦ ENNReal.ofReal (f₂ y)) with hμ₂
  have : IsFiniteMeasure μ₁ :=
    isFiniteMeasure_withDensity_ofReal (hL₁.integrable one_le_two).hasFiniteIntegral
  have : IsFiniteMeasure μ₂ :=
    isFiniteMeasure_withDensity_ofReal (hL₂.integrable one_le_two).hasFiniteIntegral
  have hi : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f → (∀ y, 0 ≤ f y) → MemLp f 2 γ →
      ∀ t, Integrable (fun y ↦ exp ⟪t, y⟫) (γ.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
    intro f hf hf0 hL t
    rw [integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_exp_inner_mul hL t).congr (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hf0 y), mul_comm]
  have heq : μ₁ = μ₂ := by
    refine eq_of_integral_exp_inner_eq (hi hm₁ (fun _ ↦ le_max_right _ _) hL₁) fun t ↦ ?_
    rw [hμ₁, hμ₂, integral_withDensity_ofReal hm₁ (fun _ ↦ le_max_right _ _),
      integral_withDensity_ofReal hm₂ (fun _ ↦ le_max_right _ _)]
    simp_rw [mul_comm (f₁ _), mul_comm (f₂ _)]
    exact hd t
  have hae := (withDensity_eq_iff_of_sigmaFinite hm₁.ennreal_ofReal.aemeasurable
    hm₂.ennreal_ofReal.aemeasurable).1 heq
  filter_upwards [hae] with y hy
  have h12 : f₁ y = f₂ y :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).1 hy
  have := max_zero_sub_max_neg_zero_eq_self (h y)
  simp only [hf₁, hf₂] at h12
  simp only [Pi.zero_apply]
  linarith

theorem span_exp_inner_dense :
    (Submodule.span ℝ (Set.range fun t : EuclideanSpace ℝ (Fin d) ↦
      (memLp_exp_inner t).toLp (fun y ↦ exp ⟪t, y⟫))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_integral_exp_inner_mul (Lp.stronglyMeasurable x).measurable
    (Lp.memLp x) fun t ↦ ?_
  have h := hx _ (Submodule.subset_span ⟨t, rfl⟩)
  rwa [inner_eq_integral_of_ae_eq (MemLp.coeFn_toLp _) (Filter.EventuallyEq.refl _ _)] at h

end B0142
