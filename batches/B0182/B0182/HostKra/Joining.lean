module

public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

section RelativeProduct

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

noncomputable def relativeProduct (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) :
    Measure (Ω × Ω) :=
  (condExpKernel μ m ×ₖ condExpKernel μ m) ∘ₘ μ.trim hm

omit [StandardBorelSpace Ω] in
theorem isProbabilityMeasure_trim (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) :
    IsProbabilityMeasure (μ.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩

instance isProbabilityMeasure_relativeProduct (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) : IsProbabilityMeasure (relativeProduct μ hm) := by
  have := isProbabilityMeasure_trim μ hm
  rw [relativeProduct]
  infer_instance

theorem integral_mul_condExpKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    (F G : Ω → ℂ) (a : Ω) :
    ∫ q, F q.1 * G q.2 ∂((condExpKernel μ m ×ₖ condExpKernel μ m) a) =
      (∫ y, F y ∂condExpKernel μ m a) * ∫ y, G y ∂condExpKernel μ m a := by
  rw [Kernel.prod_apply]
  exact integral_prod_mul F G

theorem integral_relativeProduct (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {F G : Ω → ℂ} (hF : Measurable F) (hG : Measurable G) {C : ℝ} (hFC : ∀ x, ‖F x‖ ≤ C)
    (hGC : ∀ x, ‖G x‖ ≤ C) :
    ∫ q, F q.1 * G q.2 ∂relativeProduct μ hm = ∫ x, (μ[F|m]) x * (μ[G|m]) x ∂μ := by
  have := isProbabilityMeasure_trim μ hm
  have hFG : Measurable fun q : Ω × Ω => F q.1 * G q.2 :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hbound : ∀ q : Ω × Ω, ‖F q.1 * G q.2‖ ≤ C * C := fun q => by
    rw [norm_mul]
    exact mul_le_mul (hFC _) (hGC _) (norm_nonneg _) ((norm_nonneg _).trans (hFC q.1))
  have hint : Integrable (fun q : Ω × Ω => F q.1 * G q.2)
      (((condExpKernel μ m ×ₖ condExpKernel μ m) ∘ₖ Kernel.const Unit (μ.trim hm)) ()) :=
    Integrable.of_bound hFG.aestronglyMeasurable (C * C) (ae_of_all _ hbound)
  rw [relativeProduct, Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint,
    Kernel.const_apply]
  simp_rw [integral_mul_condExpKernel μ F G]
  have hmF : StronglyMeasurable[m] fun a => ∫ y, F y ∂condExpKernel μ m a :=
    hF.stronglyMeasurable.integral_condExpKernel
  have hmG : StronglyMeasurable[m] fun a => ∫ y, G y ∂condExpKernel μ m a :=
    hG.stronglyMeasurable.integral_condExpKernel
  rw [← integral_trim hm (f := fun a =>
    (∫ y, F y ∂condExpKernel μ m a) * ∫ y, G y ∂condExpKernel μ m a) (hmF.mul hmG)]
  have hiF : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hiG : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ hGC)
  refine integral_congr_ae ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hiF,
    condExp_ae_eq_integral_condExpKernel hm hiG] with x hx hy
  rw [hx, hy]

end RelativeProduct

section Invariant

variable (Γ : Type*) {X : Type*} [AddGroup Γ] [AddAction Γ X]

@[instance_reducible]
def invariantSigma (mX : MeasurableSpace X) : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet[mX] s ∧ ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' s = s
  measurableSet_empty := ⟨@MeasurableSet.empty X mX, fun _ => Set.preimage_empty⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun γ => by rw [Set.preimage_compl, hs.2 γ]⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i => (hf i).1, fun γ => by
    rw [Set.preimage_iUnion]
    exact congrArg Set.iUnion (funext fun i => (hf i).2 γ)⟩

theorem invariantSigma_le (mX : MeasurableSpace X) : invariantSigma Γ mX ≤ mX :=
  fun _ hs => hs.1

variable {Γ}

theorem apply_vadd_of_measurable_invariantSigma {mX : MeasurableSpace X} {β : Type*}
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : X → β}
    (hf : Measurable[invariantSigma Γ mX] f) (γ : Γ) (x : X) : f (γ +ᵥ x) = f x := by
  have hs := (hf (measurableSet_singleton (f x))).2 γ
  have hx : x ∈ (γ +ᵥ ·) ⁻¹' (f ⁻¹' {f x}) := by
    rw [hs]
    rfl
  exact hx

end Invariant

end B0182
