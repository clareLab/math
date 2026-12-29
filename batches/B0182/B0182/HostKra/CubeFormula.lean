module

public import B0182.HostKra.InvariantLimit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

namespace B0182

open MeasureTheory Filter Topology Finset
open scoped BigOperators

theorem integral_mul_condExp_eq {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] (hm : m ≤ mΩ) {F G : Ω → ℂ} (hF : Measurable F)
    {C : ℝ} (hFC : ∀ x, ‖F x‖ ≤ C) :
    ∫ x, F x * (ν[G|m]) x ∂ν = ∫ x, (ν[F|m]) x * (ν[G|m]) x ∂ν := by
  have hiF : Integrable F ν := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hint : Integrable (fun x => F x * (ν[G|m]) x) ν :=
    integrable_condExp.bdd_mul hF.aestronglyMeasurable (ae_of_all _ hFC)
  have h := condExp_bilin_of_aestronglyMeasurable_right (m := m) (μ := ν)
    (ContinuousLinearMap.mul ℝ ℂ) (f := F) (g := ν[G|m])
    stronglyMeasurable_condExp.aestronglyMeasurable
    (by simpa only [ContinuousLinearMap.mul_apply'] using hint) hiF
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [← integral_condExp hm]
  exact integral_congr_ae h

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X]

theorem tendsto_integral_prod_cubeMeasure_succ (μ : ProbabilityMeasure X)
    [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) {s : ℕ} (g : (Fin (s + 1) → Bool) → X → ℂ)
    (hg : ∀ ω, Measurable (g ω)) (hg1 : ∀ ω x, ‖g ω x‖ ≤ 1) :
    Tendsto (fun n => 𝔼 h : ↥(E n), ∫ c, (∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last s)
        false ω) (c ω)) * ∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last s) true ω)
          ((h : Γ) +ᵥ c ω) ∂(cubeMeasure Γ μ s : Measure ((Fin s → Bool) → X))) atTop
      (𝓝 (∫ c, ∏ ω, g ω (c ω) ∂(cubeMeasure Γ μ (s + 1) :
        Measure ((Fin (s + 1) → Bool) → X)))) := by
  have hG0m : Measurable fun c : (Fin s → Bool) → X =>
      ∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last s) false ω) (c ω) :=
    measurable_prod_apply fun ω => hg _
  have hG1m : Measurable fun c : (Fin s → Bool) → X =>
      ∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last s) true ω) (c ω) :=
    measurable_prod_apply fun ω => hg _
  have hG0b : ∀ c : (Fin s → Bool) → X,
      ‖∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last s) false ω) (c ω)‖ ≤ 1 :=
    fun c => norm_prod_le_one fun ω => hg1 _ _
  have hG1b : ∀ c : (Fin s → Bool) → X,
      ‖∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last s) true ω) (c ω)‖ ≤ 1 :=
    fun c => norm_prod_le_one fun ω => hg1 _ _
  rw [integral_prod_cubeMeasure_succ Γ μ s g hg hg1, ← integral_mul_condExp_eq
    (invariantSigma_le Γ _) hG0m hG0b]
  have hlim := tendsto_integral_mul_orbitAverage
    (μ := (cubeMeasure Γ μ s : Measure ((Fin s → Bool) → X))) E hE hcover hG0m hG1m hG0b hG1b
  refine hlim.congr fun n => ?_
  have hb : ∀ h : ↥(E n), Integrable (fun c : (Fin s → Bool) → X =>
      (∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last s) false ω) (c ω)) *
        ∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last s) true ω) (((h : Γ) +ᵥ c) ω))
      (cubeMeasure Γ μ s : Measure ((Fin s → Bool) → X)) := fun h =>
    integrable_of_bound (hG0m.mul (hG1m.comp (measurable_const_vadd _))) (C := 1) fun c => by
      rw [norm_mul]
      exact (mul_le_mul (hG0b _) (hG1b _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  simp only [orbitAverage, Finset.mul_expect]
  rw [integral_expect _ _ fun h _ => hb h]
  rfl

end B0182
