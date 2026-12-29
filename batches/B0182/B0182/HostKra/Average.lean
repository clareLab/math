module

public import B0182.Range.Criteria
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

section Bounded

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integrable_of_bound [IsFiniteMeasure μ] {𝕜 : Type*} [RCLike 𝕜] {g : X → 𝕜}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

theorem integral_expect {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι) (F : ι → X → 𝕜)
    (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, 𝔼 i ∈ s, F i x ∂μ = 𝔼 i ∈ s, ∫ x, F i x ∂μ := by
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum s hF]

theorem integrable_expect {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (s : Finset ι) (F : ι → X → 𝕜)
    (hF : ∀ i ∈ s, Integrable (F i) μ) : Integrable (fun x => 𝔼 i ∈ s, F i x) μ := by
  simp_rw [Finset.expect_eq_sum_div_card]
  exact (integrable_finsetSum s hF).div_const _

theorem conj_expect {ι : Type*} (s : Finset ι) (F : ι → ℂ) :
    conj (𝔼 i ∈ s, F i) = 𝔼 i ∈ s, conj (F i) := by
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [map_div₀, map_sum, map_natCast]

theorem norm_expect_le_expect_norm {ι : Type*} (s : Finset ι) (F : ι → ℂ) :
    ‖𝔼 i ∈ s, F i‖ ≤ 𝔼 i ∈ s, ‖F i‖ := by
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem measurable_expect {ι : Type*} (s : Finset ι) {F : ι → X → ℂ}
    (hF : ∀ i, Measurable (F i)) : Measurable fun x => 𝔼 i ∈ s, F i x := by
  simp_rw [Finset.expect_eq_sum_div_card]
  exact (Finset.measurable_sum s fun i _ => hF i).div_const _

end Bounded

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

noncomputable def orbitAverage (H : AddSubgroup Γ) [Fintype H] (g : X → ℂ) (x : X) : ℂ :=
  𝔼 h : H, g ((h : Γ) +ᵥ x)

variable (H K : AddSubgroup Γ) [Fintype H] [Fintype K]

theorem measurable_orbitAverage {g : X → ℂ} (hg : Measurable g) :
    Measurable (orbitAverage H g) :=
  measurable_expect _ fun h => hg.comp (measurable_const_vadd ((h : H) : Γ))

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem norm_orbitAverage_le {g : X → ℂ} {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (x : X) :
    ‖orbitAverage H g x‖ ≤ C := by
  refine (norm_expect_le_expect_norm _ _).trans ?_
  calc 𝔼 h : H, ‖g ((h : Γ) +ᵥ x)‖ ≤ 𝔼 _h : H, C := expect_le_expect fun h _ => hC _
    _ = C := expect_const univ_nonempty C

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem orbitAverage_orbitAverage (hHK : H ≤ K) (g : X → ℂ) :
    orbitAverage K (orbitAverage H g) = orbitAverage K g := by
  funext x
  simp only [orbitAverage, vadd_vadd]
  rw [expect_comm]
  have key : ∀ h : H, 𝔼 k : K, g (((h : Γ) + (k : Γ)) +ᵥ x) = 𝔼 k : K, g ((k : Γ) +ᵥ x) := by
    intro h
    refine Fintype.expect_equiv (Equiv.addLeft (⟨h, hHK h.2⟩ : K)) _ _ fun k => ?_
    simp
  simp_rw [key]
  exact expect_const univ_nonempty _

theorem integral_orbitAverage [IsFiniteMeasure μ] {g : X → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : ∫ x, orbitAverage H g x ∂μ = ∫ x, g x ∂μ := by
  unfold orbitAverage
  rw [integral_expect univ (fun (h : H) x => g ((h : Γ) +ᵥ x)) fun h _ =>
    integrable_of_bound (hg.comp (measurable_const_vadd _)) fun x => hC _]
  simp_rw [integral_vadd_eq_self (μ := μ) g]
  exact expect_const univ_nonempty _

theorem integral_mul_conj_orbitAverage [IsFiniteMeasure μ] {g : X → ℂ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, g x * conj (orbitAverage H g x) ∂μ =
      ∫ x, orbitAverage H g x * conj (orbitAverage H g x) ∂μ := by
  have hm : ∀ γ : Γ, Measurable fun x => g (γ +ᵥ x) := fun γ => hg.comp (measurable_const_vadd γ)
  have hb : ∀ γ δ : Γ, Integrable (fun x => g (γ +ᵥ x) * conj (g (δ +ᵥ x))) μ := by
    intro γ δ
    refine integrable_of_bound ((hm γ).mul (Complex.continuous_conj.measurable.comp (hm δ)))
      (C := C * C) fun x => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  have hb0 : ∀ δ : Γ, Integrable (fun x => g x * conj (g (δ +ᵥ x))) μ := by
    intro δ
    simpa using hb 0 δ
  set a : Γ → ℂ := fun γ => ∫ x, g x * conj (g (γ +ᵥ x)) ∂μ with ha
  have shift : ∀ γ δ : Γ, ∫ x, g (γ +ᵥ x) * conj (g (δ +ᵥ x)) ∂μ = a (δ - γ) := by
    intro γ δ
    rw [ha]
    have := integral_vadd_eq_self (μ := μ) (fun x => g x * conj (g ((δ - γ) +ᵥ x))) (g := γ)
    simp only [vadd_vadd, sub_add_cancel] at this
    exact this
  have e0 : ∀ x, g x * conj (orbitAverage H g x) =
      𝔼 h : H, g x * conj (g ((h : Γ) +ᵥ x)) := by
    intro x
    simp only [orbitAverage, conj_expect, mul_expect]
  have e1 : ∀ x, orbitAverage H g x * conj (orbitAverage H g x) =
      𝔼 h : H, 𝔼 h' : H, g ((h : Γ) +ᵥ x) * conj (g ((h' : Γ) +ᵥ x)) := by
    intro x
    simp only [orbitAverage, conj_expect]
    exact Finset.expect_mul_expect _ _ _ _
  have lhs : ∫ x, g x * conj (orbitAverage H g x) ∂μ = 𝔼 h : H, a h := by
    simp_rw [e0]
    rw [integral_expect _ _ fun h _ => hb0 _]
  have inner : ∀ h : H, ∫ x, 𝔼 h' : H, g ((h : Γ) +ᵥ x) * conj (g ((h' : Γ) +ᵥ x)) ∂μ =
      𝔼 h : H, a h := by
    intro h
    rw [integral_expect _ _ fun h' _ => hb _ _]
    simp_rw [shift]
    refine Fintype.expect_equiv (Equiv.subRight h) _ _ fun h' => ?_
    simp
  have rhs : ∫ x, orbitAverage H g x * conj (orbitAverage H g x) ∂μ = 𝔼 h : H, a h := by
    simp_rw [e1]
    rw [integral_expect _ _ fun h _ => integrable_expect _ _ fun h' _ => hb _ _]
    simp_rw [inner]
    exact expect_const univ_nonempty _
  rw [lhs, rhs]

theorem integral_mul_conj_orbitAverage_eq_norm_sq [IsFiniteMeasure μ] {g : X → ℂ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, g x * conj (orbitAverage H g x) ∂μ = ((∫ x, ‖orbitAverage H g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [integral_mul_conj_orbitAverage H hg hC, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.mul_conj', Complex.ofReal_pow]

theorem integral_norm_sq_orbitAverage_le [IsFiniteMeasure μ] {u : X → ℂ} (hu : Measurable u)
    {C : ℝ} (hC : ∀ x, ‖u x‖ ≤ C) :
    ∫ x, ‖orbitAverage K u x‖ ^ 2 ∂μ ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hm : ∀ γ : Γ, Measurable fun x => u (γ +ᵥ x) := fun γ => hu.comp (measurable_const_vadd γ)
  have hsq : ∀ γ : Γ, Integrable (fun x => ‖u (γ +ᵥ x)‖ ^ 2) μ := by
    intro γ
    refine integrable_of_bound ((hm γ).norm.pow_const 2) (C := C ^ 2) fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2
  have point : ∀ x, ‖orbitAverage K u x‖ ^ 2 ≤ 𝔼 k : K, ‖u ((k : Γ) +ᵥ x)‖ ^ 2 := by
    intro x
    calc ‖orbitAverage K u x‖ ^ 2 ≤ (𝔼 k : K, ‖u ((k : Γ) +ᵥ x)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_expect_le_expect_norm _ _) 2
      _ ≤ 𝔼 k : K, ‖u ((k : Γ) +ᵥ x)‖ ^ 2 := by
          have := expect_mul_sq_le_sq_mul_sq univ (fun k : K => ‖u ((k : Γ) +ᵥ x)‖)
            (fun _ => (1 : ℝ))
          simpa [expect_const univ_nonempty] using this
  have hk : ∀ k : K, ∫ x, ‖u ((k : Γ) +ᵥ x)‖ ^ 2 ∂μ = ∫ x, ‖u x‖ ^ 2 ∂μ := fun k =>
    integral_vadd_eq_self (μ := μ) (fun x => ‖u x‖ ^ 2)
  calc ∫ x, ‖orbitAverage K u x‖ ^ 2 ∂μ ≤ ∫ x, 𝔼 k : K, ‖u ((k : Γ) +ᵥ x)‖ ^ 2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          (integrable_expect _ _ fun k _ => hsq _) (ae_of_all _ point)
    _ = ∫ x, ‖u x‖ ^ 2 ∂μ := by
        rw [integral_expect _ _ fun k _ => hsq _]
        simp_rw [hk]
        exact expect_const univ_nonempty _

theorem integral_norm_sq_orbitAverage_anti [IsFiniteMeasure μ] (hHK : H ≤ K) {g : X → ℂ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, ‖orbitAverage K g x‖ ^ 2 ∂μ ≤ ∫ x, ‖orbitAverage H g x‖ ^ 2 ∂μ := by
  rw [← orbitAverage_orbitAverage H K hHK g]
  exact integral_norm_sq_orbitAverage_le K (measurable_orbitAverage H hg)
    (norm_orbitAverage_le H hC)

end B0182
