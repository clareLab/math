module

public import B0182.HostKra.Average
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

theorem conj_mul_self_addChar {H : Type*} [AddCommGroup H] [Finite H] (ψ : AddChar H ℂ) (h : H) :
    conj (ψ h) * ψ h = 1 := by
  rw [Complex.conj_mul', AddChar.norm_apply]
  norm_num

theorem expect_conj_mul_addChar {H : Type*} [AddCommGroup H] [Fintype H] (φ ψ : AddChar H ℂ) :
    𝔼 h : H, conj (φ h) * ψ h = if φ = ψ then 1 else 0 := by
  have e : ∀ h : H, conj (φ h) * ψ h = (ψ * φ⁻¹) h := by
    intro h
    rw [mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_conj, mul_comm]
  simp_rw [e]
  rw [AddChar.expect_eq_ite, ← AddChar.one_eq_zero]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (mul_inv_eq_one.1 h1).symm h2
  · exact absurd (by rw [h2, mul_inv_cancel]) h1
  · rfl

theorem sum_conj_addChar {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] (h : H) :
    ∑ ψ : AddChar H ℂ, conj (ψ h) = if h = 0 then (Fintype.card H : ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj]
  rw [AddChar.sum_apply_eq_ite]
  simp only [neg_eq_zero]

theorem expect_norm_sq_sum_addChar {H : Type*} [AddCommGroup H] [Fintype H]
    (w : AddChar H ℂ → ℂ) :
    𝔼 h : H, ‖∑ ψ : AddChar H ℂ, ψ h * w ψ‖ ^ 2 = ∑ ψ : AddChar H ℂ, ‖w ψ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.expect_sum_comm]
  have e : ∀ φ : AddChar H ℂ, 𝔼 h : H, ψ h * w ψ * (conj (φ h) * conj (w φ)) =
      w ψ * conj (w φ) * if φ = ψ then 1 else 0 := by
    intro φ
    rw [← expect_conj_mul_addChar φ ψ, Finset.mul_expect]
    refine Finset.expect_congr rfl fun h _ => ?_
    ring
  simp_rw [e, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

noncomputable def isotypicProjection (H : AddSubgroup Γ) [Fintype H] (ψ : AddChar H ℂ)
    (g : X → ℂ) (x : X) : ℂ :=
  𝔼 h : H, conj (ψ h) * g ((h : Γ) +ᵥ x)

variable (H : AddSubgroup Γ) [Fintype H]

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem isotypicProjection_vadd (ψ : AddChar H ℂ) (g : X → ℂ) (h' : H) (x : X) :
    isotypicProjection H ψ g ((h' : Γ) +ᵥ x) = ψ h' * isotypicProjection H ψ g x := by
  unfold isotypicProjection
  simp_rw [vadd_vadd]
  rw [Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight h') _ _ fun h => ?_
  simp only [Equiv.coe_addRight, AddSubgroup.coe_add, AddChar.map_add_eq_mul, map_mul]
  have e := conj_mul_self_addChar ψ h'
  linear_combination (-(conj (ψ h) * g (((h : Γ) + (h' : Γ)) +ᵥ x))) * e

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem norm_isotypicProjection_le (ψ : AddChar H ℂ) {g : X → ℂ} {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) (x : X) : ‖isotypicProjection H ψ g x‖ ≤ C := by
  refine (norm_expect_le_expect_norm _ _).trans ?_
  calc 𝔼 h : H, ‖conj (ψ h) * g ((h : Γ) +ᵥ x)‖ ≤ 𝔼 _h : H, C := by
        refine expect_le_expect fun h _ => ?_
        rw [norm_mul, Complex.norm_conj, AddChar.norm_apply, one_mul]
        exact hC _
    _ = C := expect_const univ_nonempty C

theorem measurable_isotypicProjection (ψ : AddChar H ℂ) {g : X → ℂ} (hg : Measurable g) :
    Measurable (isotypicProjection H ψ g) := by
  unfold isotypicProjection
  exact measurable_expect _ fun h => measurable_const.mul (hg.comp (measurable_const_vadd _))

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem isotypicProjection_isotypicProjection_of_le {K : AddSubgroup Γ} [Fintype K] (hHK : H ≤ K)
    (ψ : AddChar H ℂ) (φ : AddChar K ℂ) (hψφ : ∀ h : H, φ (AddSubgroup.inclusion hHK h) = ψ h)
    (g : X → ℂ) :
    isotypicProjection K φ (isotypicProjection H ψ g) = isotypicProjection K φ g := by
  funext x
  unfold isotypicProjection
  simp_rw [vadd_vadd, Finset.mul_expect]
  rw [Finset.expect_comm]
  have inner : ∀ h : H, 𝔼 k : K, conj (φ k) * (conj (ψ h) * g (((h : Γ) + (k : Γ)) +ᵥ x)) =
      𝔼 k : K, conj (φ k) * g ((k : Γ) +ᵥ x) := by
    intro h
    refine Fintype.expect_equiv (Equiv.addRight (AddSubgroup.inclusion hHK h)) _ _ fun k => ?_
    simp only [Equiv.coe_addRight, AddSubgroup.coe_add, AddSubgroup.coe_inclusion,
      AddChar.map_add_eq_mul, map_mul, hψφ]
    rw [add_comm (h : Γ)]
    ring
  simp_rw [inner]
  exact expect_const univ_nonempty _

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem isotypicProjection_of_le_isotypicProjection {K : AddSubgroup Γ} [Fintype K]
    (hHK : H ≤ K) (ψ : AddChar H ℂ) (φ : AddChar K ℂ)
    (hψφ : ∀ h : H, φ (AddSubgroup.inclusion hHK h) = ψ h) (g : X → ℂ) :
    isotypicProjection H ψ (isotypicProjection K φ g) = isotypicProjection K φ g := by
  funext x
  have e : ∀ h : H, isotypicProjection K φ g ((h : Γ) +ᵥ x) =
      ψ h * isotypicProjection K φ g x := by
    intro h
    rw [← hψφ h, ← isotypicProjection_vadd K φ g (AddSubgroup.inclusion hHK h) x,
      AddSubgroup.coe_inclusion]
  show 𝔼 h : H, conj (ψ h) * isotypicProjection K φ g ((h : Γ) +ᵥ x) =
    isotypicProjection K φ g x
  simp_rw [e, ← mul_assoc, conj_mul_self_addChar, one_mul]
  exact expect_const univ_nonempty _

theorem integral_mul_conj_isotypicProjection [IsFiniteMeasure μ] (ψ : AddChar H ℂ) {g : X → ℂ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, g x * conj (isotypicProjection H ψ g x) ∂μ =
      ∫ x, isotypicProjection H ψ g x * conj (isotypicProjection H ψ g x) ∂μ := by
  set P := isotypicProjection H ψ g with hP
  have hPm : Measurable P := measurable_isotypicProjection H ψ hg
  have hPC : ∀ x, ‖P x‖ ≤ C := norm_isotypicProjection_le H ψ hC
  have hint : ∀ γ : Γ, Integrable (fun x => g (γ +ᵥ x) * conj (P x)) μ := by
    intro γ
    refine integrable_of_bound ((hg.comp (measurable_const_vadd γ)).mul
      (Complex.continuous_conj.measurable.comp hPm)) (C := C * C) fun x => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC _) (hPC _) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  have shift : ∀ h : H, ∫ x, g ((h : Γ) +ᵥ x) * conj (P x) ∂μ =
      ψ h * ∫ x, g x * conj (P x) ∂μ := by
    intro h
    have := integral_vadd_eq_self (μ := μ) (fun x => g x * conj (P ((-(h : Γ)) +ᵥ x)))
      (g := (h : Γ))
    simp only [neg_vadd_vadd] at this
    rw [this, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e := isotypicProjection_vadd H ψ g (-h) x
    rw [AddSubgroup.coe_neg] at e
    simp only [hP, e, map_mul, AddChar.map_neg_eq_conj, Complex.conj_conj]
    ring
  have lhs : ∫ x, P x * conj (P x) ∂μ =
      𝔼 h : H, conj (ψ h) * ∫ x, g ((h : Γ) +ᵥ x) * conj (P x) ∂μ := by
    have e : ∀ x, P x * conj (P x) = 𝔼 h : H, conj (ψ h) * (g ((h : Γ) +ᵥ x) * conj (P x)) := by
      intro x
      show (𝔼 h : H, conj (ψ h) * g ((h : Γ) +ᵥ x)) * conj (P x) = _
      rw [Finset.expect_mul]
      refine Finset.expect_congr rfl fun h _ => ?_
      ring
    simp_rw [e]
    rw [integral_expect _ _ fun h _ => (hint _).const_mul _]
    simp_rw [integral_const_mul]
  rw [lhs]
  simp_rw [shift, ← mul_assoc, conj_mul_self_addChar, one_mul]
  exact (expect_const univ_nonempty _).symm

theorem integral_isotypicProjection_mul_conj_eq_zero {ψ φ : AddChar H ℂ} (hψφ : ψ ≠ φ)
    (g g' : X → ℂ) :
    ∫ x, isotypicProjection H ψ g x * conj (isotypicProjection H φ g' x) ∂μ = 0 := by
  set F : X → ℂ := fun x => isotypicProjection H ψ g x * conj (isotypicProjection H φ g' x)
    with hF
  have hshift : ∀ h : H, ∫ x, F x ∂μ = ψ h * conj (φ h) * ∫ x, F x ∂μ := by
    intro h
    conv_lhs => rw [← integral_vadd_eq_self (μ := μ) F (g := (h : Γ))]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hF, isotypicProjection_vadd, map_mul]
    ring
  have havg : ∫ x, F x ∂μ = (𝔼 h : H, conj (φ h) * ψ h) * ∫ x, F x ∂μ := by
    rw [Finset.expect_mul]
    conv_lhs => rw [← expect_const (univ_nonempty (α := H)) (∫ x, F x ∂μ)]
    refine Finset.expect_congr rfl fun h _ => ?_
    rw [mul_comm (conj (φ h)) (ψ h)]
    exact hshift h
  rw [expect_conj_mul_addChar] at havg
  simp only [Ne.symm hψφ, ↓reduceIte, zero_mul] at havg
  exact havg

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem sum_isotypicProjection (g : X → ℂ) (x : X) :
    ∑ ψ : AddChar H ℂ, isotypicProjection H ψ g x = g x := by
  classical
  unfold isotypicProjection
  rw [← Finset.expect_sum_comm]
  simp_rw [← Finset.sum_mul, sum_conj_addChar, ite_mul, zero_mul]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ZeroMemClass.coe_zero, zero_vadd]
  have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem integral_vadd_mul_conj_eq_sum [IsFiniteMeasure μ] {g : X → ℂ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (h : H) :
    ∫ x, g ((h : Γ) +ᵥ x) * conj (g x) ∂μ =
      ∑ ψ : AddChar H ℂ, ψ h * ((∫ x, ‖isotypicProjection H ψ g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  classical
  have hPm : ∀ ψ : AddChar H ℂ, Measurable (isotypicProjection H ψ g) := fun ψ =>
    measurable_isotypicProjection H ψ hg
  have hPC : ∀ ψ : AddChar H ℂ, ∀ x, ‖isotypicProjection H ψ g x‖ ≤ C := fun ψ =>
    norm_isotypicProjection_le H ψ hC
  have hint : ∀ ψ φ : AddChar H ℂ, Integrable (fun x =>
      isotypicProjection H ψ g x * conj (isotypicProjection H φ g x)) μ := by
    intro ψ φ
    refine integrable_of_bound ((hPm ψ).mul (Complex.continuous_conj.measurable.comp (hPm φ)))
      (C := C * C) fun x => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hPC ψ x) (hPC φ x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  have e : ∀ x, g ((h : Γ) +ᵥ x) * conj (g x) = ∑ ψ : AddChar H ℂ, ∑ φ : AddChar H ℂ,
      ψ h * (isotypicProjection H ψ g x * conj (isotypicProjection H φ g x)) := by
    intro x
    rw [← sum_isotypicProjection H g ((h : Γ) +ᵥ x), ← sum_isotypicProjection H g x, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => ?_
    rw [isotypicProjection_vadd]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun ψ _ => integrable_finsetSum _ fun φ _ => (hint ψ φ).const_mul _]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [integral_finsetSum _ fun φ _ => (hint ψ φ).const_mul _]
  simp_rw [integral_const_mul]
  have z : ∀ φ : AddChar H ℂ, ψ h * ∫ x, isotypicProjection H ψ g x *
      conj (isotypicProjection H φ g x) ∂μ = if ψ = φ then ψ h *
        ((∫ x, ‖isotypicProjection H ψ g x‖ ^ 2 ∂μ : ℝ) : ℂ) else 0 := by
    intro φ
    split_ifs with hψφ
    · rw [← hψφ, ← integral_complex_ofReal]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Complex.mul_conj', Complex.ofReal_pow]
    · rw [integral_isotypicProjection_mul_conj_eq_zero H hψφ g g, mul_zero]
  simp_rw [z]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem integral_norm_sq_eq_sum [IsFiniteMeasure μ] {g : X → ℂ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, ‖g x‖ ^ 2 ∂μ = ∑ ψ : AddChar H ℂ, ∫ x, ‖isotypicProjection H ψ g x‖ ^ 2 ∂μ := by
  have e := integral_vadd_mul_conj_eq_sum (μ := μ) H hg hC 0
  simp only [ZeroMemClass.coe_zero, zero_vadd, AddChar.map_zero_eq_one, one_mul] at e
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at e
  exact_mod_cast e

theorem exists_le_integral_norm_sq_isotypicProjection [IsFiniteMeasure μ] {g : X → ℂ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∃ ψ : AddChar H ℂ, 𝔼 h : H, ‖∫ x, g ((h : Γ) +ᵥ x) * conj (g x) ∂μ‖ ^ 2 ≤
      (∫ x, ‖g x‖ ^ 2 ∂μ) * ∫ x, ‖isotypicProjection H ψ g x‖ ^ 2 ∂μ := by
  set w : AddChar H ℂ → ℝ := fun ψ => ∫ x, ‖isotypicProjection H ψ g x‖ ^ 2 ∂μ with hw
  have hw0 : ∀ ψ, 0 ≤ w ψ := fun ψ => integral_nonneg fun x => by positivity
  obtain ⟨ψ, -, hψ⟩ := Finset.exists_max_image univ w univ_nonempty
  refine ⟨ψ, ?_⟩
  simp_rw [integral_vadd_mul_conj_eq_sum H hg hC]
  rw [expect_norm_sq_sum_addChar, integral_norm_sq_eq_sum H hg hC, Finset.sum_mul]
  refine Finset.sum_le_sum fun φ _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (hψ φ (mem_univ _)) (hw0 φ)

end B0182
