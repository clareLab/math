module

public import B0182.HostKra.Correlation
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

section Representative

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem exists_measurable_bound_ae_eq {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ∃ (g : X → ℂ) (C : ℝ), Measurable g ∧ (∀ x, ‖g x‖ ≤ C) ∧ f =ᵐ[μ] g := by
  set C : ℝ := (eLpNorm f ⊤ μ).toReal with hCdef
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := f)] with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
    rw [hCdef, ← toReal_eNorm]
    exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx
  set g₀ : X → ℂ := hf.aestronglyMeasurable.mk f with hg₀
  have hg₀m : Measurable g₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine ⟨fun x => if ‖g₀ x‖ ≤ C then g₀ x else 0, C,
    Measurable.ite (measurableSet_le hg₀m.norm measurable_const) hg₀m measurable_const,
    fun x => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · simpa using hC0
  · filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, hbound] with x h1 h2
    show f x = if ‖g₀ x‖ ≤ C then g₀ x else 0
    have e : g₀ x = f x := h1.symm
    simp only [e, h2, ↓reduceIte]

end Representative

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

theorem cubeAverage_congr_ae (H : AddSubgroup Γ) [Fintype H] (s : ℕ) {f g : X → ℂ}
    (hfg : f =ᵐ[μ] g) : Statements.cubeAverage μ H s f = Statements.cubeAverage μ H s g := by
  unfold Statements.cubeAverage
  congr 1
  refine Finset.expect_congr rfl fun h _ => integral_congr_ae ?_
  have hall : ∀ᵐ x ∂μ, ∀ ω : Fin s → Bool,
      f ((∑ i, if ω i then (h i : Γ) else 0) +ᵥ x) =
        g ((∑ i, if ω i then (h i : Γ) else 0) +ᵥ x) :=
    ae_all_iff.2 fun ω => (measurePreserving_vadd _ μ).quasiMeasurePreserving.ae hfg
  filter_upwards [hall] with x hx
  exact Finset.prod_congr rfl fun ω _ => by rw [hx ω]

theorem ghkPow_congr_ae (s : ℕ) {f g : X → ℂ} (hfg : f =ᵐ[μ] g) :
    Statements.ghkPow (Γ := Γ) μ s f = Statements.ghkPow (Γ := Γ) μ s g := by
  unfold Statements.ghkPow
  refine iInf_congr fun H => ?_
  exact @cubeAverage_congr_ae Γ X _ _ _ _ μ _ H.1 (@Fintype.ofFinite _ H.2) s f g hfg

theorem integral_mul_conj_toCircle_eq_zero [IsProbabilityMeasure μ] {k : ℕ} {f : X → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (h0 : Statements.ghkPow (Γ := Γ) μ (k + 1) f = 0) {P : X → UnitAddCircle}
    (hP : Statements.IsPolynomial Γ μ k P) :
    ∫ x, f x * conj (AddCircle.toCircle (P x) : ℂ) ∂μ = 0 := by
  have hne : Nonempty {H : AddSubgroup Γ // Finite H} := ⟨⟨⊥, inferInstance⟩⟩
  have hle : ‖∫ x, f x * conj (AddCircle.toCircle (P x) : ℂ) ∂μ‖ ^ 2 ^ (k + 1) ≤
      Statements.ghkPow (Γ := Γ) μ (k + 1) f := by
    unfold Statements.ghkPow
    refine le_ciInf fun H => ?_
    let _ : Fintype H.1 := @Fintype.ofFinite _ H.2
    exact norm_integral_mul_conj_pow_le_cubeAverage H.1 hf hC hP
  rw [h0] at hle
  have : ‖∫ x, f x * conj (AddCircle.toCircle (P x) : ℂ) ∂μ‖ ^ 2 ^ (k + 1) = 0 :=
    le_antisymm hle (by positivity)
  exact norm_eq_zero.1 (pow_eq_zero_iff (by positivity) |>.1 this)

omit [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem ae_eq_zero_of_isAbramov [IsProbabilityMeasure μ] {k : ℕ}
    (hA : Statements.IsAbramov Γ μ k) {f : X → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C)
    (horth : ∀ P : X → UnitAddCircle, Statements.IsPolynomial Γ μ k P →
      ∫ x, f x * conj (AddCircle.toCircle (P x) : ℂ) ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  wlog hC0 : 0 ≤ C generalizing C
  · exact this (C := max C 0) (fun x => (hC x).trans (le_max_left C 0)) (le_max_right C 0)
  have hf2 : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    integrable_of_bound (hf.norm.pow_const 2) (C := C ^ 2) fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have key : ∀ ε : ℝ, 0 < ε → ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C * ε := by
    intro ε hε
    obtain ⟨n, c, P, hP, hS⟩ := hA f hf2 ε hε
    set S : X → ℂ := fun x => ∑ i, c i * (AddCircle.toCircle (P i x) : ℂ) with hSdef
    have hPm : ∀ i, Measurable fun x => (AddCircle.toCircle (P i x) : ℂ) := fun i =>
      measurable_toCircle_comp (hP i).1
    have hSm : Measurable S := Finset.measurable_sum _ fun i _ => measurable_const.mul (hPm i)
    have hi : ∀ i, Integrable (fun x => f x * conj (c i * (AddCircle.toCircle (P i x) : ℂ))) μ :=
      fun i => integrable_of_bound (hf.mul (Complex.continuous_conj.measurable.comp
        (measurable_const.mul (hPm i)))) (C := C * ‖c i‖) fun x => by
          rw [norm_mul, Complex.norm_conj, norm_mul, B0057.norm_toCircle,
            mul_one]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    have horthS : ∫ x, f x * conj (S x) ∂μ = 0 := by
      have e : ∀ x, f x * conj (S x) =
          ∑ i, f x * conj (c i * (AddCircle.toCircle (P i x) : ℂ)) := by
        intro x
        rw [hSdef, map_sum, mul_sum]
      simp_rw [e]
      rw [integral_finsetSum _ fun i _ => hi i]
      refine Finset.sum_eq_zero fun i _ => ?_
      have e' : ∀ x, f x * conj (c i * (AddCircle.toCircle (P i x) : ℂ)) =
          conj (c i) * (f x * conj (AddCircle.toCircle (P i x) : ℂ)) := by
        intro x
        rw [map_mul]
        ring
      simp_rw [e']
      rw [integral_const_mul, horth (P i) (hP i), mul_zero]
    have hSC : ∀ x, ‖S x‖ ≤ ∑ i, ‖c i‖ := by
      intro x
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, B0057.norm_toCircle, mul_one]
    have hdm : Measurable fun x => f x - S x := hf.sub hSm
    have hdC : ∀ x, ‖f x - S x‖ ≤ C + ∑ i, ‖c i‖ := fun x =>
      (norm_sub_le _ _).trans (add_le_add (hC x) (hSC x))
    have hdi : Integrable (fun x => f x * conj (f x - S x)) μ :=
      integrable_of_bound (hf.mul (Complex.continuous_conj.measurable.comp hdm))
        (C := C * (C + ∑ i, ‖c i‖)) fun x => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hC x) (hdC x) (norm_nonneg _) hC0
    have hSi : Integrable (fun x => f x * conj (S x)) μ :=
      integrable_of_bound (hf.mul (Complex.continuous_conj.measurable.comp hSm))
        (C := C * ∑ i, ‖c i‖) fun x => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hC x) (hSC x) (norm_nonneg _) hC0
    have hdn : Integrable (fun x => ‖f x - S x‖) μ :=
      integrable_of_bound hdm.norm fun x => by rw [norm_norm]; exact hdC x
    have e1 : ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ x, f x * conj (f x - S x) ∂μ := by
      rw [← integral_complex_ofReal]
      have e : ∀ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) = f x * conj (f x - S x) + f x * conj (S x) := by
        intro x
        rw [map_sub, mul_sub, sub_add_cancel, Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [e]
      rw [integral_add hdi hSi, horthS, add_zero]
    have e2 : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖∫ x, f x * conj (f x - S x) ∂μ‖ := by
      rw [← e1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun x => by positivity)]
    have e3 : ‖∫ x, f x * conj (f x - S x) ∂μ‖ ≤ ∫ x, C * ‖f x - S x‖ ∂μ :=
      (norm_integral_le_integral_norm _).trans (integral_mono hdi.norm (hdn.const_mul C)
        fun x => by
          simp only [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
    have e4 : ∫ x, ‖f x - S x‖ ∂μ ≤ ε := by
      rw [integral_norm_eq_lintegral_eNorm hdm.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm]
      have h12 : eLpNorm (fun x => f x - S x) 1 μ ≤ eLpNorm (fun x => f x - S x) 2 μ :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      exact ENNReal.toReal_le_of_le_ofReal hε.le (h12.trans_lt hS).le
      exact hdm.aestronglyMeasurable
    rw [e2]
    refine e3.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left e4 hC0
  have hle : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hC1 : 0 < C + 1 := by linarith
    refine (key (ε / (C + 1)) (by positivity)).trans ?_
    calc C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 0 + ε := by field_simp; ring
  have hz : ∫ x, ‖f x‖ ^ 2 ∂μ = 0 :=
    le_antisymm hle (integral_nonneg fun x => by positivity)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hsq).1 hz
  filter_upwards [hae] with x hx
  simpa using hx

theorem isOfOrderAtMost_of_isAbramov [IsProbabilityMeasure μ] {k : ℕ}
    (hA : Statements.IsAbramov Γ μ k) : Statements.IsOfOrderAtMost Γ μ k := by
  intro f hf h0
  obtain ⟨g, C, hg, hC, hfg⟩ := exists_measurable_bound_ae_eq hf
  rw [ghkPow_congr_ae (k + 1) hfg] at h0
  have hg0 := ae_eq_zero_of_isAbramov hA hg hC fun P hP =>
    integral_mul_conj_toCircle_eq_zero hg hC h0 hP
  exact hfg.trans hg0

end B0182
