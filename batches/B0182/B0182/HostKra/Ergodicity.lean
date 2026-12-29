module

public import B0182.HostKra.Seminorm

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}

theorem integral_indicator_one_complex {A : Set X} (hA : MeasurableSet A) :
    ∫ x, A.indicator (1 : X → ℂ) x ∂μ = (μ.real A : ℂ) := by
  rw [integral_indicator hA]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Complex.real_smul, mul_one]

theorem cubeProduct_indicator_ae {A : Set X} (hA : ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' A =ᵐ[μ] A) {s : ℕ}
    (h : Fin s → Γ) : cubeProduct (A.indicator (1 : X → ℂ)) h =ᵐ[μ] A.indicator 1 := by
  have hall : ∀ᵐ x ∂μ, ∀ ω : Fin s → Bool,
      A.indicator (1 : X → ℂ) ((∑ i, if ω i then h i else 0) +ᵥ x) = A.indicator 1 x := by
    rw [ae_all_iff]
    intro ω
    filter_upwards [hA (∑ i, if ω i then h i else 0)] with x hx
    have hx' : (∑ i, if ω i then h i else 0) +ᵥ x ∈ A ↔ x ∈ A := hx
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem (hx'.2 hxA), Set.indicator_of_mem hxA]
      rfl
    · rw [Set.indicator_of_notMem (mt hx'.1 hxA), Set.indicator_of_notMem hxA]
  filter_upwards [hall] with x hx
  unfold cubeProduct
  simp only [hx]
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA, Pi.one_apply]
    exact prod_eq_one fun ω _ => Function.iterate_fixed (map_one _) _
  · rw [Set.indicator_of_notMem hxA]
    exact prod_eq_zero (mem_univ fun _ => false) (Function.iterate_fixed (map_zero _) _)

theorem cubeAverage_indicator {A : Set X} (hAm : MeasurableSet A)
    (hA : ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' A =ᵐ[μ] A) (H : AddSubgroup Γ) [Fintype H] (s : ℕ) :
    Statements.cubeAverage μ H s (A.indicator 1) = μ.real A := by
  show (𝔼 h : Fin s → H, ∫ x, cubeProduct (A.indicator (1 : X → ℂ))
    (fun i => (h i : Γ)) x ∂μ).re = _
  have e : ∀ h : Fin s → H,
      ∫ x, cubeProduct (A.indicator (1 : X → ℂ)) (fun i => (h i : Γ)) x ∂μ = (μ.real A : ℂ) :=
    fun h => by rw [integral_congr_ae (cubeProduct_indicator_ae hA _),
      integral_indicator_one_complex hAm]
  simp only [e, Fintype.expect_const, Complex.ofReal_re]

theorem ghkPow_indicator {A : Set X} (hAm : MeasurableSet A)
    (hA : ∀ γ : Γ, (γ +ᵥ ·) ⁻¹' A =ᵐ[μ] A) (s : ℕ) :
    Statements.ghkPow (Γ := Γ) μ s (A.indicator 1) = μ.real A := by
  have : Nonempty {H : AddSubgroup Γ // Finite H} := ⟨⟨⊥, inferInstance⟩⟩
  unfold Statements.ghkPow
  refine (iInf_congr (g := fun _ => μ.real A) fun H => ?_).trans ciInf_const
  let : Fintype H.1 := @Fintype.ofFinite _ H.2
  exact cubeAverage_indicator hAm hA H.1 s

theorem isErgodicAction_of_ghkPow_one [IsProbabilityMeasure μ]
    (h : ∀ A : Set X, MeasurableSet A →
      Statements.ghkPow (Γ := Γ) μ 1 (A.indicator 1) = ‖∫ x, A.indicator (1 : X → ℂ) x ∂μ‖ ^ 2) :
    Statements.IsErgodicAction Γ μ := by
  intro A hAm hA
  have h1 := h A hAm
  rw [ghkPow_indicator hAm hA, integral_indicator_one_complex hAm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at h1
  have hr : μ.real A * (μ.real A - 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 hr with h0 | h0
  · exact Or.inl ((measureReal_eq_zero_iff).1 h0)
  · right
    have hA1 : μ A = 1 := (ENNReal.toReal_eq_one_iff _).1 (by linarith : μ.real A = 1)
    rw [prob_compl_eq_one_sub hAm, hA1, tsub_self]

end B0182
