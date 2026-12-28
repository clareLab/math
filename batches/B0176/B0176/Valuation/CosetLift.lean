module

public import B0176.Valuation.CoarsenedLift
public import B0176.Valuation.SimultaneousLift

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)} {D : AddSubgroup Γ}

theorem exists_lift_of_coset (hsurj : ∀ γ : Γ, ∃ x, v x = γ) {η : Γ} {j : Fin r}
    (hfrom : ∀ δ ∈ D, ∃ b ∈ leadingIdeal v P j, v b ≤ (↑(η - δ) : WithTop Γ))
    (hto : ∀ b ∈ leadingIdeal v P j, ∃ δ ∈ D, (↑(η - δ) : WithTop Γ) ≤ v b) :
    ∃ σ : Fin r → Series K X, ConstantsVanish j (coeffs σ) ∧ (σ j).coeff [] = 1 ∧
      ∀ a ∈ leadingIdeal v P j, (fun i => σ i * C a) ∈ integralPreimage v P := by
  obtain ⟨t, ht⟩ := hsurj η
  have ht0 := ne_zero_of_val_eq ht
  have h : ∀ δ ∈ D, ∃ u, CoefficientBound v δ (P *ᵥ u) ∧
      ConstantsVanish j (coeffs u) ∧ (u j).coeff [] = t := by
    intro δ hδ
    obtain ⟨b, ⟨y, hy, hy0, hyb⟩, hb⟩ := hfrom δ hδ
    have hb0 : b ≠ 0 := (v.ne_top_iff).mp (ne_of_lt (hb.trans_lt (WithTop.coe_lt_top _)))
    have hle : (δ : WithTop Γ) ≤ v (t * b⁻¹) := by
      apply (WithTop.add_le_add_iff_right ((v.ne_top_iff).mpr hb0)).mp
      rw [← v.map_mul, inv_mul_cancel_right₀ hb0, ht]
      calc (δ : WithTop Γ) + v b ≤ ↑δ + ↑(η - δ) := add_le_add le_rfl hb
        _ = ↑η := by rw [← WithTop.coe_add, add_comm, sub_add_cancel]
    refine ⟨fun i => y i * C (t * b⁻¹), fun i w => ?_, fun i hi => ?_, ?_⟩
    · rw [mulVec_mul_C, coeff_mul_C, v.map_mul]
      exact hle.trans (le_add_of_nonneg_left (hy i w))
    · change (y i * C (t * b⁻¹)).coeff [] = 0
      rw [coeff_mul_C, show (y i).coeff [] = 0 from hy0 i hi, zero_mul]
    · rw [coeff_mul_C, hyb, mul_comm b, inv_mul_cancel_right₀ hb0]
  have hall : ∃ u, (∀ δ ∈ D, CoefficientBound v δ (P *ᵥ u)) ∧ ConstantsVanish j (coeffs u) ∧
      (u j).coeff [] = t := by
    by_cases hd : ∃ d ∈ D, 0 < d
    · obtain ⟨d, hd, hd0⟩ := hd
      exact exists_coarsened_lift hd hd0 h
    · obtain ⟨u, hu, hu0, hut⟩ := h 0 D.zero_mem
      exact ⟨u, fun δ hδ => hu.mono (le_of_not_gt fun h' => hd ⟨δ, hδ, h'⟩), hu0, hut⟩
  obtain ⟨u, hu, hu0, hut⟩ := hall
  refine ⟨fun i => u i * C t⁻¹, fun i hi => ?_, ?_, fun a ha i w => ?_⟩
  · change (u i * C t⁻¹).coeff [] = 0
    rw [coeff_mul_C, show (u i).coeff [] = 0 from hu0 i hi, zero_mul]
  · rw [coeff_mul_C, hut, mul_inv_cancel₀ ht0]
  · obtain ⟨δ, hδ, hle⟩ := hto a ha
    rw [mulVec_mul_C, mulVec_mul_C, coeff_mul_C, coeff_mul_C, mul_right_comm,
      mul_inv_mem_integer_iff ht0, v.map_mul, ht]
    calc (η : WithTop Γ) = ↑δ + ↑(η - δ) := by
          rw [← WithTop.coe_add, add_comm, sub_add_cancel]
      _ ≤ _ := add_le_add (hu δ hδ i w) hle

end B0176.Series
