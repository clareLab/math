module

public import B0198.Arithmetic.IdealLattice

@[expose] public section

namespace B0198.Arithmetic.RayCharacter

variable {K : Type*} [Field K] [NumberField K]

noncomputable def product (χ ψ : RayCharacter K) : RayCharacter K where
  modulus := χ.modulus * ψ.modulus
  value := χ.value * ψ.value
  norm_eq := by
    intro I h
    change IsCoprime I.val (χ.modulus.val * ψ.modulus.val) at h
    change ‖χ.value I.val * ψ.value I.val‖ = 1
    rw [norm_mul, χ.norm_eq I h.of_mul_right_left, ψ.norm_eq I h.of_mul_right_right, one_mul]
  vanishes := by
    intro I h
    change χ.value I.val * ψ.value I.val = 0
    by_cases hχ : IsCoprime I.val χ.modulus.val
    · rw [ψ.vanishes I (fun hψ => h (hχ.mul_right hψ)), mul_zero]
    · rw [χ.vanishes I hχ, zero_mul]
  principal := by
    intro x hx hm hs
    change χ.value (Ideal.span {x}) * ψ.value (Ideal.span {x}) = 1
    rw [χ.principal x hx (Ideal.mul_le_left hm) hs,
      ψ.principal x hx (Ideal.mul_le_right hm) hs, one_mul]

theorem product_quadratic {χ ψ : RayCharacter K} (hχ : χ.Quadratic) (hψ : ψ.Quadratic) :
    (χ.product ψ).Quadratic := by
  intro I h
  change IsCoprime I.val (χ.modulus.val * ψ.modulus.val) at h
  change (χ.value I.val * ψ.value I.val) ^ 2 = 1
  rw [mul_pow, hχ I h.of_mul_right_left, hψ I h.of_mul_right_right, one_mul]

theorem product_nonprincipal {χ ψ : RayCharacter K} (h : χ.Distinct ψ) (hψ : ψ.Quadratic) :
    (χ.product ψ).Nonprincipal := by
  obtain ⟨I, hi, hj, he⟩ := h
  refine ⟨I, hi.mul_right hj, fun hprod => he ?_⟩
  change χ.value I.val * ψ.value I.val = 1 at hprod
  calc
    _ = χ.value I.val * ψ.value I.val ^ 2 := by rw [hψ I hj, mul_one]
    _ = _ := by rw [sq, ← mul_assoc, hprod, one_mul]

theorem value_cases {χ : RayCharacter K} (hχ : χ.Quadratic) (I : IntegralIdeal K) :
    χ.value I.val = 0 ∨ χ.value I.val = 1 ∨ χ.value I.val = -1 := by
  by_cases h : IsCoprime I.val χ.modulus.val
  · exact Or.inr (sq_eq_one_iff.mp (hχ I h))
  · exact Or.inl (χ.vanishes I h)

theorem product_value {χ ψ : RayCharacter K} (hψ : ψ.Quadratic) (I : IntegralIdeal K) :
    (χ.product ψ).value I.val = χ.value I.val * star (ψ.value I.val) := by
  change χ.value I.val * ψ.value I.val = _
  rcases value_cases hψ I with h | h | h <;> simp [h]

theorem product_modulus_le {χ ψ : RayCharacter K} {A C : ℝ} (hA : 0 < A)
    (hi : idealNorm χ.modulus ≤ A ^ C) (hj : idealNorm ψ.modulus ≤ A ^ C) :
    idealNorm (χ.product ψ).modulus ≤ A ^ (2 * C) := by
  change idealNorm (χ.modulus * ψ.modulus) ≤ _
  rw [idealNorm_mul, two_mul, Real.rpow_add hA]
  exact mul_le_mul hi hj (idealNorm_pos _).le ((idealNorm_pos _).le.trans hi)

end B0198.Arithmetic.RayCharacter
