module

public import B0198.Arithmetic.DegreeBound

public section

namespace B0198.Arithmetic

open NumberField Module Finset Units.dirichletUnitTheorem
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem weightedSum_sharp (χ : RayCharacter K) {Y : ℝ} (hy : 0 < Y) :
    weightedSum χ sharpWeight Y = ∑ I ∈ idealsUpTo K Y, χ.value I.val := by
  rw [weightedSum_cutoff χ one_pos hy (fun x hx => by simp [sharpWeight, hx.not_ge]), one_mul]
  refine sum_congr rfl fun I hI => ?_
  have h := (mem_idealsUpTo hy.le I).mp hI
  simp [sharpWeight, div_pos (idealNorm_pos I) hy, (div_le_one hy).mpr h]

universe u

theorem sharpRaySum_degree (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
      ‖∑ I ∈ idealsUpTo K Y, χ.value I.val‖ ≤
        C * discriminantModulus χ.modulus ^ 2 * Y ^ (1 - 1 / (n : ℝ)) := by
  have hh : ∀ x, ‖sharpWeight x‖ ≤ 1 := by intro x; unfold sharpWeight; split <;> simp
  have he (K : Type u) [Field K] [NumberField K] (_ : finrank ℚ K = n) :
      ∃ (B : logSpace K → ℝ) (z : ℂ) (C : ℝ), 0 < C ∧ SignedEstimate B sharpWeight z 1 C := by
    obtain ⟨B, z, C, _, hc, h⟩ := sharp_signed_estimate K
    exact ⟨B, z, C, hc, h⟩
  obtain ⟨C, hc, h⟩ := weightedSum_degree 1 n (le_refl 1) (by simp [sharpWeight])
    (fun x hx => by simp [sharpWeight, hx.not_ge]) one_pos hh he
  refine ⟨C, hc, fun K _ _ hk χ hn Y hy => ?_⟩
  have hu := h K hk χ hn Y hy
  rwa [weightedSum_sharp χ (one_pos.trans_le hy), Nat.cast_one] at hu

theorem sharpRaySum : Statements.SharpRaySum := by
  intro n
  obtain ⟨C, hc, h⟩ := sharpRaySum_degree n
  refine ⟨C, hc, fun K _ _ hk χ hn Y hy => ?_⟩
  refine (h K hk χ hn Y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ hc.le) (by positivity))
  exact pow_le_pow_right₀ (discriminantModulus_one χ.modulus)
    (show 2 ≤ 10 * (n + 1) by omega)

end B0198.Arithmetic
