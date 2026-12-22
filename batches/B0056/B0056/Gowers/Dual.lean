module

public import B0056.Gowers.CauchySchwarz

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

def dualFunction (s : ℕ) (F : (Fin s → Bool) → G → ℂ) (ω₀ : Fin s → Bool) (y : G) : ℂ :=
  𝔼 h : Fin s → G, ∏ ω ∈ univ.erase ω₀,
    conjPow #{i | ω i} (F ω (y - cubeSum ω₀ h + cubeSum ω h))

theorem gowersInner_eq_dualFunction (s : ℕ) (F : (Fin s → Bool) → G → ℂ)
    (ω₀ : Fin s → Bool) :
    gowersInner s F = 𝔼 y, conjPow #{i | ω₀ i} (F ω₀ y) * dualFunction s F ω₀ y := by
  simp only [gowersInner, cubeProduct, dualFunction, Finset.mul_expect]
  rw [Finset.expect_comm, Finset.expect_comm (s := (univ : Finset G))]
  refine Finset.expect_congr rfl fun h _ => ?_
  rw [← expect_sub_right _ (cubeSum ω₀ h)]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ ω₀), sub_add_cancel]

theorem dualFunction_update (s : ℕ) (F : (Fin s → Bool) → G → ℂ) (ω₀ : Fin s → Bool)
    (w : G → ℂ) : dualFunction s (Function.update F ω₀ w) ω₀ = dualFunction s F ω₀ := by
  funext y
  simp only [dualFunction]
  refine Finset.expect_congr rfl fun h _ => Finset.prod_congr rfl fun ω hω => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hω)]

theorem norm_dualFunction_le (s : ℕ) (F : (Fin s → Bool) → G → ℂ) (ω₀ : Fin s → Bool)
    (hF : ∀ ω, ω ≠ ω₀ → ∀ x, ‖F ω x‖ ≤ 1) (y : G) : ‖dualFunction s F ω₀ y‖ ≤ 1 :=
  norm_expect_le_one _ fun h => norm_prod_le_one _ _ fun ω hω => by
    rw [norm_conjPow]
    exact hF ω (ne_of_mem_erase hω) _

theorem norm_expect_mul_dualFunction_le (s : ℕ) (hs : 1 ≤ s) (F : (Fin s → Bool) → G → ℂ)
    (ω₀ : Fin s → Bool) (hF : ∀ ω, ω ≠ ω₀ → ∀ x, ‖F ω x‖ ≤ 1) (v : G → ℂ) :
    ‖𝔼 y, v y * dualFunction s F ω₀ y‖ ^ 2 ^ s ≤ ‖gowersAvg s v‖ := by
  have hupd : ∀ ω, ω ≠ ω₀ → ∀ x,
      ‖Function.update F ω₀ (fun y => conjPow #{i | ω₀ i} (v y)) ω x‖ ≤ 1 :=
    fun ω hω x => by
      rw [Function.update_of_ne hω]
      exact hF ω hω x
  have h1 : gowersInner s (Function.update F ω₀ (fun y => conjPow #{i | ω₀ i} (v y))) =
      𝔼 y, v y * dualFunction s F ω₀ y := by
    rw [gowersInner_eq_dualFunction s _ ω₀, dualFunction_update]
    simp only [Function.update_self, conjPow_conjPow]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have h2 := norm_gowersInner_pow_le t ω₀ _ hupd
  rw [h1, Function.update_self, norm_gowersAvg_conjPow] at h2
  exact h2

end

end B0056
