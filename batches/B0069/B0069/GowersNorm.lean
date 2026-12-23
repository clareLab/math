module

public import B0056.Gowers.Cube

@[expose] public section

namespace B0069

open Finset B0056
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem le_gowersNorm_of_pow_le (s : ℕ) (g : G → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (h : η ^ 2 ^ s ≤ ‖gowersAvg s g‖) : η ≤ gowersNorm s g := by
  rw [gowersNorm_eq]
  have h2 : ((2 : ℝ) ^ s)⁻¹ = ((2 ^ s : ℕ) : ℝ)⁻¹ := by push_cast; rfl
  rw [h2]
  calc η = (η ^ 2 ^ s) ^ ((2 ^ s : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast hη (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)

theorem norm_gowersAvg_sq_le_succ (s : ℕ) (g : G → ℂ) :
    ‖gowersAvg s g‖ ^ 2 ≤ ‖gowersAvg (s + 1) g‖ := by
  rw [gowersAvg_succ_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
  have h1 : ‖gowersAvg s g‖ ≤ 𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun _ => g) x h‖ := by
    rw [gowersAvg, gowersInner, Finset.expect_comm]
    exact RCLike.norm_expect_le (K := ℝ)
  calc ‖gowersAvg s g‖ ^ 2 ≤ (𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun _ => g) x h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := sq_expect_le_expect_sq _

theorem le_gowersNorm_of_pow_le_of_le {s₀ s : ℕ} (hs : s₀ ≤ s) (g : G → ℂ) {η : ℝ}
    (hη : 0 ≤ η) (h : η ^ 2 ^ s₀ ≤ ‖gowersAvg s₀ g‖) : η ≤ gowersNorm s g := by
  refine le_gowersNorm_of_pow_le s g hη ?_
  induction s, hs using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    calc η ^ 2 ^ (t + 1) = (η ^ 2 ^ t) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ‖gowersAvg t g‖ ^ 2 := pow_le_pow_left₀ (pow_nonneg hη _) ih 2
      _ ≤ _ := norm_gowersAvg_sq_le_succ t g

end B0069
