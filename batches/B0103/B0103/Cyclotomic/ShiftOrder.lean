module

public import B0103.Cyclotomic.Remainder

@[expose] public section

namespace B0103

open Polynomial Finset

variable {p : ℕ}

theorem shiftMap_X_pow_mul (m lam : ℕ) (V : ℤ[X]) :
    shiftMap p m (X ^ lam * V) =
      X ^ lam * (binomialQuotient (p ^ m) ^ lam * shiftMap p m V) := by
  have hT : (X + 1 : ℤ[X]) ^ p ^ m - 1 = X * binomialQuotient (p ^ m) :=
    (X_mul_binomialQuotient _).symm
  rw [shiftMap, shiftMap, mul_comp, X_pow_comp, hT]
  ring

theorem X_pow_dvd_shiftMap (m : ℕ) {lam : ℕ} {V : ℤ[X]} (hV : X ^ lam ∣ V) :
    X ^ lam ∣ shiftMap p m V := by
  obtain ⟨W, rfl⟩ := hV
  rw [shiftMap_X_pow_mul]
  exact dvd_mul_right _ _

theorem coeff_shiftMap (m : ℕ) {lam : ℕ} {V : ℤ[X]} (hV : X ^ lam ∣ V) :
    (shiftMap p m V).coeff lam = (p : ℤ) ^ (m * lam) * V.coeff lam := by
  obtain ⟨W, rfl⟩ := hV
  have h1 := coeff_X_pow_mul (binomialQuotient (p ^ m) ^ lam * shiftMap p m W) lam 0
  have h2 := coeff_X_pow_mul W lam 0
  rw [zero_add] at h1 h2
  rw [shiftMap_X_pow_mul, h1, h2, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_mul,
    eval_pow, eval_zero_binomialQuotient, eval_zero_shiftMap, Nat.cast_pow, ← pow_mul]

end B0103
