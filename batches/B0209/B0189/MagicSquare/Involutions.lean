module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0189

variable {R : Type} [Ring R]

theorem magicSquare_commutation {A B C D E F G H I J : R}
    (hC : C = A * B) (hF : F = D * E) (hG : G = D * A) (hH : H = E * B)
    (hI : G * H = I) (hJ : F * C = J * I) (hJD : J * D = D * J)
    (hJJ : J * J = 1) (hDD : D * D = 1) (hBB : B * B = 1) :
    A * E = J * (E * A) := by
  have h : G * H = J * (F * C) := by rw [hJ, ← mul_assoc, hJJ, one_mul, hI]
  rw [hG, hH, hF, hC] at h
  have he : D * (A * E) * B = D * (J * (E * A)) * B := by
    calc D * (A * E) * B = D * A * (E * B) := by simp only [mul_assoc]
      _ = J * (D * E * (A * B)) := h
      _ = D * (J * (E * A)) * B := by
        simp only [← mul_assoc, hJD]
  have h1 := congrArg (fun x => D * x) he
  simp only [← mul_assoc D (D * (A * E)), ← mul_assoc D (D * (J * (E * A))),
    ← mul_assoc D D, hDD, one_mul] at h1
  have h2 := congrArg (fun x => x * B) h1
  simpa only [mul_assoc, hBB, mul_one] using h2

theorem conjugate_involution {A E J : R}
    (h : A * E = J * (E * A)) (hEE : E * E = 1) (hJJ : J * J = 1) :
    E * A * E = J * A := by
  calc E * A * E = J * (J * (E * A)) * E := by rw [← mul_assoc, hJJ, one_mul]
    _ = J * A := by rw [← h, mul_assoc J, mul_assoc A, hEE, mul_one]

theorem mul_complement_involution {P Q : R} (hQ : Q * Q = Q) (hPQ : P * Q = 0) :
    (1 - 2 * (P + Q)) * (1 - 2 * Q) = 1 - 2 * P := by
  simp only [two_mul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hQ, hPQ]
  abel

theorem conjugate_idempotent [Algebra ℂ R] {P Q E : R}
    (hQ : Q * Q = Q) (hPQ : P * Q = 0) (hEE : E * E = 1)
    (h : E * (1 - 2 * Q) * E = (1 - 2 * (P + Q)) * (1 - 2 * Q)) :
    E * Q * E = P := by
  rw [mul_complement_involution hQ hPQ, two_mul, mul_sub, mul_one, sub_mul, hEE,
    mul_add, add_mul, two_mul, sub_right_inj] at h
  have he : (2 : ℂ) • (E * Q * E) = (2 : ℂ) • P := by simpa only [two_smul] using h
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have he' := congrArg (fun x => (2 : ℂ)⁻¹ • x) he
  simpa only [inv_smul_smul₀ h2] using he'

theorem magicSquare_interchange [Algebra ℂ R] {P Q B D E : R}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hDD : D * D = 1) (hEE : E * E = 1) (hBB : B * B = 1)
    (hD : (P + Q) * D = D * (P + Q))
    (h : D * E * ((1 - 2 * Q) * B) =
      (1 - 2 * (P + Q)) * (D * (1 - 2 * Q) * (E * B))) :
    E * Q * E = P ∧ E * P * E = Q := by
  have hJJ : (1 - 2 * (P + Q)) * (1 - 2 * (P + Q)) = 1 := by
    have hL : (P + Q) * (P + Q) = P + Q := by
      rw [mul_add, add_mul, add_mul, hP, hQ, hPQ, hQP, zero_add, add_zero]
    rw [two_mul, sub_mul, one_mul, mul_sub, mul_one, add_mul, mul_add, hL]
    abel
  have hJD : (1 - 2 * (P + Q)) * D = D * (1 - 2 * (P + Q)) := by
    rw [two_mul, sub_mul, one_mul, mul_sub, mul_one, add_mul, mul_add, hD]
  have hc := magicSquare_commutation rfl rfl rfl rfl rfl h hJD hJJ hDD hBB
  have he := conjugate_idempotent hQ hPQ hEE (conjugate_involution hc hEE hJJ)
  refine ⟨he, ?_⟩
  rw [← he, ← mul_assoc E (E * Q), ← mul_assoc E E, hEE, one_mul, mul_assoc, hEE, mul_one]

end B0189
