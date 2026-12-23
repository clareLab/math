module

public import B0077.Statements.Main
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace B0077

noncomputable def gaussHermiteNode : Fin 5 → ℝ :=
  ![0, Real.sqrt (5 - Real.sqrt 10), -Real.sqrt (5 - Real.sqrt 10), Real.sqrt (5 + Real.sqrt 10),
    -Real.sqrt (5 + Real.sqrt 10)]

noncomputable def gaussHermiteWeight : Fin 5 → ℝ :=
  ![8 / 15, (7 + 2 * Real.sqrt 10) / 60, (7 + 2 * Real.sqrt 10) / 60,
    (7 - 2 * Real.sqrt 10) / 60, (7 - 2 * Real.sqrt 10) / 60]

theorem sqrt_ten_lt : Real.sqrt 10 < 7 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem gaussHermiteWeight_nonneg (i : Fin 5) : 0 ≤ gaussHermiteWeight i := by
  have h := sqrt_ten_lt
  have h0 := Real.sqrt_nonneg 10
  fin_cases i <;> simp [gaussHermiteWeight] <;> linarith

theorem sum_gaussHermiteWeight_mul_pow_of_odd {k : ℕ} (hk : Odd k) :
    ∑ i, gaussHermiteWeight i * gaussHermiteNode i ^ k = 0 := by
  rw [Fin.sum_univ_five]
  simp only [gaussHermiteNode, gaussHermiteWeight]
  generalize Real.sqrt (5 - Real.sqrt 10) = u
  generalize Real.sqrt (5 + Real.sqrt 10) = v
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  rw [Odd.neg_pow hk, Odd.neg_pow hk, zero_pow hk.pos.ne']
  ring

theorem sum_gaussHermiteWeight_mul_pow_two_mul {j : ℕ} (hj : j ≤ 4) :
    ∑ i, gaussHermiteWeight i * gaussHermiteNode i ^ (2 * j) =
      ((2 * j - 1).doubleFactorial : ℝ) := by
  have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hlt := sqrt_ten_lt
  have hu : Real.sqrt (5 - Real.sqrt 10) ^ 2 = 5 - Real.sqrt 10 :=
    Real.sq_sqrt (by linarith)
  have hv : Real.sqrt (5 + Real.sqrt 10) ^ 2 = 5 + Real.sqrt 10 :=
    Real.sq_sqrt (by linarith [Real.sqrt_nonneg 10])
  rw [Fin.sum_univ_five]
  simp only [gaussHermiteNode, gaussHermiteWeight]
  generalize Real.sqrt (5 - Real.sqrt 10) = u at hu ⊢
  generalize Real.sqrt (5 + Real.sqrt 10) = v at hv ⊢
  generalize Real.sqrt 10 = s at hs hu hv ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  interval_cases j
  · have e : ((2 * 0 - 1).doubleFactorial : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
    rw [e]
    simp only [mul_zero, pow_zero, mul_one]
    ring
  · have e : ((2 * 1 - 1).doubleFactorial : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
    rw [e]
    linear_combination ((7 + 2 * s) / 30) * hu + ((7 - 2 * s) / 30) * hv + (-4 / 30) * hs
  · have e : ((2 * 2 - 1).doubleFactorial : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    rw [e]
    linear_combination ((7 + 2 * s) / 30 * (u ^ 2 + 5 - s)) * hu +
      ((7 - 2 * s) / 30 * (v ^ 2 + 5 + s)) * hv + (-26 / 30) * hs
  · have e : ((2 * 3 - 1).doubleFactorial : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
    rw [e]
    linear_combination ((7 + 2 * s) / 30 * (u ^ 4 + u ^ 2 * (5 - s) + (5 - s) ^ 2)) * hu +
      ((7 - 2 * s) / 30 * (v ^ 4 + v ^ 2 * (5 + s) + (5 + s) ^ 2)) * hv +
      ((-4 * s ^ 2 - 130) / 30) * hs
  · have e : ((2 * 4 - 1).doubleFactorial : ℝ) = 105 := by norm_num [Nat.doubleFactorial]
    rw [e]
    linear_combination ((7 + 2 * s) / 30 * (u ^ 6 + u ^ 4 * (5 - s) + u ^ 2 * (5 - s) ^ 2 +
      (5 - s) ^ 3)) * hu + ((7 - 2 * s) / 30 * (v ^ 6 + v ^ 4 * (5 + s) + v ^ 2 * (5 + s) ^ 2 +
      (5 + s) ^ 3)) * hv + ((-66 * s ^ 2 - 560) / 30) * hs

end B0077
