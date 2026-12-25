module

public import B0109.LOStar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0109

open Matrix B0059.Statements
open scoped Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

noncomputable def hadamardKraus (V V' : Matrix A A ℂ) : Fin 2 → Matrix A A ℂ :=
  ![(1 / 2 : ℂ) • (V + V'), (1 / 2 : ℂ) • (V + (-1 : ℂ) • V')]

def hadamardSign : Fin 2 → ℝ := ![1, -1]

noncomputable def hadamardTest (V V' : Matrix A A ℂ) (W W' : Matrix B B ℂ) : Op (A × B) :=
  fun X => ∑ i, ∑ j, ((hadamardSign i * hadamardSign j : ℝ) : ℂ) •
    ((hadamardKraus V V' i ⊗ₖ hadamardKraus W W' j) * X *
      (hadamardKraus V V' i ⊗ₖ hadamardKraus W W' j)ᴴ)

omit [DecidableEq A] [DecidableEq B] in
theorem hadamardTest_apply (V V' : Matrix A A ℂ) (W W' : Matrix B B ℂ)
    (X : Matrix (A × B) (A × B) ℂ) : hadamardTest V V' W W' X =
      (1 / 4 : ℂ) • ((V ⊗ₖ W) * X * (V' ⊗ₖ W')ᴴ + (V' ⊗ₖ W') * X * (V ⊗ₖ W)ᴴ +
        (V ⊗ₖ W') * X * (V' ⊗ₖ W)ᴴ + (V' ⊗ₖ W) * X * (V ⊗ₖ W')ᴴ) := by
  simp only [hadamardTest, hadamardKraus, hadamardSign, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_kronecker, kronecker_smul, add_kronecker, kronecker_add,
    conjTranspose_smul, conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, star_div₀, star_one, star_ofNat, star_neg]
  push_cast
  module

omit [DecidableEq A] [DecidableEq B] in
theorem hadamardTest_smul_apply (V V' : Matrix A A ℂ) (W W' : Matrix B B ℂ) (a b : ℂ)
    (X : Matrix (A × B) (A × B) ℂ) : hadamardTest V (a • V') W (b • W') X =
      (1 / 4 : ℂ) • (star (a * b) • ((V ⊗ₖ W) * X * (V' ⊗ₖ W')ᴴ) +
        (a * b) • ((V' ⊗ₖ W') * X * (V ⊗ₖ W)ᴴ) +
        (b * star a) • ((V ⊗ₖ W') * X * (V' ⊗ₖ W)ᴴ) +
        (a * star b) • ((V' ⊗ₖ W) * X * (V ⊗ₖ W')ᴴ)) := by
  rw [hadamardTest_apply]
  simp only [smul_kronecker, kronecker_smul, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, star_mul']
  module

omit [DecidableEq A] [DecidableEq B] in
theorem hadamardTest_sub (V V' : Matrix A A ℂ) (W W' : Matrix B B ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    hadamardTest V V' W W' X - hadamardTest V (-Complex.I • V') W (-Complex.I • W') X =
      (1 / 2 : ℂ) • ((V ⊗ₖ W) * X * (V' ⊗ₖ W')ᴴ + (V' ⊗ₖ W') * X * (V ⊗ₖ W)ᴴ) := by
  have h1 : -Complex.I * -Complex.I = -1 := by simp
  have h2 : -Complex.I * star (-Complex.I) = 1 := by simp
  rw [hadamardTest_apply V V' W W' X,
    hadamardTest_smul_apply V V' W W' (-Complex.I) (-Complex.I) X, h1, h2, star_neg, star_one]
  module

theorem hadamardKraus_complete (V V' : Matrix A A ℂ) (hV : Vᴴ * V = 1) (hV' : V'ᴴ * V' = 1) :
    ∑ i, (hadamardKraus V V' i)ᴴ * hadamardKraus V V' i = 1 := by
  simp only [hadamardKraus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    conjTranspose_smul, conjTranspose_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, star_div₀, star_one, star_ofNat, star_neg, hV, hV']
  module

theorem conjTranspose_mul_self_smul (V : Matrix A A ℂ) (hV : Vᴴ * V = 1) :
    (-Complex.I • V)ᴴ * (-Complex.I • V) = 1 := by
  have h : star (-Complex.I) * -Complex.I = 1 := by simp
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV, h, one_smul]

theorem isLOStar_hadamardTest (V V' : Matrix A A ℂ) (W W' : Matrix B B ℂ) (hV : Vᴴ * V = 1)
    (hV' : V'ᴴ * V' = 1) (hW : Wᴴ * W = 1) (hW' : W'ᴴ * W' = 1) :
    IsLOStar (hadamardTest V V' W W') :=
  isLOStar_of_fin (hadamardKraus V V') (hadamardKraus W W')
    (fun i j => hadamardSign i * hadamardSign j) (hadamardKraus_complete V V' hV hV')
    (hadamardKraus_complete W W' hW hW') (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hadamardSign])

end B0109
