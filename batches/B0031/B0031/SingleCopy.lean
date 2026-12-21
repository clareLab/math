module

public import B0031.Data
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0031

open Statements Complex Matrix

noncomputable section

private theorem sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem sqrt_six_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt_two : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

private theorem inv_sqrt_three : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  norm_num

private theorem sq_sqrt_two_cplx : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast sq_sqrt_two

private theorem inv_sqrt_two_cplx : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

private theorem i_div_sqrt_two :
    I / (2 * ((Real.sqrt 2 : ℝ) : ℂ)) = I * ((Real.sqrt 2 : ℝ) : ℂ) / 4 := by
  rw [div_eq_mul_inv, mul_inv, inv_sqrt_two_cplx]
  ring

private theorem re_ofReal_add_I_mul (a b : ℝ) : ((a : ℂ) + I * (b : ℂ)).re = a := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]

private theorem im_ofReal_add_I_mul (a b : ℝ) : ((a : ℂ) + I * (b : ℂ)).im = b := by
  rw [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]

private theorem cubeRoot_eq :
    cubeRoot = ((-1 / 2 : ℝ) : ℂ) + I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  have hre : cubeRoot.re = -1 / 2 := rfl
  have him : cubeRoot.im = Real.sqrt 3 / 2 := rfl
  apply Complex.ext
  · rw [re_ofReal_add_I_mul, hre]
  · rw [im_ofReal_add_I_mul, him]

private theorem cubeRoot_sq :
    cubeRoot ^ 2 = ((-1 / 2 : ℝ) : ℂ) + I * ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast sq_sqrt_three
  rw [cubeRoot_eq]
  push_cast
  linear_combination (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq + (-1 / 4 : ℂ) * h3

private theorem neg_half_div_sqrt_six : (-1 / 2 : ℝ) / Real.sqrt 6 = -1 / (2 * Real.sqrt 6) := by
  rw [div_div]

private theorem sqrt_three_half_div_sqrt_six :
    Real.sqrt 3 / 2 / Real.sqrt 6 = 1 / (2 * Real.sqrt 2) := by
  simp only [sqrt_six_eq, div_eq_mul_inv, mul_inv, inv_sqrt_two, inv_sqrt_three]
  linear_combination (Real.sqrt 2 / 12) * sq_sqrt_three

private theorem neg_sqrt_three_half_div_sqrt_six :
    -(Real.sqrt 3 / 2) / Real.sqrt 6 = -1 / (2 * Real.sqrt 2) := by
  rw [neg_div, sqrt_three_half_div_sqrt_six, neg_div]

private theorem cubeRoot_div_sqrt_six :
    cubeRoot / ((Real.sqrt 6 : ℝ) : ℂ) =
      ((-1 / (2 * Real.sqrt 6) : ℝ) : ℂ) + I * ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
  rw [cubeRoot_eq, add_div, mul_div_assoc, ← Complex.ofReal_div, ← Complex.ofReal_div,
    neg_half_div_sqrt_six, sqrt_three_half_div_sqrt_six]

private theorem cubeRoot_sq_div_sqrt_six :
    cubeRoot ^ 2 / ((Real.sqrt 6 : ℝ) : ℂ) =
      ((-1 / (2 * Real.sqrt 6) : ℝ) : ℂ) + I * ((-1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
  rw [cubeRoot_sq, add_div, mul_div_assoc, ← Complex.ofReal_div, ← Complex.ofReal_div,
    neg_half_div_sqrt_six, neg_sqrt_three_half_div_sqrt_six]

theorem state_eq (x : Word) : state x = (avec x : ℂ) + I * (bvec x : ℂ) := by
  unfold state avec bvec
  by_cases h1 : x = (0, 0, 1, 1) ∨ x = (1, 1, 0, 0)
  · have h2 : ¬(x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0)) := by
      rcases h1 with rfl | rfl <;> decide
    have h3 : ¬(x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1)) := by
      rcases h1 with rfl | rfl <;> decide
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, Complex.ofReal_zero,
      mul_zero, add_zero, Complex.ofReal_div, Complex.ofReal_one]
  · by_cases h2 : x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0)
    · have h4 : x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) ∨ x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) := by
        rcases h2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h4, ite_eq_left h2]
      exact cubeRoot_div_sqrt_six
    · by_cases h3 : x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1)
      · have h4 : x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) ∨ x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) := by
          rcases h3 with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1, ite_eq_left h4,
          ite_eq_right h2, ite_eq_left h3]
        exact cubeRoot_sq_div_sqrt_six
      · have h4 :
            ¬(x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) ∨ x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1)) := by
          rintro (h | h | h | h)
          · exact h2 (Or.inl h)
          · exact h2 (Or.inr h)
          · exact h3 (Or.inl h)
          · exact h3 (Or.inr h)
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1, ite_eq_right h4,
          ite_eq_right h2, ite_eq_right h3, Complex.ofReal_zero, mul_zero, add_zero]

theorem dvec_zero : dvec 0 = state := by
  funext x
  rw [state_eq, dvec, mul_zero, neg_zero, Complex.exp_zero, one_mul, mul_one]

private def ta (x : Word) : ℤ :=
  if x = (0, 0, 1, 1) ∨ x = (1, 1, 0, 0) then 2
  else if x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) ∨ x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) then -1
  else 0

private def tb (x : Word) : ℤ :=
  if x = (0, 1, 0, 1) ∨ x = (1, 0, 1, 0) then 1
  else if x = (0, 1, 1, 0) ∨ x = (1, 0, 0, 1) then -1
  else 0

private theorem avec_eq_ta (x : Word) : avec x = (ta x : ℝ) / (2 * Real.sqrt 6) := by
  unfold avec ta
  split_ifs <;> push_cast <;> ring

private theorem bvec_eq_tb (x : Word) : bvec x = (tb x : ℝ) / (2 * Real.sqrt 2) := by
  unfold bvec tb
  split_ifs <;> push_cast <;> ring

private theorem avec_cplx (x : Word) :
    (avec x : ℂ) = (ta x : ℂ) / (2 * ((Real.sqrt 6 : ℝ) : ℂ)) := by
  unfold avec ta
  split_ifs <;> push_cast <;> ring

private theorem bvec_cplx (x : Word) :
    (bvec x : ℂ) = (tb x : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 4 := by
  have h : (bvec x : ℂ) = (tb x : ℂ) / (2 * ((Real.sqrt 2 : ℝ) : ℂ)) := by
    unfold bvec tb
    split_ifs <;> push_cast <;> ring
  rw [h, div_eq_mul_inv, mul_inv, inv_sqrt_two_cplx]
  ring

private theorem ta_sq_sum : ∑ x : Word, ta x * ta x = 12 := by decide

private theorem tb_sq_sum : ∑ x : Word, tb x * tb x = 4 := by decide

private theorem ta_tb_sum : ∑ x : Word, ta x * tb x = 0 := by decide

private theorem sum_avec_sq : ∑ x, avec x * avec x = 1 / 2 := by
  have hz : ∑ x : Word, (ta x : ℝ) * (ta x : ℝ) = 12 := by
    exact_mod_cast ta_sq_sum
  have h6 : 2 * Real.sqrt 6 * (2 * Real.sqrt 6) = 24 := by
    linear_combination 4 * Real.mul_self_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  simp only [avec_eq_ta, div_mul_div_comm]
  rw [← Finset.sum_div, hz, h6]
  norm_num

private theorem sum_bvec_sq : ∑ x, bvec x * bvec x = 1 / 2 := by
  have hz : ∑ x : Word, (tb x : ℝ) * (tb x : ℝ) = 4 := by
    exact_mod_cast tb_sq_sum
  have h2 : 2 * Real.sqrt 2 * (2 * Real.sqrt 2) = 8 := by
    linear_combination 4 * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [bvec_eq_tb, div_mul_div_comm]
  rw [← Finset.sum_div, hz, h2]
  norm_num

private theorem sum_avec_bvec : ∑ x, avec x * bvec x = 0 := by
  have hz : ∑ x : Word, (ta x : ℝ) * (tb x : ℝ) = 0 := by
    exact_mod_cast ta_tb_sum
  simp only [avec_eq_ta, bvec_eq_tb, div_mul_div_comm]
  rw [← Finset.sum_div, hz, zero_div]

private theorem normSq_pt (u v : ℂ) (a b : ℝ) :
    Complex.normSq (u * a + I * v * b) = a * a * Complex.normSq u + b * b * Complex.normSq v +
      2 * (a * b) * (u * (starRingEnd ℂ) (I * v)).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem sum_normSq_dvec (z : ℂ) :
    ∑ x, Complex.normSq (dvec z x) = Real.cosh (z.re * Real.log 3) := by
  have hP : Complex.normSq (Complex.exp (-(cst * z))) = Real.exp (-(z.re * Real.log 3)) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, sq,
      ← Real.exp_add]
    simp only [cst]
    congr 1
    ring
  have hQ : Complex.normSq (Complex.exp (cst * z)) = Real.exp (z.re * Real.log 3) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.re_ofReal_mul, sq, ← Real.exp_add]
    simp only [cst]
    congr 1
    ring
  have hpt : ∀ x, Complex.normSq (dvec z x) =
      avec x * avec x * Real.exp (-(z.re * Real.log 3)) +
        bvec x * bvec x * Real.exp (z.re * Real.log 3) +
        2 * (avec x * bvec x) *
          (Complex.exp (-(cst * z)) * (starRingEnd ℂ) (I * Complex.exp (cst * z))).re := by
    intro x
    rw [dvec, normSq_pt, hP, hQ]
  simp only [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_avec_sq, sum_bvec_sq, sum_avec_bvec, Real.cosh_eq]
  ring

private theorem fin_one_ne : (1 : Fin 4) ≠ 0 := by decide

private theorem fin_two_ne : (2 : Fin 4) ≠ 0 := by decide

private theorem fin_three_ne : (3 : Fin 4) ≠ 0 := by decide

private theorem lam_zero (z : ℂ) :
    lam 0 z = I * Complex.exp (cst * z) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  rw [lam, ite_eq_left (rfl : (0 : Fin 4) = 0), div_eq_mul_inv, inv_sqrt_two_cplx]
  ring

private theorem lam_pos {j : Fin 4} (hj : j ≠ 0) (z : ℂ) :
    lam j z = Complex.exp (-(cst * z)) / ((Real.sqrt 6 : ℝ) : ℂ) := by
  rw [lam, ite_eq_right hj]

private theorem scale_zero : scale 0 = Real.sqrt 2 / 2 := by
  have h : (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 3 := Or.inl rfl
  rw [scale, ite_eq_left h, one_div, inv_sqrt_two]

private theorem scale_one : scale 1 = 1 := by
  have h : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3) := by decide
  rw [scale, ite_eq_right h]

private theorem scale_two : scale 2 = 1 := by
  have h : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) := by decide
  rw [scale, ite_eq_right h]

private theorem scale_three : scale 3 = Real.sqrt 2 / 2 := by
  have h : (3 : Fin 4) = 0 ∨ (3 : Fin 4) = 3 := Or.inr rfl
  rw [scale, ite_eq_left h, one_div, inv_sqrt_two]

private theorem uvec_zero (p : Pair) :
    uvec 0 p = (shape 0 p : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  rw [uvec, scale_zero]
  push_cast
  ring

private theorem uvec_one (p : Pair) : uvec 1 p = (shape 1 p : ℂ) := by
  rw [uvec, scale_one, Complex.ofReal_one, one_mul]

private theorem uvec_two (p : Pair) : uvec 2 p = (shape 2 p : ℂ) := by
  rw [uvec, scale_two, Complex.ofReal_one, one_mul]

private theorem uvec_three (p : Pair) :
    uvec 3 p = (shape 3 p : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  rw [uvec, scale_three]
  push_cast
  ring

private theorem vvec_zero (p : Pair) : vvec 0 p = uvec 0 p := by
  rw [vvec, ite_eq_left (rfl : (0 : Fin 4) = 0)]

private theorem vvec_one (p : Pair) : vvec 1 p = uvec 2 p := by
  rw [vvec, ite_eq_right (show ¬((1 : Fin 4) = 0) by decide), ite_eq_left (rfl : (1 : Fin 4) = 1)]

private theorem vvec_two (p : Pair) : vvec 2 p = uvec 1 p := by
  rw [vvec, ite_eq_right (show ¬((2 : Fin 4) = 0) by decide),
    ite_eq_right (show ¬((2 : Fin 4) = 1) by decide), ite_eq_left (rfl : (2 : Fin 4) = 2)]

private theorem vvec_three (p : Pair) : vvec 3 p = -uvec 3 p := by
  rw [vvec, ite_eq_right (show ¬((3 : Fin 4) = 0) by decide),
    ite_eq_right (show ¬((3 : Fin 4) = 1) by decide),
    ite_eq_right (show ¬((3 : Fin 4) = 2) by decide)]

private theorem ta_cutAB : ∀ a c : Pair, ta (cutAB a c) =
    2 * shape 1 a * shape 2 c + 2 * shape 2 a * shape 1 c - shape 3 a * shape 3 c := by
  decide

private theorem tb_cutAB : ∀ a c : Pair, tb (cutAB a c) = shape 0 a * shape 0 c := by
  decide

private theorem ta_cutAC : ∀ a c : Pair, 2 * ta (cutAC a c) =
    3 * shape 0 a * shape 0 c - 2 * shape 1 a * shape 2 c - 2 * shape 2 a * shape 1 c +
      shape 3 a * shape 3 c := by
  decide

private theorem tb_cutAC : ∀ a c : Pair, 2 * tb (cutAC a c) =
    shape 0 a * shape 0 c + 2 * shape 1 a * shape 2 c + 2 * shape 2 a * shape 1 c -
      shape 3 a * shape 3 c := by
  decide

theorem dvec_cutAB (z : ℂ) (a c : Pair) :
    dvec z (cutAB a c) = ∑ j, lam j z * uvec j a * vvec j c := by
  have hA : (ta (cutAB a c) : ℂ) = 2 * (shape 1 a : ℂ) * (shape 2 c : ℂ) +
      2 * (shape 2 a : ℂ) * (shape 1 c : ℂ) - (shape 3 a : ℂ) * (shape 3 c : ℂ) := by
    exact_mod_cast ta_cutAB a c
  have hB : (tb (cutAB a c) : ℂ) = (shape 0 a : ℂ) * (shape 0 c : ℂ) := by
    exact_mod_cast tb_cutAB a c
  rw [dvec, avec_cplx, bvec_cplx]
  simp only [Fin.sum_univ_four, lam_zero, lam_pos fin_one_ne z, lam_pos fin_two_ne z,
    lam_pos fin_three_ne z, vvec_zero, vvec_one, vvec_two, vvec_three, uvec_zero, uvec_one,
    uvec_two, uvec_three]
  linear_combination
    (Complex.exp (-(cst * z)) / (2 * ((Real.sqrt 6 : ℝ) : ℂ))) * hA +
      (I * Complex.exp (cst * z) * ((Real.sqrt 2 : ℝ) : ℂ) / 4) * hB +
      (Complex.exp (-(cst * z)) * (shape 3 a : ℂ) * (shape 3 c : ℂ) /
          (4 * ((Real.sqrt 6 : ℝ) : ℂ)) -
        I * Complex.exp (cst * z) * ((Real.sqrt 2 : ℝ) : ℂ) * (shape 0 a : ℂ) *
          (shape 0 c : ℂ) / 8) * sq_sqrt_two_cplx

private theorem kap_zero (t : ℝ) :
    kap 0 t = ((3 / (2 * Real.sqrt 6) : ℝ) : ℂ) * Complex.exp (-(cst * (t * I))) +
      I * ((Real.sqrt 2 : ℝ) : ℂ) / 4 * Complex.exp (cst * (t * I)) := by
  rw [kap, ite_eq_left (rfl : (0 : Fin 4) = 0), i_div_sqrt_two]

private theorem kap_pos {j : Fin 4} (hj : j ≠ 0) (t : ℝ) :
    kap j t = ((-1 / (2 * Real.sqrt 6) : ℝ) : ℂ) * Complex.exp (-(cst * (t * I))) +
      I * ((Real.sqrt 2 : ℝ) : ℂ) / 4 * Complex.exp (cst * (t * I)) := by
  rw [kap, ite_eq_right hj, i_div_sqrt_two]

theorem dvec_cutAC (t : ℝ) (a c : Pair) :
    dvec (t * I) (cutAC a c) = ∑ j, kap j t * uvec j a * vvec j c := by
  have hA : 2 * (ta (cutAC a c) : ℂ) = 3 * (shape 0 a : ℂ) * (shape 0 c : ℂ) -
      2 * (shape 1 a : ℂ) * (shape 2 c : ℂ) - 2 * (shape 2 a : ℂ) * (shape 1 c : ℂ) +
      (shape 3 a : ℂ) * (shape 3 c : ℂ) := by
    exact_mod_cast ta_cutAC a c
  have hB : 2 * (tb (cutAC a c) : ℂ) = (shape 0 a : ℂ) * (shape 0 c : ℂ) +
      2 * (shape 1 a : ℂ) * (shape 2 c : ℂ) + 2 * (shape 2 a : ℂ) * (shape 1 c : ℂ) -
      (shape 3 a : ℂ) * (shape 3 c : ℂ) := by
    exact_mod_cast tb_cutAC a c
  rw [dvec, avec_cplx, bvec_cplx]
  simp only [Fin.sum_univ_four, kap_zero, kap_pos fin_one_ne t, kap_pos fin_two_ne t,
    kap_pos fin_three_ne t, vvec_zero, vvec_one, vvec_two, vvec_three, uvec_zero, uvec_one,
    uvec_two, uvec_three]
  push_cast
  linear_combination
    (Complex.exp (-(cst * (t * I))) / (4 * ((Real.sqrt 6 : ℝ) : ℂ))) * hA +
      (I * ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (cst * (t * I)) / 8) * hB -
      (Complex.exp (-(cst * (t * I))) *
          (3 * (shape 0 a : ℂ) * (shape 0 c : ℂ) + (shape 3 a : ℂ) * (shape 3 c : ℂ)) /
          (8 * ((Real.sqrt 6 : ℝ) : ℂ)) +
        I * ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (cst * (t * I)) *
          ((shape 0 a : ℂ) * (shape 0 c : ℂ) - (shape 3 a : ℂ) * (shape 3 c : ℂ)) / 16) *
      sq_sqrt_two_cplx

theorem norm_lam (j : Fin 4) (z : ℂ) :
    ‖lam j z‖ = if j = 0 then Real.exp (cst * z.re) / Real.sqrt 2
      else Real.exp (-(cst * z.re)) / Real.sqrt 6 := by
  by_cases hj : j = 0
  · rw [ite_eq_left hj, lam, ite_eq_left hj, Complex.norm_div, Complex.norm_mul, Complex.norm_I,
      one_mul, Complex.norm_exp, Complex.re_ofReal_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg 2)]
  · rw [ite_eq_right hj, lam, ite_eq_right hj, Complex.norm_div, Complex.norm_exp, Complex.neg_re,
      Complex.re_ofReal_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg 6)]

private theorem normSq_exp_pair (α β θ : ℝ) :
    Complex.normSq ((α : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I) +
        (β : ℂ) * I * Complex.exp ((θ : ℂ) * I)) =
      α ^ 2 + β ^ 2 - 2 * α * β * Real.sin (2 * θ) := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, Real.sin_two_mul]
  linear_combination (α ^ 2 + β ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem alpha_zero_sq : (3 / (2 * Real.sqrt 6)) ^ 2 = 3 / 8 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  norm_num

private theorem alpha_pos_sq : (-1 / (2 * Real.sqrt 6)) ^ 2 = 1 / 24 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  norm_num

private theorem beta_sq : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

private theorem alpha_beta_zero :
    2 * (3 / (2 * Real.sqrt 6)) * (1 / (2 * Real.sqrt 2)) = Real.sqrt 3 / 4 := by
  simp only [sqrt_six_eq, div_eq_mul_inv, mul_inv, inv_sqrt_two, inv_sqrt_three]
  linear_combination (Real.sqrt 3 / 8) * sq_sqrt_two

private theorem alpha_beta_pos :
    2 * (-1 / (2 * Real.sqrt 6)) * (1 / (2 * Real.sqrt 2)) = -(Real.sqrt 3 / 12) := by
  simp only [sqrt_six_eq, div_eq_mul_inv, mul_inv, inv_sqrt_two, inv_sqrt_three]
  linear_combination (-Real.sqrt 3 / 24) * sq_sqrt_two

theorem normSq_kap (j : Fin 4) (t : ℝ) :
    Complex.normSq (kap j t) = if j = 0 then pval t else (1 - pval t) / 3 := by
  have e1 : -((cst : ℂ) * ((t : ℂ) * I)) = ((-(cst * t) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have e2 : (cst : ℂ) * ((t : ℂ) * I) = ((cst * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  have e3 : I / (2 * ((Real.sqrt 2 : ℝ) : ℂ)) = ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hθ : 2 * (cst * t) = t * Real.log 3 := by
    simp only [cst]
    ring
  rw [kap, e1, e2, e3, normSq_exp_pair, hθ]
  by_cases hj : j = 0
  · rw [ite_eq_left hj, ite_eq_left hj, alpha_zero_sq, beta_sq, alpha_beta_zero]
    simp only [pval]
    ring
  · rw [ite_eq_right hj, ite_eq_right hj, alpha_pos_sq, beta_sq, alpha_beta_pos]
    simp only [pval]
    ring

private theorem shape_gram : ∀ j k : Fin 4,
    ∑ p : Pair, shape j p * shape k p = if j = k then (if j = 0 ∨ j = 3 then 2 else 1) else 0 := by
  decide

private theorem scale_sq (j : Fin 4) :
    scale j * scale j * ((if j = 0 ∨ j = 3 then 2 else 1 : ℤ) : ℝ) = 1 := by
  by_cases h : j = 0 ∨ j = 3
  · rw [scale, ite_eq_left h, ite_eq_left h, one_div, inv_sqrt_two]
    push_cast
    linear_combination (1 / 2 : ℝ) * sq_sqrt_two
  · rw [scale, ite_eq_right h, ite_eq_right h]
    norm_num

theorem uvec_orthonormal (j k : Fin 4) :
    star (uvec j) ⬝ᵥ uvec k = if j = k then 1 else 0 := by
  have hst : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
  have hu : ∀ (i : Fin 4) (p : Pair), uvec i p = ((scale i * (shape i p : ℝ) : ℝ) : ℂ) := by
    intro i p
    rw [uvec, Complex.ofReal_mul, Complex.ofReal_intCast]
  have e : star (uvec j) ⬝ᵥ uvec k =
      ((scale j * scale k * ((∑ p, shape j p * shape k p : ℤ) : ℝ) : ℝ) : ℂ) := by
    rw [Int.cast_sum, Finset.mul_sum, Complex.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.star_apply, hu, hu, hst, ← Complex.ofReal_mul, Int.cast_mul]
    congr 1
    ring
  rw [e, shape_gram]
  by_cases hjk : j = k
  · rw [ite_eq_left hjk, ite_eq_left hjk, hjk, scale_sq, Complex.ofReal_one]
  · rw [ite_eq_right hjk, ite_eq_right hjk, Int.cast_zero, mul_zero, Complex.ofReal_zero]

theorem vvec_normalised (j : Fin 4) : star (vvec j) ⬝ᵥ vvec j = 1 := by
  have key : ∀ k : Fin 4, star (uvec k) ⬝ᵥ uvec k = 1 := fun k => by
    rw [uvec_orthonormal, ite_eq_left (rfl : k = k)]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    revert j
    decide
  rcases hj with rfl | rfl | rfl | rfl
  · rw [show vvec 0 = uvec 0 from funext vvec_zero, key]
  · rw [show vvec 1 = uvec 2 from funext vvec_one, key]
  · rw [show vvec 2 = uvec 1 from funext vvec_two, key]
  · rw [show vvec 3 = -uvec 3 from funext vvec_three, star_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, key]

end

end B0031
