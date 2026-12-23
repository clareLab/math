module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace B0076

open Polynomial
open scoped ComplexConjugate

def IsRealPolynomial (f : ℂ[X]) : Prop := f.map (starRingEnd ℂ) = f

namespace IsRealPolynomial

variable {f g : ℂ[X]}

theorem eval_conj (hf : IsRealPolynomial f) (w : ℂ) : f.eval (conj w) = conj (f.eval w) := by
  calc f.eval (conj w) = (f.map (starRingEnd ℂ)).eval (conj w) := by rw [hf]
    _ = conj (f.eval w) := eval_map_apply _ _

theorem eval_ofReal_im (hf : IsRealPolynomial f) (s : ℝ) : (f.eval (s : ℂ)).im = 0 := by
  have h := hf.eval_conj (s : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem eval_ofReal (hf : IsRealPolynomial f) (s : ℝ) :
    f.eval (s : ℂ) = (((f.eval (s : ℂ)).re : ℝ) : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im, hf.eval_ofReal_im])

theorem coeff_im (hf : IsRealPolynomial f) (n : ℕ) : (f.coeff n).im = 0 := by
  have h : (f.map (starRingEnd ℂ)).coeff n = f.coeff n := by rw [hf]
  rw [coeff_map] at h
  exact Complex.conj_eq_iff_im.mp h

theorem coeff_eq (hf : IsRealPolynomial f) (n : ℕ) : f.coeff n = (((f.coeff n).re : ℝ) : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im, hf.coeff_im])

theorem leadingCoeff_eq (hf : IsRealPolynomial f) :
    f.leadingCoeff = ((f.leadingCoeff.re : ℝ) : ℂ) :=
  hf.coeff_eq _

theorem mul (hf : IsRealPolynomial f) (hg : IsRealPolynomial g) : IsRealPolynomial (f * g) := by
  rw [IsRealPolynomial, Polynomial.map_mul, hf, hg]

theorem pow (hf : IsRealPolynomial f) (n : ℕ) : IsRealPolynomial (f ^ n) := by
  rw [IsRealPolynomial, Polynomial.map_pow, hf]

theorem prod {ι : Type} (s : Finset ι) {F : ι → ℂ[X]} (hF : ∀ i ∈ s, IsRealPolynomial (F i)) :
    IsRealPolynomial (∏ i ∈ s, F i) := by
  rw [IsRealPolynomial, Polynomial.map_prod]
  exact Finset.prod_congr rfl hF

theorem divByMonic (hf : IsRealPolynomial f) (hg : IsRealPolynomial g) (hm : g.Monic) :
    IsRealPolynomial (f /ₘ g) := by
  rw [IsRealPolynomial, map_divByMonic _ hm, hf, hg]

theorem div (hf : IsRealPolynomial f) (hg : IsRealPolynomial g) : IsRealPolynomial (f / g) := by
  rw [IsRealPolynomial, Polynomial.map_div, hf, hg]

end IsRealPolynomial

theorem isRealPolynomial_X_sub_C {ν : ℂ} (hν : ν.im = 0) : IsRealPolynomial (X - C ν) := by
  rw [IsRealPolynomial, Polynomial.map_sub, map_X, map_C, Complex.conj_eq_iff_im.mpr hν]

theorem isRealPolynomial_C_of_im {z : ℂ} (hz : z.im = 0) : IsRealPolynomial (C z) := by
  rw [IsRealPolynomial, map_C, Complex.conj_eq_iff_im.mpr hz]

theorem exp_pow_mul_conj_pow (θ : ℝ) (k m : ℕ) :
    Complex.exp (θ * Complex.I) ^ k * conj (Complex.exp (θ * Complex.I)) ^ m =
      Complex.exp ((((k : ℝ) - m) * θ : ℝ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem im_exp_mul_I_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    0 < (Complex.exp (θ * Complex.I)).im := by
  rw [Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi h0 hπ

theorem eq_zero_of_forall_sin_mul_nonneg {j : ℕ} (hj : 2 ≤ j) {γ : ℝ}
    (h : ∀ θ : ℝ, 0 < θ → θ < Real.pi → 0 ≤ Real.sin (j * θ) * γ) : γ = 0 := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hπ := Real.pi_pos
  have h1 := h (Real.pi / (2 * j)) (by positivity)
    (div_lt_self hπ (by linarith))
  have h2 := h (3 * Real.pi / (2 * j)) (by positivity)
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  rw [show (j : ℝ) * (Real.pi / (2 * j)) = Real.pi / 2 by field_simp, Real.sin_pi_div_two,
    one_mul] at h1
  rw [show (j : ℝ) * (3 * Real.pi / (2 * j)) = Real.pi + Real.pi / 2 by field_simp; ring,
    Real.sin_add_pi_div_two, Real.cos_pi] at h2
  linarith

end B0076
