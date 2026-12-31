module

public import B0198.Moment.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace B0198.Moment.Means

open B0198.Moment Complex
open scoped ComplexConjugate

theorem toComplex_coe (q : ℚ) :
    toComplex (q : B0198.Cohomology.Circle) = exp (2 * Real.pi * I * (q : ℂ)) := by
  unfold toComplex
  set t : B0198.Cohomology.Circle := (q : B0198.Cohomology.Circle)
  have h1 : ((Quotient.out t : ℚ) : B0198.Cohomology.Circle) = t := QuotientAddGroup.out_eq' t
  have h2 : (((Quotient.out t : ℚ) - q : ℚ) : B0198.Cohomology.Circle) = 0 := by
    rw [QuotientAddGroup.mk_sub, h1, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mp h2
  have h3 : (Quotient.out t : ℚ) = q + n := by
    rw [zsmul_one] at hn
    linarith
  rw [h3]
  push_cast
  rw [mul_add, exp_add, mul_comm (2 * (Real.pi : ℂ) * I) (n : ℂ), exp_int_mul_two_pi_mul_I,
    mul_one]

theorem toComplex_add (s t : B0198.Cohomology.Circle) :
    toComplex (s + t) = toComplex s * toComplex t := by
  induction s using QuotientAddGroup.induction_on with
  | H a =>
  induction t using QuotientAddGroup.induction_on with
  | H b =>
  rw [← QuotientAddGroup.mk_add]
  change toComplex ((a + b : ℚ) : B0198.Cohomology.Circle) =
    toComplex (a : B0198.Cohomology.Circle) * toComplex (b : B0198.Cohomology.Circle)
  rw [toComplex_coe, toComplex_coe, toComplex_coe, ← exp_add]
  congr 1
  push_cast
  ring

theorem toComplex_zero : toComplex 0 = 1 := by
  have h := toComplex_coe 0
  simp only [Rat.cast_zero, mul_zero, exp_zero] at h
  exact h

theorem toComplex_neg (t : B0198.Cohomology.Circle) : toComplex (-t) = conj (toComplex t) := by
  induction t using QuotientAddGroup.induction_on with
  | H a =>
  rw [← QuotientAddGroup.mk_neg]
  change toComplex ((-a : ℚ) : B0198.Cohomology.Circle) =
    conj (toComplex (a : B0198.Cohomology.Circle))
  rw [toComplex_coe, toComplex_coe, ← exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, map_ratCast, Rat.cast_neg]
  ring

theorem toComplex_sub (s t : B0198.Cohomology.Circle) :
    toComplex (s - t) = toComplex s * conj (toComplex t) := by
  rw [sub_eq_add_neg, toComplex_add, toComplex_neg]

theorem toComplex_sum {ι : Type} (s : Finset ι) (θ : ι → B0198.Cohomology.Circle) :
    toComplex (∑ i ∈ s, θ i) = ∏ i ∈ s, toComplex (θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toComplex_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, toComplex_add, ih]

theorem toComplex_half (n : ZMod 2) :
    toComplex (((n.val : ℚ) / 2 : ℚ) : B0198.Cohomology.Circle) = (-1) ^ n.val := by
  rw [toComplex_coe]
  have h : 2 * (Real.pi : ℂ) * I * (((n.val : ℚ) / 2 : ℚ) : ℂ) = n.val * (Real.pi * I) := by
    push_cast
    ring
  rw [h, exp_nat_mul, exp_pi_mul_I]

end B0198.Moment.Means
