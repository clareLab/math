module

public import SelbergDefinitions.Statement.Basic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.LSeries.Basic

@[expose] public section

noncomputable section

open Filter Topology Complex Set LSeries ArithmeticFunction PowerSeries

namespace Selberg.Boundary

theorem eulerCoeff_apply_of_ne_zero (P : ℕ → PowerSeries ℂ) {n : ℕ} (hn : n ≠ 0) :
    eulerCoeff P n = n.factorization.prod fun p k => coeff k (P p) := by
  simp [eulerCoeff, hn]

theorem eulerCoeff_one_apply (P : ℕ → PowerSeries ℂ) : eulerCoeff P 1 = 1 := by
  simp [eulerCoeff]

theorem eulerCoeff_isMultiplicative (P : ℕ → PowerSeries ℂ) : (eulerCoeff P).IsMultiplicative := by
  refine ⟨eulerCoeff_one_apply P, fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.coprime_zero_left] at hmn
    subst hmn
    simp [eulerCoeff_one_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.coprime_zero_right] at hmn
    subst hmn
    simp [eulerCoeff_one_apply]
  rw [eulerCoeff_apply_of_ne_zero P (mul_ne_zero hm hn), eulerCoeff_apply_of_ne_zero P hm,
    eulerCoeff_apply_of_ne_zero P hn, Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint]
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hmn.disjoint_primeFactors

theorem eulerCoeff_prime_pow (P : ℕ → PowerSeries ℂ) {p : ℕ} (hp : p.Prime)
    (h1 : constantCoeff (P p) = 1) (e : ℕ) : eulerCoeff P (p ^ e) = coeff e (P p) := by
  rw [eulerCoeff_apply_of_ne_zero P (pow_ne_zero e hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index]
  rw [coeff_zero_eq_constantCoeff_apply, h1]

theorem natPow_cpow (p e : ℕ) (s : ℂ) : (((p ^ e : ℕ) : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]

def termFun (a : ArithmeticFunction ℂ) (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else a n * (n : ℂ) ^ (-s), by simp⟩

theorem termFun_apply (a : ArithmeticFunction ℂ) (s : ℂ) (n : ℕ) :
    termFun a s n = term a s n := by
  rw [term_def]
  simp only [termFun, ArithmeticFunction.coe_mk]
  split
  · rfl
  · rw [cpow_neg, div_eq_mul_inv]

theorem termFun_isMultiplicative {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative) (s : ℂ) :
    (termFun a s).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · simp [termFun, ha.map_one]
  · simp only [termFun, ArithmeticFunction.coe_mk]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, ha.map_mul_of_coprime hmn, Nat.cast_mul,
      natCast_mul_natCast_cpow]
    ring

def localValue (c : ℕ → ℂ) (w : ℂ) : ℂ := ∑' e, c e * w ^ e

theorem eulerProduct_hasProd_lseries {P : ℕ → PowerSeries ℂ}
    (h1 : ∀ p : ℕ, p.Prime → constantCoeff (P p) = 1) {s : ℂ}
    (hs : LSeriesSummable (eulerCoeff P) s) :
    HasProd (fun p : Nat.Primes => localValue (fun e => coeff e (P p)) ((p : ℂ) ^ (-s)))
      (LSeries (eulerCoeff P) s) := by
  have hm := termFun_isMultiplicative (eulerCoeff_isMultiplicative P) s
  have hsum : Summable (‖termFun (eulerCoeff P) s ·‖) := by
    refine hs.norm.congr fun n => ?_
    rw [termFun_apply]
  have he := hm.eulerProduct_hasProd hsum
  rw [LSeries, ← tsum_congr (termFun_apply (eulerCoeff P) s)]
  have hf : (fun p : Nat.Primes => localValue (fun e => coeff e (P p)) ((p : ℂ) ^ (-s))) =
      fun p : Nat.Primes => ∑' e, termFun (eulerCoeff P) s ((p : ℕ) ^ e) := by
    funext p
    refine tsum_congr fun e => ?_
    simp only [termFun, ArithmeticFunction.coe_mk]
    rw [ite_eq_right (pow_ne_zero e p.prop.ne_zero), eulerCoeff_prime_pow P p.prop (h1 p p.prop),
      natPow_cpow]
  rw [hf]
  exact he

end Selberg.Boundary
