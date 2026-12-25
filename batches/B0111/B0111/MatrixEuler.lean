module

public import B0111.Eigenvalues
public import SelbergOrthogonality.Factorization.AuxProduct
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section

noncomputable section

namespace B0111

open Polynomial Complex

variable {d : ℕ}

def geometricSeries (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun i => a ^ i

theorem one_sub_mul_geometricSeries (a : ℂ) :
    (1 - PowerSeries.C a * PowerSeries.X) * geometricSeries a = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [geometricSeries]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp [geometricSeries, pow_succ, mul_comm]

theorem coe_charpolyRev_eq_prod {U : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hμ : U.charpoly = ∏ j, (X - C (μ j))) :
    (U.charpolyRev : PowerSeries ℂ) = ∏ j, (1 - PowerSeries.C (μ j) * PowerSeries.X) := by
  rw [charpolyRev_eq_prod hμ]
  have h := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
    (fun j => 1 - C (μ j) * X) Finset.univ
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at h
  rw [h]
  simp

theorem inv_prod_eq_prod_geometricSeries (μ : Fin d → ℂ) :
    (∏ j, (1 - PowerSeries.C (μ j) * PowerSeries.X))⁻¹ = ∏ j, geometricSeries (μ j) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by rw [mul_comm, one_sub_mul_geometricSeries]
  · simp [map_prod]

theorem coeff_zero_prod_geometricSeries (μ : Fin d → ℂ) :
    PowerSeries.coeff 0 (∏ j, geometricSeries (μ j)) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  simp [geometricSeries]

theorem matrixEulerCoeff_apply (M : ℕ → Matrix (Fin d) (Fin d) ℂ) {n : ℕ} (hn : n ≠ 0) :
    matrixEulerCoeff M n = n.factorization.prod fun p k =>
      PowerSeries.coeff k (((M p).charpolyRev : PowerSeries ℂ)⁻¹) := by
  show (if n = 0 then 0 else _) = _
  simp [hn]

theorem inv_coe_charpolyRev (M : ℕ → Matrix (Fin d) (Fin d) ℂ) (p : ℕ) :
    ((M p).charpolyRev : PowerSeries ℂ)⁻¹ = ∏ j, geometricSeries (matrixEigenvalues M p j) := by
  rw [coe_charpolyRev_eq_prod (charpoly_eq_prod_eigenvalues M p),
    inv_prod_eq_prod_geometricSeries]

theorem matrixEulerCoeff_prime_pow (M : ℕ → Matrix (Fin d) (Fin d) ℂ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : matrixEulerCoeff M (p ^ k) =
      PowerSeries.coeff k (∏ j, geometricSeries (matrixEigenvalues M p j)) := by
  rw [matrixEulerCoeff_apply M (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index]
  · exact congrArg (PowerSeries.coeff k) (inv_coe_charpolyRev M p)
  · show PowerSeries.coeff 0 (((M p).charpolyRev : PowerSeries ℂ)⁻¹) = 1
    rw [inv_coe_charpolyRev, coeff_zero_prod_geometricSeries]

theorem isMultiplicative_matrixEulerCoeff (M : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    (matrixEulerCoeff M).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · rw [matrixEulerCoeff_apply M one_ne_zero]
    simp
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [matrixEulerCoeff_apply M (mul_ne_zero hm hn), matrixEulerCoeff_apply M hm,
      matrixEulerCoeff_apply M hn, Nat.factorization_mul hm hn]
    refine Finsupp.prod_add_index_of_disjoint ?_ _
    rw [Nat.support_factorization, Nat.support_factorization]
    exact hmn.disjoint_primeFactors

theorem prod_cmult_prime_pow {ι : Type*} (c : ι → ℕ → ℂ) (s : Finset ι) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (∏ j ∈ s, Selberg.cmult (c j)) (p ^ k) =
      PowerSeries.coeff k (∏ j ∈ s, geometricSeries (c j p)) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp
    · simp [hp.one_lt.ne']
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, ArithmeticFunction.mul_apply,
      PowerSeries.coeff_mul,
      Nat.sum_divisorsAntidiagonal (fun a b => Selberg.cmult (c j) a *
        (∏ i ∈ s, Selberg.cmult (c i)) b),
      Nat.sum_divisors_prime_pow hp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    show Selberg.cmult (c j) (p ^ i) * (∏ l ∈ s, Selberg.cmult (c l)) (p ^ k / p ^ i) =
      PowerSeries.coeff i (geometricSeries (c j p)) *
        PowerSeries.coeff (k - i) (∏ l ∈ s, geometricSeries (c l p))
    rw [Nat.pow_div hik hp.pos, ih, Selberg.cmult_prime_pow _ hp]
    simp [geometricSeries]

theorem isMultiplicative_prod {ι : Type*} (f : ι → ArithmeticFunction ℂ) (s : Finset ι)
    (hf : ∀ i ∈ s, (f i).IsMultiplicative) : (∏ i ∈ s, f i).IsMultiplicative := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem matrixEulerCoeff_eq_prod (M : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    matrixEulerCoeff M = ∏ j, Selberg.cmult fun p => matrixEigenvalues M p j := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_matrixEulerCoeff M) _
    (isMultiplicative_prod _ _ fun j _ => Selberg.cmult_mult _)).mpr fun p k hp => ?_
  rw [matrixEulerCoeff_prime_pow M hp, prod_cmult_prime_pow _ _ hp]

theorem LSeries_prod {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℂ) {z : ℂ}
    (hf : ∀ i ∈ s, LSeriesSummable (fun n => f i n) z) :
    LSeriesSummable (fun n => (∏ i ∈ s, f i) n) z ∧
      LSeries (fun n => (∏ i ∈ s, f i) n) z = ∏ i ∈ s, LSeries (fun n => f i n) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [ArithmeticFunction.one_eq_delta]
    refine ⟨?_, by rw [LSeries_delta, Pi.one_apply]⟩
    unfold LSeriesSummable
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    simp [LSeries.term_delta, show n ≠ 1 by simpa using hn]
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h0 := hf i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨ArithmeticFunction.LSeriesSummable_mul h0 h1,
      by rw [ArithmeticFunction.LSeries_mul' h0 h1, h2]⟩

theorem norm_mul_cpow_le {c : ℂ} (hc : ‖c‖ ≤ 1) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖c * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc

theorem rpow_neg_le_of_prime {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 ≤ σ) :
    (p : ℝ) ^ (-σ) ≤ 2 ^ (-σ) :=
  Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)

theorem norm_log_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖log (1 - z)‖ ≤ 3 / 2 * ‖z‖ := by
  have h := Complex.norm_log_one_add_half_le_self (z := -z) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg, norm_neg] at h

theorem summable_log_one_sub {c : ℕ → ℂ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => -log (1 - c p * (p : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded
    (g := fun p : Nat.Primes => 3 / 2 * (p : ℝ) ^ (-s.re)) ?_ fun p => ?_
  · exact (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left _
  · have h1 := norm_mul_cpow_le (hc p p.prop) p.prop s
    have h2 := rpow_neg_le_of_prime p.prop (σ := s.re) (by linarith)
    have h3 : (2 : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs.le)
    rw [norm_neg]
    exact (norm_log_one_sub_le (by linarith)).trans (by nlinarith)

theorem LSeries_cmult_eq_exp {c : ℕ → ℂ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n => Selberg.cmult c n) s =
      exp (∑' p : Nat.Primes, -log (1 - c p * (p : ℂ) ^ (-s))) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hsum : LSeriesSummable (fun n => Selberg.cmult c n) s :=
    LSeriesSummable_of_le_const_mul_rpow hs
      ⟨1, fun n _ => by simpa using Selberg.cmult_norm_le hc n⟩
  have h := EulerProduct.exp_tsum_primes_log_eq_tsum (f := Selberg.cmultHom c s hs0) hsum.norm
  change _ = LSeries (fun n => Selberg.cmult c n) s at h
  rw [← h]
  congr 1
  refine tsum_congr fun p => ?_
  have hf : Selberg.cmultHom c s hs0 p = c p * (p : ℂ) ^ (-s) := by
    change LSeries.term (fun n => Selberg.cmult c n) s p = _
    rw [LSeries.term_of_ne_zero p.prop.ne_zero, Selberg.cmult_prime c p.prop, div_eq_mul_inv,
      Complex.cpow_neg]
  rw [hf]

theorem summable_cmult {c : ℕ → ℂ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => Selberg.cmult c n) s :=
  LSeriesSummable_of_le_const_mul_rpow hs
    ⟨1, fun n _ => by simpa using Selberg.cmult_norm_le hc n⟩

def localLogarithm (μ : Fin d → ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  ∑ j, -log (1 - μ j * (p : ℂ) ^ (-s))

theorem LSeries_matrixEulerCoeff (M : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin d) ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => matrixEulerCoeff M n) s ∧
      LSeries (fun n => matrixEulerCoeff M n) s =
        exp (∑' p : Nat.Primes, localLogarithm (matrixEigenvalues M p) p s) := by
  have hc : ∀ j, ∀ p : ℕ, p.Prime → ‖matrixEigenvalues M p j‖ ≤ 1 := fun j p hp =>
    (norm_eq_one_of_charpoly_eq_prod (hM p hp) (charpoly_eq_prod_eigenvalues M p) j).le
  obtain ⟨h1, h2⟩ := LSeries_prod Finset.univ
    (fun j => Selberg.cmult fun p => matrixEigenvalues M p j)
    (z := s) fun j _ => summable_cmult (hc j) hs
  rw [matrixEulerCoeff_eq_prod]
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [LSeries_cmult_eq_exp (hc _) hs]
  rw [← Complex.exp_sum]
  congr 1
  unfold localLogarithm
  rw [Summable.tsum_finsetSum fun j _ => summable_log_one_sub (hc j) hs]

end B0111
