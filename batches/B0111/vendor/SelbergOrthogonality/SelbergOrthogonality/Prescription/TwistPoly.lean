module

public import SelbergDefinitions.Prescription.TwistPoly
public import SelbergOrthogonality.Prescription.UnitCircle

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace Selberg

theorem twistPoly_eq {d : ℕ} (hd : 1 ≤ d) (ε z : ℂ) :
    twistPoly d ε z = 1 - C z * X ^ 1 + C ε * X ^ d - C (ε * conj z) * X ^ (d - 1) := by
  have h : X ^ d = X ^ (d - 1) * (X : ℂ[X]) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [twistPoly, h, C_mul, pow_one]
  ring

theorem twistPoly_coeff {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) (k : ℕ) :
    (twistPoly d ε z).coeff k =
      (if k = 0 then 1 else 0) - (if k = 1 then z else 0) + (if k = d then ε else 0) -
        (if k = d - 1 then ε * conj z else 0) := by
  rw [twistPoly_eq (by omega)]
  simp only [coeff_sub, coeff_add, coeff_one, coeff_C_mul_X_pow]

theorem twistPoly_coeff_zero {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) :
    (twistPoly d ε z).coeff 0 = 1 := by
  rw [twistPoly_coeff hd]
  simp only [ite_true, show (0 : ℕ) ≠ 1 by decide, ite_false, show (0 : ℕ) ≠ d by omega,
    show (0 : ℕ) ≠ d - 1 by omega]
  ring

theorem twistPoly_coeff_one {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) :
    (twistPoly d ε z).coeff 1 = -z := by
  rw [twistPoly_coeff hd]
  simp only [show (1 : ℕ) ≠ 0 by decide, ite_true, ite_false, show (1 : ℕ) ≠ d by omega,
    show (1 : ℕ) ≠ d - 1 by omega]
  ring

theorem twistPoly_coeff_top {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) :
    (twistPoly d ε z).coeff d = ε := by
  rw [twistPoly_coeff hd]
  simp only [show d ≠ 0 by omega, ite_true, ite_false, show d ≠ 1 by omega,
    show d ≠ d - 1 by omega]
  ring

theorem twistPoly_coeff_eq_zero {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) {k : ℕ} (hk : d < k) :
    (twistPoly d ε z).coeff k = 0 := by
  rw [twistPoly_coeff hd]
  simp only [show k ≠ 0 by omega, ite_false, show k ≠ 1 by omega, show k ≠ d by omega,
    show k ≠ d - 1 by omega]
  ring

theorem natDegree_twistPoly {d : ℕ} (hd : 3 ≤ d) {ε : ℂ} (hε : ε ≠ 0) (z : ℂ) :
    (twistPoly d ε z).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact twistPoly_coeff_eq_zero hd ε z (by exact_mod_cast hk)
  · rw [twistPoly_coeff_top hd]
    exact hε

theorem twistPoly_conj (d : ℕ) (ε z : ℂ) :
    (twistPoly d ε z).map (starRingEnd ℂ) = twistPoly d (conj ε) (conj z) := by
  simp [twistPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow]

theorem twistPoly_sign {d : ℕ} (hd : 1 ≤ d) (ε z : ℂ) {e : ℂ} (he : e = 1 ∨ e = -1) :
    (twistPoly d ε z).comp (C e * X) = twistPoly d (ε * e ^ d) (e * z) := by
  have hc : conj e = e := by rcases he with rfl | rfl <;> simp
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hpow : e ^ d = e ^ (d - 1) * e := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [twistPoly_eq hd, twistPoly_eq hd]
  simp only [sub_comp, add_comp, one_comp, mul_comp, C_comp, X_comp, X_pow_comp, map_mul,
    mul_pow, ← C_pow, hc, pow_one]
  have key : (C (e ^ d) * C e : ℂ[X]) = C (e ^ (d - 1)) := by
    rw [← C_mul, hpow, mul_assoc, ← sq, he2, mul_one]
  linear_combination (C ε * C (conj z) * X ^ (d - 1)) * key

theorem twistPoly_prod_roots {d : ℕ} (hd : 3 ≤ d) {ε z : ℂ} {α : Fin d → ℂ}
    (h : twistPoly d ε z = ∏ j, (1 - C (α j) * X)) :
    ∏ j, α j = (-1) ^ d * ε := by
  have hc : (twistPoly d ε z).coeff d = (∏ j, (1 - C (α j) * X)).coeff d := by rw [h]
  rw [twistPoly_coeff_top hd] at hc
  have hp := coeff_prod_of_natDegree_le (s := (univ : Finset (Fin d)))
    (f := fun j => (1 - C (α j) * X : ℂ[X])) (n := 1) (fun j _ => by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le)
  rw [card_univ, Fintype.card_fin, mul_one] at hp
  rw [hp] at hc
  have hcoef (j : Fin d) : (1 - C (α j) * X : ℂ[X]).coeff 1 = -α j := by
    simp [coeff_one]
  simp only [hcoef, prod_neg, card_univ, Fintype.card_fin] at hc
  rw [hc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem linearFactors_ofFn {d : ℕ} (α : Fin d → ℂ) :
    Prescription.linearFactors (List.ofFn α) = ∏ j, (1 - C (α j) * X) := by
  rw [Prescription.linearFactors, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem logFactors_ofFn_coeff {d : ℕ} (α : Fin d → ℂ) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.coeff m (Prescription.logFactors (List.ofFn α)) = -(∑ j, α j ^ m) / m := by
  rw [Prescription.logFactors, PowerSeries.coeff_mk, ite_eq_right hm, List.map_ofFn, List.sum_ofFn]
  rfl

theorem twistPoly_power_sums {d : ℕ} (hd : 3 ≤ d) {ε z : ℂ} {α : Fin d → ℂ}
    (h : twistPoly d ε z = ∏ j, (1 - C (α j) * X)) {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d - 2) :
    ∑ j, α j ^ k = z ^ k := by
  let f : ℂ⟦X⟧ := (twistPoly d ε z : ℂ⟦X⟧)
  let ℓ : ℂ⟦X⟧ := ((1 - C z * X : ℂ[X]) : ℂ⟦X⟧)
  let E : ℂ⟦X⟧ := ((C ε * X ^ d - C (ε * conj z) * X ^ (d - 1) : ℂ[X]) : ℂ⟦X⟧)
  have hf : f = ℓ + E := by
    simp only [f, ℓ, E, twistPoly_eq (show 1 ≤ d by omega), pow_one, ← Polynomial.coe_add]
    congr 1
    ring
  have hfc : PowerSeries.constantCoeff f = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      twistPoly_coeff_zero hd]
  let L := PowerSeries.logOf f
  let L₁ := Prescription.logFactors [z]
  have hL : L = Prescription.logFactors (List.ofFn α) := by
    simp only [L, f, h, ← linearFactors_ofFn, Prescription.logOf_linearFactors]
  have h1 : d⁄dX L * f = d⁄dX f := Prescription.derivative_logOf_mul hfc
  have h2 : d⁄dX L₁ * ℓ = d⁄dX ℓ := by
    have := Prescription.derivative_logFactors_mul [z]
    have e1 : Prescription.linearFactors [z] = 1 - C z * X := by
      simp [Prescription.linearFactors]
    rw [e1] at this
    exact this
  have hE (m : ℕ) (hm : m < d - 1) : PowerSeries.coeff m E = 0 := by
    simp only [E, Polynomial.coeff_coe, coeff_sub, coeff_C_mul_X_pow]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  have hkey : (d⁄dX L - d⁄dX L₁) * f = d⁄dX E - d⁄dX L₁ * E := by
    rw [sub_mul, h1, hf, mul_add, h2, map_add]
    ring
  have hdvd : PowerSeries.X ^ (d - 2) ∣ (d⁄dX L - d⁄dX L₁) * f := by
    rw [hkey, PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_derivative, hE (m + 1) (by omega), zero_mul,
      PowerSeries.coeff_mul, zero_sub, neg_eq_zero]
    apply sum_eq_zero
    intro ij hij
    rw [hE ij.2 (by have := mem_antidiagonal.mp hij; omega),
      mul_zero]
  have hdvd' : PowerSeries.X ^ (d - 2) ∣ d⁄dX L - d⁄dX L₁ := by
    have hu : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by rw [hfc]; exact one_ne_zero)
    have := dvd_mul_of_dvd_left hdvd f⁻¹
    rwa [mul_assoc, hu, mul_one] at this
  rw [PowerSeries.X_pow_dvd_iff] at hdvd'
  have hc := hdvd' (k - 1) (by omega)
  rw [map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, sub_eq_zero,
    Nat.sub_add_cancel hk] at hc
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : ((k - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]; exact hk0
  have hc' := mul_right_cancel₀ hk1 hc
  rw [hL, logFactors_ofFn_coeff α (by omega)] at hc'
  simp only [L₁, Prescription.logFactors, PowerSeries.coeff_mk, ite_eq_right (show k ≠ 0 by omega),
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hc'
  have := congrArg (fun w : ℂ => -(w * (k : ℂ))) hc'
  simp only [neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hk0] at this
  exact this

end Selberg
