module

public import Mathlib
public import SelbergDefinitions.TwistCompletion
public import SelbergDefinitions.Statement.Main
public import SelbergOrthogonality.TwistGammaFactor
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Fourier.ZMod

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical ComplexConjugate ZMod

namespace Selberg

theorem twistConductorScale_pos (d : ℕ) {q : ℕ} (hq : 0 < q) :
    0 < twistConductorScale d q := rpow_pos_of_pos (Nat.cast_pos.mpr hq) _

theorem twistGammaConstant_pos (d L e : ℕ) : 0 < twistGammaConstant d L e := by
  unfold twistGammaConstant
  exact mul_pos (pow_pos (rpow_pos_of_pos pi_pos _) _) (prod_pos (fun j _ => by positivity))

@[simp] theorem twistArchimedean_degree (d L e : ℕ) {q : ℕ} (hq : 0 < q) {w : ℂ}
    (hw : ‖w‖ = 1) : (twistArchimedean d L e hq hw).degree = d := by
  change 2 * (∑ j : Fin (d / 2 + d % 2), twistArchWeight d j) = d
  rw [Fin.sum_univ_add]
  simp only [twistArchWeight, Fin.val_castAdd, Fin.val_natAdd, Fin.is_lt, ite_true,
    Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hd : (2:ℝ)*((d / 2 : ℕ):ℝ) + ((d % 2 : ℕ):ℝ) = (d:ℝ) := by
    exact_mod_cast (show 2 * (d / 2) + d % 2 = d by omega)
  linarith

private theorem twistGammaR_factors (e n : ℕ) (s : ℂ) :
    Complex.Gammaℝ (s + e) ^ n = ((π ^ (-(e : ℝ) / 2) : ℝ) : ℂ)^n *
      (((π ^ (-(n:ℝ) / 2) : ℝ) : ℂ)^s * Complex.Gamma ((1/2:ℂ)*s+(e:ℂ)/2)^n) := by
  have hs : ((π:ℂ)^(-(s/2)))^n = ((π ^ (-(n:ℝ)/2) : ℝ) : ℂ)^s := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_mul_ofReal_nonneg pi_pos.le]
    push_cast
    congr 1
    ring
  rw [Complex.Gammaℝ_def]
  rw [show -(s+(e:ℂ))/2 = (-(e:ℂ)/2) + (-(s/2)) by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr pi_ne_zero), mul_pow, mul_pow, hs]
  have he : ((π ^ (-(e:ℝ)/2) : ℝ):ℂ) = (π:ℂ)^(-(e:ℂ)/2) := by
    rw [Complex.ofReal_cpow pi_pos.le]
    push_cast
    rfl
  rw [he, show (s+(e:ℂ))/2 = (1/2:ℂ)*s+(e:ℂ)/2 by ring]
  ring

private theorem twistGammaC_factors (d L : ℕ) (s : ℂ) :
    (∏ j : Fin (d / 2), Complex.Gammaℂ (s + (twistDiscreteShift d L j : ℂ))) =
      (∏ j : Fin (d / 2), ((2 * (2 * π)^(-twistDiscreteShift d L j) : ℝ) : ℂ)) *
        ((((2 * π)^(-((d / 2 : ℕ):ℝ)) : ℝ) : ℂ)^s *
          ∏ j : Fin (d / 2), Complex.Gamma (s + (twistDiscreteShift d L j : ℂ))) := by
  have hπ : 0 < 2*π := by positivity
  have he (j : Fin (d / 2)) : Complex.Gammaℂ (s + (twistDiscreteShift d L j : ℂ)) =
      (((2 * (2 * π)^(-twistDiscreteShift d L j) : ℝ) : ℂ) * ((2*π:ℝ):ℂ)^(-s)) *
        Complex.Gamma (s + (twistDiscreteShift d L j : ℂ)) := by
    have hc : (((2 * (2 * π)^(-twistDiscreteShift d L j) : ℝ) : ℂ)) =
        2 * ((2*π:ℝ):ℂ)^(-(twistDiscreteShift d L j:ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cpow hπ.le, Complex.ofReal_neg]
    rw [hc, Complex.Gammaℂ_def]
    have hb : ((2*π:ℝ):ℂ) = 2 * (π:ℂ) := by push_cast; rfl
    rw [← hb, neg_add_rev, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hπ.ne')]
    ring
  have hs : (((2*π:ℝ):ℂ)^(-s))^(d/2) = (((2*π)^(-((d/2:ℕ):ℝ)):ℝ):ℂ)^s := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_mul_ofReal_nonneg hπ.le]
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hs]
  ring

theorem twistGamma_factor (d L e : ℕ) {q : ℕ} (hq : 0 < q) {w : ℂ} (hw : ‖w‖ = 1) (s : ℂ) :
    ((twistConductorScale d q : ℝ) : ℂ)^s * twistGamma d L e s =
      (twistGammaConstant d L e : ℂ) * (twistArchimedean d L e hq hw).factor s := by
  rw [twistGamma, twistGammaR_factors, twistGammaC_factors]
  let Q := twistConductorScale d q * (π ^ (-((d % 2 : ℕ) : ℝ) / 2)) *
    (2 * π) ^ (-((d / 2 : ℕ) : ℝ))
  change _ = (twistGammaConstant d L e : ℂ) * ((Q:ℂ)^s *
    ∏ j : Fin (d / 2 + d % 2), Complex.Gamma ((twistArchWeight d j : ℂ)*s + (twistArchShift d L e j:ℂ)))
  have hπ : 0 < 2*π := by positivity
  have hQ : (Q:ℂ)^s = (twistConductorScale d q:ℂ)^s *
      (((π ^ (-((d % 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ)^s *
        (((2*π) ^ (-((d / 2 : ℕ):ℝ)) : ℝ):ℂ)^s) := by
    unfold Q
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (mul_nonneg (twistConductorScale_pos d hq).le (rpow_nonneg pi_pos.le _)) (rpow_nonneg hπ.le _),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
        (twistConductorScale_pos d hq).le (rpow_nonneg pi_pos.le _), mul_assoc]
  rw [hQ]
  rw [Fin.prod_univ_add]
  simp only [twistArchWeight, twistArchShift, Fin.val_castAdd, Fin.val_natAdd, Fin.is_lt,
    ite_true, dite_true, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false, dite_false,
    Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    prod_const, card_univ, Fintype.card_fin]
  unfold twistGammaConstant
  push_cast
  ring

private theorem twistChar_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    conj (χ x) = χ⁻¹ x := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · exact (Complex.inv_eq_conj (by simpa only [hx.unit_spec] using χ.unit_norm_eq_one hx.unit)).symm
  · rw [χ.map_nonunit hx, map_zero, inv_zero]

theorem twistGauss_norm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)‖ = √(q : ℝ) := by
  let G := gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)
  have hsum : (∑ j : ZMod q, ZMod.stdAddChar j * χ⁻¹ (-j)) = conj G := by
    unfold G gaussSum
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => ?_)
    have hnorm : ‖ZMod.stdAddChar j‖ = 1 := by simp [ZMod.stdAddChar_apply]
    simp only [Equiv.neg_apply, map_mul, twistChar_conj]
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj hnorm, starRingEnd_self_apply, mul_comm]
  have hdft : 𝓕 (𝓕 (χ : ZMod q → ℂ)) (-1) = (q : ℂ) := by
    rw [ZMod.dft_dft]
    simp
  rw [ZMod.dft_apply] at hdft
  simp only [mul_neg, mul_one, neg_neg, smul_eq_mul, hχ.fourierTransform_eq_inv_mul_gaussSum,
    ← mul_assoc] at hdft
  change (∑ j : ZMod q, ZMod.stdAddChar j * χ⁻¹ (-j) * G) = (q : ℂ) at hdft
  rw [← sum_mul, hsum, mul_comm (conj G), Complex.mul_conj'] at hdft
  apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast hdft

end Selberg
