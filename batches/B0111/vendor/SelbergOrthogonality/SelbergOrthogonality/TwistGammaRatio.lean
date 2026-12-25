module

public import SelbergOrthogonality.ComplexStirlingShift
public import SelbergOrthogonality.TwistGammaFactor
public import SelbergOrthogonality.Line

@[expose] public section

noncomputable section
open Finset Real
open scoped ComplexConjugate

namespace Selberg

private theorem gamma_scaled_ratio_norm {P : ℝ} (hP : 0 < P) (z : ℂ) (b : ℝ) :
    ‖((P:ℂ)^(-z)*Complex.Gamma z)/((P:ℂ)^(-(z+b))*Complex.Gamma (z+b))‖ =
      P^b*‖Complex.Gamma z/Complex.Gamma (z+b)‖ := by
  rw [mul_div_mul_comm, Complex.norm_mul, ← Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hP.ne'),
    Complex.norm_cpow_eq_rpow_re_of_pos hP]
  congr 2
  simp

private theorem twistDiscreteShift_ge (d L : ℕ) (j : Fin (d/2)) : (L:ℝ) ≤ twistDiscreteShift d L j := by
  have h : 2*L+1 ≤ twistDiscreteWeight d L j := by unfold twistDiscreteWeight; omega
  have h' : (2:ℝ)*(L:ℝ)+1 ≤ twistDiscreteWeight d L j := by exact_mod_cast h
  unfold twistDiscreteShift
  linarith

private theorem gamma_ratio_complex_factor {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ d L (j : Fin (d/2)) (t : ℝ), 1 ≤ L →
      ‖Complex.Gammaℂ (line a t + (twistDiscreteShift d L j : ℂ)) /
        Complex.Gammaℂ (line (1-a) t + (twistDiscreteShift d L j : ℂ))‖ ≤
          C*((L:ℝ)+|t|)^(-(1-2*a)) := by
  let b := 1-2*a
  have hb : 0 ≤ b := by unfold b; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  obtain ⟨K,hK,hest⟩ := complexGamma_ratio_le ha hb hb'
  refine ⟨(2*π)^b*K*(2:ℝ)^b, by positivity, ?_⟩
  intro d L j t hL
  let z := line a t + (twistDiscreteShift d L j:ℂ)
  have hshift : line (1-a) t + (twistDiscreteShift d L j:ℂ) = z+b := by unfold z b line; push_cast; ring
  have hz : z.re = a+twistDiscreteShift d L j := by simp [z, Complex.add_re]
  have hz' : z.im = t := by simp [z, Complex.add_im]
  have hZ : ((L:ℝ)+|t|)/2 ≤ ‖z‖ := by
    have h₁ := Complex.re_le_norm z
    rw [hz] at h₁
    have h₂ := Complex.abs_im_le_norm z
    rw [hz'] at h₂
    linarith [twistDiscreteShift_ge d L j]
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hbound : ‖z‖^(-b) ≤ (2:ℝ)^b*((L:ℝ)+|t|)^(-b) := by
    have hp : 0 < ((L:ℝ)+|t|)/2 := by positivity
    refine (rpow_le_rpow_of_nonpos hp hZ (neg_nonpos.mpr hb)).trans_eq ?_
    rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  change ‖Complex.Gammaℂ z / _‖ ≤ (2*π)^b*K*2^b*((L:ℝ)+|t|)^(-b)
  simp only [hshift, Complex.Gammaℂ_def, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
  have he : (2:ℂ)*(π:ℂ) = ((2*π:ℝ):ℂ) := by rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [he, gamma_scaled_ratio_norm (by positivity : 0 < 2*π)]
  calc
    _ ≤ (2*π)^b*(K*‖z‖^(-b)) := by
      gcongr
      apply hest
      rw [hz]
      linarith [twistDiscreteShift_nonneg d L j]
    _ ≤ (2*π)^b*(K*((2:ℝ)^b*((L:ℝ)+|t|)^(-b))) := by gcongr
    _ = _ := by ring

private theorem gamma_ratio_real_factor {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (t : ℝ),
      ‖Complex.Gammaℝ (line a t + e) / Complex.Gammaℝ (line (1-a) t + e)‖ ≤
        C*(1+|t|)^(-(1/2-a)) := by
  let b := 1/2-a
  have hb : 0 ≤ b := by unfold b; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  obtain ⟨K,hK,hest⟩ := complexGamma_ratio_le (half_pos ha) hb hb'
  refine ⟨π^b*K*(a/4)^(-b), by positivity, ?_⟩
  intro e t
  let z := (line a t + e)/2
  have hz : z.re = (a+e)/2 := by simp [z, Complex.add_re]
  have hz' : z.im = t/2 := by simp [z, Complex.add_im]
  have hzL : a/2 ≤ z.re := by rw [hz]; linarith [Nat.cast_nonneg (α := ℝ) e]
  have hzT : |t|/2 ≤ ‖z‖ := by simpa [hz', abs_div] using Complex.abs_im_le_norm z
  have hzN : (a/4)*(1+|t|) ≤ ‖z‖ := by
    have h₁ := hzL.trans (Complex.re_le_norm z)
    have h₂ := mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (abs_nonneg t)
    linarith
  have hs : (line (1-a) t + e)/2 = z+b := by unfold z b line; push_cast; ring
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, neg_div, neg_div, hs]
  change ‖((π:ℂ)^(-z)*Complex.Gamma z)/((π:ℂ)^(-(z+b))*Complex.Gamma (z+b))‖ ≤ _
  rw [gamma_scaled_ratio_norm pi_pos]
  calc
    _ ≤ π^b*(K*‖z‖^(-b)) := by gcongr; exact hest z hzL
    _ ≤ π^b*(K*(((a/4)*(1+|t|))^(-b))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (by positivity) hzN (neg_nonpos.mpr hb)) hK.le) (by positivity)
    _ = _ := by rw [mul_rpow (by positivity : 0 ≤ a/4) (by positivity)]; ring

theorem twistGamma_ratio_bound (d : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ L e : ℕ, 1 ≤ L → ∀ t : ℝ,
      ‖twistGamma d L e (line a t) / twistGamma d L e (1-line a t)‖ ≤
      C*(1+|t|)^(-((d%2:ℕ):ℝ)*(1/2-a))*((L:ℝ)+|t|)^(-2*((d/2:ℕ):ℝ)*(1/2-a)) := by
  obtain ⟨A,hA,hR⟩ := gamma_ratio_real_factor ha ha'
  obtain ⟨B,hB,hC⟩ := gamma_ratio_complex_factor ha ha'
  refine ⟨A^(d%2)*B^(d/2), by positivity, fun L e hL t => ?_⟩
  have he : 1-line a t = conj (line (1-a) t) := by
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  rw [he, twistGamma_conj, Complex.norm_div, Complex.norm_conj, ← Complex.norm_div]
  unfold twistGamma
  rw [mul_div_mul_comm, Complex.norm_mul, ← div_pow, Complex.norm_pow, ← Finset.prod_div_distrib, norm_prod]
  let c := 1/2-a
  have hP : (∏ j : Fin (d/2), ‖Complex.Gammaℂ (line a t + (twistDiscreteShift d L j:ℂ)) /
      Complex.Gammaℂ (line (1-a) t + (twistDiscreteShift d L j:ℂ))‖) ≤
      (B*((L:ℝ)+|t|)^(-(1-2*a)))^(d/2) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := (univ : Finset (Fin (d/2)))) (fun _ _ => norm_nonneg _)
        (fun j _ => hC d L j t hL)
  change _ ≤ A^(d%2)*B^(d/2)*(1+|t|)^(-((d%2:ℕ):ℝ)*c)*((L:ℝ)+|t|)^(-2*((d/2:ℕ):ℝ)*c)
  calc
    _ ≤ (A*(1+|t|)^(-c))^(d%2)*(B*((L:ℝ)+|t|)^(-(1-2*a)))^(d/2) := by
      gcongr
      exact hR e t
    _ = _ := by
      rw [mul_pow, mul_pow, ← rpow_natCast ((1+|t|)^(-c)), ← rpow_natCast (((L:ℝ)+|t|)^(-(1-2*a))),
        ← rpow_mul (by positivity), ← rpow_mul (by positivity)]
      rw [show -c*((d%2:ℕ):ℝ) = -((d%2:ℕ):ℝ)*c by ring,
        show -(1-2*a)*((d/2:ℕ):ℝ) = -2*((d/2:ℕ):ℝ)*c by unfold c; ring]
      ring

end Selberg
