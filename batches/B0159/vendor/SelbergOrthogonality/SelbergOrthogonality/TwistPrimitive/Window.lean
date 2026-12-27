module

public import SelbergOrthogonality.TwistPrimitive.ExplicitFormula
public import SelbergOrthogonality.TwistPrimitive.DigammaLower
public import SelbergOrthogonality.TwistPrimitive.WindowTest

@[expose] public section

noncomputable section

open Complex Complex.Hadamard MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace Selberg.Explicit

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}

lemma integral_shift_scale (f : ℝ → ℝ) (Y : ℝ) {W : ℝ} (hW : 0 < W) :
    ∫ t, f ((t - Y) / W) = W * ∫ u, f u := by
  have h1 := integral_sub_right_eq_self (μ := volume) (fun x => f (x / W)) Y
  rw [h1, Measure.integral_comp_div f W, abs_of_pos hW, smul_eq_mul]

lemma integrable_shift_scale {f : ℝ → ℝ} (hf : Integrable f) (Y : ℝ) {W : ℝ} (hW : 0 < W) :
    Integrable fun t => f ((t - Y) / W) :=
  (hf.comp_div hW.ne').comp_sub_right Y

lemma log_two_le_freq (i : Nat.Primes × ℕ) : Real.log 2 ≤ freq i := by
  unfold freq
  have hp : (2 : ℝ) ≤ (i.1 : ℕ) := by exact_mod_cast i.1.2.two_le
  have hl : Real.log 2 ≤ Real.log (i.1 : ℕ) := Real.log_le_log (by norm_num) hp
  have hk : (1 : ℝ) ≤ ((i.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h0 : 0 ≤ Real.log (i.1 : ℕ) := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  nlinarith

lemma prime_sum_zero {H : ℝ → ℂ} (hH : ∀ ξ : ℝ, Real.log 2 ≤ |ξ| → H ξ = 0)
    (b : ℕ → ℕ → ℂ) :
    ∑' i, cexp (-(freq i / 2 : ℂ)) * (coef b i * H (freq i) + conj (coef b i) * H (-freq i)) =
      0 := by
  have h : ∀ i : Nat.Primes × ℕ,
      cexp (-(freq i / 2 : ℂ)) * (coef b i * H (freq i) + conj (coef b i) * H (-freq i)) = 0 := by
    intro i
    have hf := log_two_le_freq i
    have h2 : 0 ≤ freq i := le_trans (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hf
    rw [hH (freq i) (by rwa [abs_of_nonneg h2]), hH (-freq i) (by rwa [abs_neg, abs_of_nonneg h2])]
    ring
  rw [show (fun i : Nat.Primes × ℕ => cexp (-(freq i / 2 : ℂ)) *
      (coef b i * H (freq i) + conj (coef b i) * H (-freq i))) = fun _ => 0 from funext h,
    tsum_zero]

end Selberg.Explicit
