module

public import B0184.Ratios.Regular

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



theorem spectral_of_quadratic {S : A → B → ℝ} {s : ℝ}
    (h : ∀ f : A → ℝ, (∑ j, (∑ i, S i j * f i) ^ 2) ≤ s * ∑ i, f i ^ 2) :
    SpectralBound S s := by
  intro f g
  let v := fun j => ∑ i, (S i j : ℂ) * f i
  have he : ∑ j, ‖v j‖ ^ 2 ≤ s * ∑ i, ‖f i‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, v, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, sum_add_distrib, ← sq, mul_add]
    exact add_le_add (h (fun i => (f i).re)) (h (fun i => (f i).im))
  have e : complexForm S f g = ∑ j, v j * g j := by
    rw [complexForm, sum_comm]
    simp only [v, sum_mul]
  rw [e]
  have hu := norm_sum_le univ (fun j => v j * g j)
  simp only [norm_mul] at hu
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  exact (sum_mul_sq_le_sq_mul_sq (s := univ) (fun j => ‖v j‖) (fun j => ‖g j‖)).trans
    (mul_le_mul_of_nonneg_right he (by positivity))

theorem spectral_sum {I : Type} (L : Finset I) (S : I → A → B → ℝ) {s : ℝ}
    (h : ∀ i, SpectralBound (S i) s) :
    SpectralBound (fun a b => ∑ i ∈ L, S i a b) ((L.card : ℝ) ^ 2 * s) := by
  intro f g
  have he : complexForm (fun a b => ∑ i ∈ L, S i a b) f g =
      ∑ i ∈ L, complexForm (S i) f g := by
    simp only [complexForm, Complex.ofReal_sum, sum_mul]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hu := sum_mul_sq_le_sq_mul_sq (s := L) (fun _ => (1 : ℝ))
    (fun i => ‖complexForm (S i) f g‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hu
  have ht := sum_le_sum (s := L) fun i _ => h i f g
  rw [sum_const, nsmul_eq_mul] at ht
  exact hu.trans ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans_eq (by ring))

theorem gram_expansion (S : A → B → ℝ) (f : A → ℝ) :
    ∑ j, (∑ i, S i j * f i) ^ 2 =
      ∑ i, ∑ k, (∑ j, S i j * S k j) * f i * f k := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

end Ratios

end B0184
