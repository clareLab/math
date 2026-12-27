module

public import B0149.Controlled.Witness
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0149

open Matrix B0059 B0059.Statements Statements

noncomputable section

theorem omega_pow_three : omega ^ 3 = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem omega_ne_one : omega ≠ 1 := by
  intro h
  rw [omega, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2 : (2 * Real.pi * Complex.I : ℂ) * (1 - 3 * k) = 0 := by linear_combination 3 * hk
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Complex.two_pi_I_ne_zero h3
  · have h4 : ((1 : ℤ) : ℂ) = ((3 * k : ℤ) : ℂ) := by
      push_cast
      linear_combination h3
    have h5 : (1 : ℤ) = 3 * k := Int.cast_injective h4
    omega

theorem omega_sum : 1 + omega + omega ^ 2 = 0 := by
  have h : (omega - 1) * (1 + omega + omega ^ 2) = 0 := by linear_combination omega_pow_three
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr omega_ne_one)

theorem omega_sum_sq : 1 + omega ^ 2 + omega ^ 4 = 0 := by
  linear_combination omega_sum + omega * omega_pow_three

theorem norm_omega : ‖omega‖ = 1 := by
  rw [omega, show (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_omega_pow (k : ℕ) : ‖omega ^ k‖ = 1 := by
  rw [norm_pow, norm_omega, one_pow]

theorem trace_shiftX : shiftX.trace = 0 := by
  simp [Matrix.trace, shiftX]

theorem trace_phaseZ : phaseZ.trace = 1 + omega + omega ^ 2 := by
  simp [Matrix.trace, Fin.sum_univ_three, phaseZ]

theorem shiftX_conjTranspose_mul : shiftXᴴ * shiftX = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, shiftX]

theorem phaseZ_conjTranspose_mul : phaseZᴴ * phaseZ = 1 := by
  rw [phaseZ, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, star_mul_self_eq, norm_omega_pow, one_pow, Complex.ofReal_one]

theorem qutritTargets_unitary (j : Fin 3) : (qutritTargets j)ᴴ * qutritTargets j = 1 := by
  fin_cases j
  · show (1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * 1 = 1
    rw [conjTranspose_one, Matrix.one_mul]
  · exact shiftX_conjTranspose_mul
  · exact phaseZ_conjTranspose_mul

theorem trace_shiftX_conjTranspose_mul_phaseZ : (shiftXᴴ * phaseZ).trace = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, shiftX, phaseZ, Matrix.diagonal_apply]

theorem trace_phaseZ_conjTranspose_mul_shiftX : (phaseZᴴ * shiftX).trace = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, shiftX, phaseZ, Matrix.diagonal_apply]

theorem qutritTargets_orthogonal (j k : Fin 3) (hjk : j ≠ k) :
    ((qutritTargets j)ᴴ * qutritTargets k).trace = 0 := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · show ((1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * shiftX).trace = 0
    rw [conjTranspose_one, Matrix.one_mul, trace_shiftX]
  · show ((1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * phaseZ).trace = 0
    rw [conjTranspose_one, Matrix.one_mul, trace_phaseZ, omega_sum]
  · show (shiftXᴴ * 1).trace = 0
    rw [Matrix.mul_one, trace_conjTranspose, trace_shiftX, star_zero]
  · exact absurd rfl hjk
  · exact trace_shiftX_conjTranspose_mul_phaseZ
  · show (phaseZᴴ * 1).trace = 0
    rw [Matrix.mul_one, trace_conjTranspose, trace_phaseZ, omega_sum, star_zero]
  · exact trace_phaseZ_conjTranspose_mul_shiftX
  · exact absurd rfl hjk

def qutritCombination (p : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := ∑ j, p j • qutritTargets j

def diagCoeff (p : Fin 3 → ℂ) (w : Fin 3) : ℂ := p 0 + p 2 * omega ^ (w : ℕ)

section Entries

variable (p : Fin 3 → ℂ)

theorem qutritCombination_zero_zero : qutritCombination p 0 0 = diagCoeff p 0 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ, diagCoeff]

theorem qutritCombination_zero_one : qutritCombination p 0 1 = 0 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ]

theorem qutritCombination_zero_two : qutritCombination p 0 2 = p 1 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ]

theorem qutritCombination_one_zero : qutritCombination p 1 0 = p 1 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ]

theorem qutritCombination_one_one : qutritCombination p 1 1 = diagCoeff p 1 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ, diagCoeff]

theorem qutritCombination_one_two : qutritCombination p 1 2 = 0 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ]

theorem qutritCombination_two_zero : qutritCombination p 2 0 = 0 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ]

theorem qutritCombination_two_one : qutritCombination p 2 1 = p 1 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ]

theorem qutritCombination_two_two : qutritCombination p 2 2 = diagCoeff p 2 := by
  simp [qutritCombination, qutritTargets, Fin.sum_univ_three, shiftX, phaseZ, diagCoeff]

end Entries

theorem norm_add_mul_sq (a b z : ℂ) (hz : ‖z‖ = 1) :
    ‖a + b * z‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star (b * z)).re := by
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  linear_combination (b.re * b.re + b.im * b.im) * hz'

theorem re_sq_eq (z : ℂ) : z.re ^ 2 = ((z ^ 2).re + ‖z‖ ^ 2) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, show z ^ 2 = z * z from sq z, Complex.mul_re]
  ring

theorem diagCoeff_zero (p : Fin 3 → ℂ) : diagCoeff p 0 = p 0 + p 2 * omega ^ 0 := rfl

theorem diagCoeff_one (p : Fin 3 → ℂ) : diagCoeff p 1 = p 0 + p 2 * omega ^ 1 := rfl

theorem diagCoeff_two (p : Fin 3 → ℂ) : diagCoeff p 2 = p 0 + p 2 * omega ^ 2 := rfl

theorem sum_cross_re (p : Fin 3 → ℂ) :
    (p 0 * star (p 2 * omega ^ 0)).re + (p 0 * star (p 2 * omega ^ 1)).re +
      (p 0 * star (p 2 * omega ^ 2)).re = 0 := by
  rw [← Complex.add_re, ← Complex.add_re,
    show p 0 * star (p 2 * omega ^ 0) + p 0 * star (p 2 * omega ^ 1) +
        p 0 * star (p 2 * omega ^ 2) = p 0 * star (p 2) * star (1 + omega + omega ^ 2) by
      simp only [star_mul', star_add, star_pow, star_one]
      ring,
    omega_sum, star_zero, mul_zero, Complex.zero_re]

theorem cross_re_sq (p : Fin 3 → ℂ) (k : ℕ) :
    (p 0 * star (p 2 * omega ^ k)).re ^ 2 =
      (((p 0 * star (p 2)) ^ 2 * star (omega ^ (2 * k))).re + ‖p 0‖ ^ 2 * ‖p 2‖ ^ 2) / 2 := by
  rw [re_sq_eq]
  have h1 : (p 0 * star (p 2 * omega ^ k)) ^ 2 =
      (p 0 * star (p 2)) ^ 2 * star (omega ^ (2 * k)) := by
    simp only [star_mul', star_pow]
    ring
  have h2 : ‖p 0 * star (p 2 * omega ^ k)‖ ^ 2 = ‖p 0‖ ^ 2 * ‖p 2‖ ^ 2 := by
    rw [norm_mul, norm_star, norm_mul, norm_omega_pow, mul_one, mul_pow]
  rw [h1, h2]

theorem sum_cross_re_sq (p : Fin 3 → ℂ) :
    (p 0 * star (p 2 * omega ^ 0)).re ^ 2 + (p 0 * star (p 2 * omega ^ 1)).re ^ 2 +
      (p 0 * star (p 2 * omega ^ 2)).re ^ 2 = 3 / 2 * (‖p 0‖ ^ 2 * ‖p 2‖ ^ 2) := by
  rw [cross_re_sq, cross_re_sq, cross_re_sq]
  have h : (p 0 * star (p 2)) ^ 2 * star (omega ^ (2 * 0)) +
      (p 0 * star (p 2)) ^ 2 * star (omega ^ (2 * 1)) +
        (p 0 * star (p 2)) ^ 2 * star (omega ^ (2 * 2)) = 0 := by
    rw [show (p 0 * star (p 2)) ^ 2 * star (omega ^ (2 * 0)) +
        (p 0 * star (p 2)) ^ 2 * star (omega ^ (2 * 1)) +
          (p 0 * star (p 2)) ^ 2 * star (omega ^ (2 * 2)) =
        (p 0 * star (p 2)) ^ 2 * star (1 + omega ^ 2 + omega ^ 4) by
      simp only [star_add, star_pow, star_one]
      ring, omega_sum_sq, star_zero, mul_zero]
  have h' := congrArg Complex.re h
  rw [Complex.add_re, Complex.add_re, Complex.zero_re] at h'
  linear_combination h' / 2

theorem sum_norm_diagCoeff_sq (p : Fin 3 → ℂ) :
    ∑ w, ‖diagCoeff p w‖ ^ 2 = 3 * (‖p 0‖ ^ 2 + ‖p 2‖ ^ 2) := by
  rw [Fin.sum_univ_three, diagCoeff_zero, diagCoeff_one, diagCoeff_two,
    norm_add_mul_sq _ _ _ (norm_omega_pow 0), norm_add_mul_sq _ _ _ (norm_omega_pow 1),
    norm_add_mul_sq _ _ _ (norm_omega_pow 2)]
  linear_combination 2 * sum_cross_re p

theorem sum_norm_diagCoeff_sq_sq (p : Fin 3 → ℂ) :
    ∑ w, (‖diagCoeff p w‖ ^ 2) ^ 2 =
      3 * (‖p 0‖ ^ 2 + ‖p 2‖ ^ 2) ^ 2 + 6 * (‖p 0‖ ^ 2 * ‖p 2‖ ^ 2) := by
  rw [Fin.sum_univ_three, diagCoeff_zero, diagCoeff_one, diagCoeff_two,
    norm_add_mul_sq _ _ _ (norm_omega_pow 0), norm_add_mul_sq _ _ _ (norm_omega_pow 1),
    norm_add_mul_sq _ _ _ (norm_omega_pow 2)]
  linear_combination (4 * (‖p 0‖ ^ 2 + ‖p 2‖ ^ 2)) * sum_cross_re p + 4 * sum_cross_re_sq p

theorem sum_norm_gram_sq (p : Fin 3 → ℂ) :
    ∑ i, ∑ k, ‖((qutritCombination p)ᴴ * qutritCombination p) i k‖ ^ 2 =
      3 * (2 * (∑ j, ‖p j‖ ^ 2) ^ 2 - ∑ j, (‖p j‖ ^ 2) ^ 2) := by
  have hS1 := sum_norm_diagCoeff_sq p
  have hS2 := sum_norm_diagCoeff_sq_sq p
  simp only [Fin.sum_univ_three] at hS1 hS2 ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
    qutritCombination_zero_zero, qutritCombination_zero_one, qutritCombination_zero_two,
    qutritCombination_one_zero, qutritCombination_one_one, qutritCombination_one_two,
    qutritCombination_two_zero, qutritCombination_two_one, qutritCombination_two_two,
    star_zero, zero_mul, mul_zero, add_zero, zero_add]
  simp only [star_mul_self_eq]
  simp only [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul,
    norm_star, mul_pow]
  linear_combination hS2 + (4 * ‖p 1‖ ^ 2) * hS1

theorem targetCoeff_qutritCombination (p : Fin 3 → ℂ) (j : Fin 3) :
    targetCoeff qutritTargets (qutritCombination p) j = p j := by
  have h3 : (Fintype.card (Fin 3) : ℂ) ≠ 0 := by norm_num
  rw [targetCoeff, qutritCombination, Matrix.mul_sum, trace_sum, Finset.sum_eq_single j]
  · rw [Matrix.mul_smul, trace_smul, qutritTargets_unitary, Matrix.trace_one, smul_eq_mul,
      mul_div_assoc, div_self h3, mul_one]
  · intro k _ hk
    rw [Matrix.mul_smul, trace_smul, qutritTargets_orthogonal j k (Ne.symm hk), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem frobeniusNormSq_qutritCombination (p : Fin 3 → ℂ) :
    frobeniusNormSq (qutritCombination p) = 3 * ∑ j, ‖p j‖ ^ 2 := by
  have h := frobeniusNormSq_sub_projection qutritTargets_unitary qutritTargets_orthogonal
    (qutritCombination p)
  have e : qutritCombination p - ∑ j, targetCoeff qutritTargets (qutritCombination p) j •
      qutritTargets j = 0 := by
    simp only [targetCoeff_qutritCombination]
    rw [qutritCombination, sub_self]
  have h0 : frobeniusNormSq (0 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by simp [frobeniusNormSq]
  rw [e, h0] at h
  simp only [targetCoeff_qutritCombination, Fintype.card_fin, Nat.cast_ofNat] at h
  linarith

end

end B0149
