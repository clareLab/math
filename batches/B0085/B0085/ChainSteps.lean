module

public import B0085.Filter
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0085

open Matrix Statements
open scoped ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem re_trace_mul_conj_sub_le {P Γ A : Matrix ι ι ℂ} (hP : (1 - Pᴴ * P).PosSemidef)
    (hΓ : (1 - Γᴴ * Γ).PosSemidef) (hA : frobeniusNorm A = 1) :
    (P * (Γ * (A * Aᴴ) * Γᴴ - A * Aᴴ)).trace.re ≤ 2 * frobeniusNorm ((1 - Γ) * A) := by
  have e : P * (Γ * (A * Aᴴ) * Γᴴ - A * Aᴴ) =
      -((P * Γ * A) * ((1 - Γ) * A)ᴴ) - P * ((1 - Γ) * A) * Aᴴ := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have h2 : frobeniusNorm (P * Γ * A) ≤ 1 := by
    rw [Matrix.mul_assoc, ← hA]
    exact (frobeniusNorm_mul_le_left hP _).trans (frobeniusNorm_mul_le_left hΓ _)
  have h1 : ‖((P * Γ * A) * ((1 - Γ) * A)ᴴ).trace‖ ≤ frobeniusNorm ((1 - Γ) * A) := by
    have h := norm_trace_mul_le (P * Γ * A) ((1 - Γ) * A)ᴴ
    rw [frobeniusNorm_conjTranspose] at h
    nlinarith [frobeniusNorm_nonneg ((1 - Γ) * A), frobeniusNorm_nonneg (P * Γ * A)]
  have h3 : ‖(P * ((1 - Γ) * A) * Aᴴ).trace‖ ≤ frobeniusNorm ((1 - Γ) * A) := by
    have h := norm_trace_mul_le (P * ((1 - Γ) * A)) Aᴴ
    rw [frobeniusNorm_conjTranspose, hA, mul_one] at h
    exact h.trans (frobeniusNorm_mul_le_left hP _)
  rw [e, trace_sub, trace_neg, Complex.sub_re, Complex.neg_re]
  have h4 := abs_le.mp (Complex.abs_re_le_norm ((P * Γ * A * ((1 - Γ) * A)ᴴ).trace))
  have h5 := abs_le.mp (Complex.abs_re_le_norm ((P * ((1 - Γ) * A) * Aᴴ).trace))
  linarith [h4.1, h5.1]

theorem frobeniusNorm_cfc_sqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace.re = 1) :
    frobeniusNorm (hρ.1.cfc Real.sqrt) = 1 := by
  have h := frobeniusNorm_sq_eq_re_trace' (hρ.1.cfc Real.sqrt)
  rw [cfc_sqrt_mul_conjTranspose hρ, h1] at h
  nlinarith [frobeniusNorm_nonneg (hρ.1.cfc Real.sqrt)]

theorem one_sub_le_fidelity {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h1 : ρ.trace.re = 1) (h2 : σ.trace.re ≤ 1) {ε : ℝ} (hP : purifiedDistance ρ σ ≤ ε) :
    1 - ε ^ 2 ≤ fidelity ρ σ := by
  have hF := fidelity_sq_ge_of_purifiedDistance_le h1 hP
  have hF0 := fidelity_nonneg hρ hσ
  have hF1 : fidelity ρ σ ^ 2 ≤ 1 := by
    have h := fidelity_sq_le hρ hσ
    rw [h1, one_mul] at h
    linarith
  nlinarith

theorem re_trace_mul_sub_le_of_purifiedDistance {ρ σ P : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h1 : ρ.trace.re = 1) (h2 : σ.trace.re ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : purifiedDistance ρ σ ≤ ε) (hP : P.PosSemidef) (hP1 : (1 - Pᴴ * P).PosSemidef) :
    (P * (ρ - σ)).trace.re ≤ 2 * Real.sqrt 2 * ε := by
  obtain ⟨T, hT, htr⟩ := exists_trace_eq_fidelity hσ (hρ.1.cfc Real.sqrt)
  rw [cfc_sqrt_mul_conjTranspose hρ] at htr
  set A := hρ.1.cfc Real.sqrt with hAdef
  set B := hσ.1.cfc Real.sqrt * T with hB
  set N := A - B with hN
  have hAA : A * Aᴴ = ρ := cfc_sqrt_mul_conjTranspose hρ
  have hA1 : frobeniusNorm A = 1 := frobeniusNorm_cfc_sqrt hρ h1
  have hBB : (B * Bᴴ).trace.re ≤ 1 := (re_trace_le_of_posSemidef_sub hT).trans h2
  have hAB : (Aᴴ * B).trace = (fidelity ρ σ : ℂ) := by
    rw [hB, ← Matrix.mul_assoc]
    exact htr
  have hF := one_sub_le_fidelity hρ hσ h1 h2 hd
  have hN2 : frobeniusNorm N ^ 2 ≤ 2 * ε ^ 2 := by
    rw [frobeniusNorm_sq_eq_re_trace, hN, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, trace_sub, trace_sub, trace_sub]
    have e1 : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
      rw [← trace_conjTranspose (Aᴴ * B), conjTranspose_mul Aᴴ B, conjTranspose_conjTranspose]
    have e2 : (Aᴴ * A).trace.re = 1 := by
      rw [← frobeniusNorm_sq_eq_re_trace, hA1, one_pow]
    have e3 : (Bᴴ * B).trace.re ≤ 1 := by
      rw [← frobeniusNorm_sq_eq_re_trace, frobeniusNorm_sq_eq_re_trace']
      exact hBB
    rw [e1, hAB]
    simp only [Complex.sub_re, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re]
    nlinarith
  have hN1 : frobeniusNorm N ≤ Real.sqrt 2 * ε := by
    have hs : (Real.sqrt 2 * ε) ^ 2 = 2 * ε ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [frobeniusNorm_nonneg N, mul_nonneg (Real.sqrt_nonneg 2) hε]
  have hρσ : (P * (ρ - σ)).trace.re ≤ (P * (A * Aᴴ - B * Bᴴ)).trace.re := by
    have h := re_trace_nonneg_of_mul hP hT
    rw [hAA]
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
    rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re]
    linarith
  have e : P * (A * Aᴴ - B * Bᴴ) =
      (P * A) * Nᴴ + P * N * Aᴴ - P * (N * Nᴴ) := by
    rw [hN, conjTranspose_sub]
    noncomm_ring
  have hPA : frobeniusNorm (P * A) ≤ 1 := (frobeniusNorm_mul_le_left hP1 A).trans hA1.le
  have h3 : ‖((P * A) * Nᴴ).trace‖ ≤ frobeniusNorm N := by
    have h := norm_trace_mul_le (P * A) Nᴴ
    rw [frobeniusNorm_conjTranspose] at h
    nlinarith [frobeniusNorm_nonneg N, frobeniusNorm_nonneg (P * A)]
  have h4 : ‖(P * N * Aᴴ).trace‖ ≤ frobeniusNorm N := by
    have h := norm_trace_mul_le (P * N) Aᴴ
    rw [frobeniusNorm_conjTranspose, hA1, mul_one] at h
    exact h.trans (frobeniusNorm_mul_le_left hP1 N)
  have h5 : 0 ≤ (P * (N * Nᴴ)).trace.re :=
    re_trace_nonneg_of_mul hP (posSemidef_self_mul_conjTranspose N)
  rw [e, trace_sub, trace_add, Complex.sub_re, Complex.add_re] at hρσ
  have h6 := Complex.re_le_norm ((P * A * Nᴴ).trace)
  have h7 := Complex.re_le_norm ((P * N * Aᴴ).trace)
  have h8 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

end B0085
