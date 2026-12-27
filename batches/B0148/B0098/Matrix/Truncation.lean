module

public import B0098.Matrix.Clipping

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem posSemidef_one_sub_mul_conjTranspose_of_isometry {U : Matrix ι κ ℂ} (hU : Uᴴ * U = 1) :
    (1 - U * Uᴴ).PosSemidef := by
  have hP : U * Uᴴ * (U * Uᴴ) = U * Uᴴ := by
    rw [show U * Uᴴ * (U * Uᴴ) = U * (Uᴴ * U) * Uᴴ by simp only [Matrix.mul_assoc], hU,
      Matrix.mul_one]
  have e : (1 - U * Uᴴ)ᴴ * (1 - U * Uᴴ) = 1 - U * Uᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
    abel
  have h := posSemidef_conjTranspose_mul_self (1 - U * Uᴴ)
  rwa [e] at h

omit [DecidableEq ι] in
theorem trace_mul_diagonal_mul_conjTranspose {U : Matrix ι κ ℂ} (hU : Uᴴ * U = 1) (d : κ → ℝ) :
    (U * diagonal (fun k => (d k : ℂ)) * Uᴴ).trace.re = ∑ k, d k := by
  rw [trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_mul_diagonal_mul_conjTranspose (U : Matrix ι κ ℂ) {d : κ → ℝ}
    (hd : ∀ k, 0 ≤ d k) : (U * diagonal (fun k => (d k : ℂ)) * Uᴴ).PosSemidef :=
  (posSemidef_diagonal_iff.mpr fun k => Complex.zero_le_real.mpr (hd k)).mul_mul_conjTranspose_same
    U

theorem exists_truncation (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (μ : κ → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (hμ1 : ∑ k, μ k ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    ∃ Γ : Matrix ι ι ℂ, Subnormalised Γ ∧ (c • (1 : Matrix ι ι ℂ) - Γ).PosSemidef ∧
      traceDistance (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) Γ ≤
        ∑ k, if c < μ k then μ k else 0 := by
  have hd : ∀ k, 0 ≤ (if μ k ≤ c then μ k else 0) := fun k => by
    split_ifs
    · exact hμ k
    · exact le_rfl
  refine ⟨U * diagonal (fun k => ((if μ k ≤ c then μ k else 0 : ℝ) : ℂ)) * Uᴴ,
    ⟨posSemidef_mul_diagonal_mul_conjTranspose U hd, ?_⟩, ?_, ?_⟩
  · rw [trace_mul_diagonal_mul_conjTranspose hU]
    refine (Finset.sum_le_sum fun k _ => ?_).trans hμ1
    split_ifs
    · exact le_rfl
    · exact hμ k
  · have hD : c • (1 : Matrix κ κ ℂ) -
        diagonal (fun k => ((if μ k ≤ c then μ k else 0 : ℝ) : ℂ)) =
        diagonal (fun k => ((c - if μ k ≤ c then μ k else 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    have e : c • (1 : Matrix ι ι ℂ) -
        U * diagonal (fun k => ((if μ k ≤ c then μ k else 0 : ℝ) : ℂ)) * Uᴴ =
        c • (1 - U * Uᴴ) +
          U * diagonal (fun k => ((c - if μ k ≤ c then μ k else 0 : ℝ) : ℂ)) * Uᴴ := by
      rw [← hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        smul_sub]
      abel
    rw [e]
    refine ((posSemidef_one_sub_mul_conjTranspose_of_isometry hU).smul hc).add
      (posSemidef_mul_diagonal_mul_conjTranspose U fun k => ?_)
    split_ifs with h
    · linarith
    · linarith
  · have hf : ∀ k, ((μ k : ℝ) : ℂ) - ((if μ k ≤ c then μ k else 0 : ℝ) : ℂ) =
        ((if c < μ k then μ k else 0 : ℝ) : ℂ) := fun k => by
      by_cases h : μ k ≤ c
      · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), sub_self, Complex.ofReal_zero]
      · rw [ite_eq_right h, ite_eq_left (not_le.mp h), Complex.ofReal_zero, sub_zero]
    have hdiff : U * diagonal (fun k => (μ k : ℂ)) * Uᴴ -
        U * diagonal (fun k => ((if μ k ≤ c then μ k else 0 : ℝ) : ℂ)) * Uᴴ =
        U * diagonal (fun k => ((if c < μ k then μ k else 0 : ℝ) : ℂ)) * Uᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      simp only [hf]
    have hpos : (U * diagonal (fun k => ((if c < μ k then μ k else 0 : ℝ) : ℂ)) * Uᴴ).PosSemidef :=
      posSemidef_mul_diagonal_mul_conjTranspose U fun k => by
        split_ifs
        · exact hμ k
        · exact le_rfl
    have hη : 0 ≤ ∑ k, (if c < μ k then μ k else 0) := Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact hμ k
      · exact le_rfl
    rw [traceDistance, hdiff, traceNorm_of_posSemidef hpos, ← Complex.sub_re, ← trace_sub, hdiff,
      trace_mul_diagonal_mul_conjTranspose hU, abs_of_nonneg hη]
    linarith

theorem posSemidef_smul_one_sub_of_smoothMinEntropy_le (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1)
    (μ : κ → ℝ) (hμ : ∀ k, 0 ≤ μ k) (hμ1 : ∑ k, μ k ≤ 1) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hη : 2 * ∑ k, (if c < μ k then μ k else 0) ≤ ε ^ 2) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    (h : smoothMinEntropy ε (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) ≤ minEntropy σ) :
    (c • (1 : Matrix ι ι ℂ) - σ).PosSemidef := by
  obtain ⟨Γ, hΓ, hΓc, hΔ⟩ := exists_truncation U hU μ hμ hμ1 hc
  have hω : Subnormalised (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) :=
    ⟨posSemidef_mul_diagonal_mul_conjTranspose U hμ, by
      rw [trace_mul_diagonal_mul_conjTranspose hU]; exact hμ1⟩
  have hP : purifiedDistance (U * diagonal (fun k => (μ k : ℂ)) * Uᴴ) Γ ≤ ε :=
    (purifiedDistance_le_sqrt hω hΓ).trans
      ((Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hε.le))
  exact (smoothing_operator_form ι ε _ σ hω hσ).mp h Γ hΓ hP c hΓc

end B0098
