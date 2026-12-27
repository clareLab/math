module

public import B0047.Statements.Main

@[expose] public section

namespace B0047

open Matrix

theorem eigen_cases {n : Type} [Fintype n] {ρ : Matrix n n ℂ} {κ : ℝ}
    (hsq : ρ * ρ = (κ : ℂ) • ρ) {v : n → ℂ} (hv : v ≠ 0) {μ : ℝ} (h1 : ρ *ᵥ v = (μ : ℂ) • v) :
    μ = 0 ∨ μ = κ := by
  have h2 : (ρ * ρ) *ᵥ v = ((μ : ℂ) * μ) • v := by
    rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul]
  have h3 : (ρ * ρ) *ᵥ v = ((κ : ℂ) * μ) • v := by
    rw [hsq, Matrix.smul_mulVec, h1, smul_smul]
  have h4 : ((μ : ℂ) * μ - κ * μ) • v = 0 := by
    rw [sub_smul, ← h2, ← h3, sub_self]
  rcases smul_eq_zero.mp h4 with h5 | h5
  · have h6 : ((μ * (μ - κ) : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination h5
    rcases mul_eq_zero.mp (Complex.ofReal_eq_zero.mp h6) with h7 | h7
    · exact Or.inl h7
    · exact Or.inr (sub_eq_zero.mp h7)
  · exact absurd h5 hv

theorem sum_negMulLog_eigenvalues {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) {κ : ℝ} (hsq : ρ * ρ = (κ : ℂ) • ρ) (htr : ρ.trace = 1) :
    ∑ i, Real.negMulLog (hρ.eigenvalues i) = -Real.log κ := by
  have hev : ∀ i, hρ.eigenvalues i = 0 ∨ hρ.eigenvalues i = κ := fun i =>
    eigen_cases hsq ((WithLp.ofLp_eq_zero 2).ne.2 (hρ.eigenvectorBasis.orthonormal.ne_zero i))
      (by
        rw [hρ.mulVec_eigenvectorBasis i]
        ext k
        simp [Complex.real_smul])
  have hsum : ∑ i, hρ.eigenvalues i = 1 := by
    have h := hρ.trace_eq_sum_eigenvalues
    rw [htr] at h
    exact Complex.ofReal_injective (by push_cast; exact h.symm)
  have hterm : ∀ i, Real.negMulLog (hρ.eigenvalues i) = -Real.log κ * hρ.eigenvalues i := by
    intro i
    rcases hev i with h | h
    · rw [h, Real.negMulLog_zero, mul_zero]
    · rw [h, Real.negMulLog]
      ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, hsum, mul_one]

end B0047
