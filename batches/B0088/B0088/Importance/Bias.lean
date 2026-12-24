module

public import B0088.Entropy.Bias

@[expose] public section

namespace B0088

open Matrix Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isDensityMatrix_diagonal_indicator (z : ι) :
    IsDensityMatrix (diagonal fun g => if g = z then (1 : ℝ) else 0) := by
  refine ⟨PosSemidef.diagonal fun g => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp [trace_diagonal]

theorem isSelfAdjointContraction_diagonal {o : ι → ℝ} (ho : ∀ g, |o g| ≤ 1) :
    IsSelfAdjointContraction (diagonal o) := by
  refine ⟨fun a b => ?_, fun v => ?_⟩
  · by_cases h : a = b
    · rw [h]
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  · simp only [diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_le_sum fun a _ => ?_
    have h1 := ho a
    have h2 : o a ^ 2 ≤ 1 := by
      rw [abs_le] at h1
      nlinarith
    rw [mul_pow]
    nlinarith [sq_nonneg (v a)]

theorem trace_diagonal_mul_indicator (o : ι → ℝ) (z : ι) :
    trace (diagonal o * diagonal fun g => if g = z then (1 : ℝ) else 0) = o z := by
  simp [diagonal_mul_diagonal, trace_diagonal]

theorem sum_sq_bias_le_log_card (n : ℕ) (Z : (Fin n → Bool) → ι)
    (o : Fin n → (Fin n → Bool) → ι → ℝ) (ho : ∀ k σ g, |o k σ g| ≤ 1)
    (hdep : ∀ k σ σ', (∀ j, j < k → σ j = σ' j) → o k σ = o k σ') :
    ∑ k, (uniformMean fun σ => rademacher (σ k) * o k σ (Z σ)) ^ 2 ≤
      4 * Real.log (Fintype.card ι) := by
  have hρ : ∀ σ, IsDensityMatrix (diagonal fun g => if g = Z σ then (1 : ℝ) else 0) :=
    fun σ => isDensityMatrix_diagonal_indicator _
  have h := sum_sq_bias_le_entropy_gap_of_adapted n
    (fun σ => diagonal fun g => if g = Z σ then (1 : ℝ) else 0) hρ
    (fun k σ => diagonal (o k σ)) (fun k σ => isSelfAdjointContraction_diagonal (ho k σ))
    (fun k σ σ' hσ => by rw [hdep k σ σ' hσ])
  simp only [trace_diagonal_mul_indicator] at h
  have h1 := vonNeumannEntropy_le_log_card (isDensityMatrix_uniformMean hρ)
  have h2 : (0 : ℝ) ≤ uniformMean fun σ =>
      vonNeumannEntropy (diagonal fun g => if g = Z σ then (1 : ℝ) else 0) := by
    have := uniformMean_le (F := fun _ => (0 : ℝ)) fun σ => vonNeumannEntropy_nonneg (hρ σ)
    simpa [uniformMean] using this
  linarith

end B0088
