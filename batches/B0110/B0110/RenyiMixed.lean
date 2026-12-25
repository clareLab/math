module

public import B0110.RenyiCore
public import B0110.MixedStates
public import B0110.Compression

@[expose] public section

namespace B0110

open Matrix Complex B0042 B0042.Statements Statements
open scoped ComplexOrder ENNReal

noncomputable section

section PowerSumBounds

variable {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] {n : ℕ}

theorem powerSumBound_of_renyi {A : Matrix (Fin n → T) (Fin n → T) ℂ} (hA : A.PosSemidef)
    (hA1 : A.trace = 1) {α : ℝ≥0∞} {h δ : ℝ}
    (htest : if 1 < α then n * (h - δ) ≤ renyiEntropy α A
      else renyiEntropy α A ≤ n * (h + δ)) :
    PowerSumBound A α h δ := by
  refine ⟨fun h1 γ hγ1 hγα => ?_, fun h1 γ hγ0 hγ1 hγα => ?_⟩
  · rw [ite_eq_left h1] at htest
    exact sum_rpow_le_of_renyi_ge hA hA1 h1 htest hγ1 hγα
  · rw [ite_eq_right (not_lt.2 h1.le)] at htest
    exact sum_rpow_le_of_renyi_le hA hA1 h1 htest hγ1 hγ0 hγα

theorem powerSumBound_submatrix {A : Matrix (Fin n → T) (Fin n → T) ℂ}
    {B : Matrix (Fin n → T') (Fin n → T') ℂ} (e : (Fin n → T') ≃ (Fin n → T))
    (hB : B = A.submatrix e e) (hA : A.IsHermitian) {α : ℝ≥0∞} {h δ : ℝ}
    (hT : PowerSumBound A α h δ) : PowerSumBound B α h δ := by
  have hBh : B.IsHermitian := by
    rw [hB]
    exact hA.submatrix e
  have hsum : ∀ γ : ℝ, ∑ i, eigenvalues B i ^ γ = ∑ i, eigenvalues A i ^ γ := fun γ => by
    have hc : B.charpoly = A.charpoly := by
      rw [hB]
      exact charpoly_submatrix A e
    exact sum_eigenvalues_eq_of_charpoly_eq hBh hA hc (· ^ γ)
  refine ⟨fun h1 γ hγ1 hγα => ?_, fun h1 γ hγ0 hγ1 hγα => ?_⟩
  · rw [hsum]
    exact hT.1 h1 γ hγ1 hγα
  · rw [hsum]
    exact hT.2 h1 γ hγ0 hγ1 hγα

end PowerSumBounds

theorem renyi_smoothing_fails : RenyiSmoothingFails := by
  intro κ _ _ d ρ X Y K L α β hρ hK hα hβ hKρ hLρ J DX D δ hJ n σ hσ hX hY
  have hρ1 := hρ.1
  have hψ := unit_referenceVector hρ
  have hKψ := logRatio_referenceVector hρ1 X hKρ
  have hLψ := logBound_referenceVector hρ1 Y hLρ
  have hJψ : (modularCommutator (liftParties X) (liftParties Y)
      (referenceVector (matrixSqrt ρ))).re ≠ 0 := by
    rw [modularCommutator_referenceVector X Y hρ1]
    exact hJ
  obtain ⟨σ', hσ', htr', hm, hov⟩ := exists_purified_lift hρ1 hσ.1
  have htr'' : σ'.trace.re ≤ 1 := by
    rw [htr', hσ.2, Complex.one_re]
  have hpure := pure_state_renyi (liftParties X) (liftParties Y) hψ hK hKψ hLψ hα hβ hJψ hσ'
    htr''
  simp only [modularCommutator_referenceVector X Y hρ1, card_liftParties,
    entropy_referenceVector X hρ1, entropy_referenceVector Y hρ1] at hpure
  have hAX : (marginal X σ).PosSemidef := by
    rw [marginal_eq]
    exact B0031.margOf_posSemidef _ hσ.1
  have hAY : (marginal Y σ).PosSemidef := by
    rw [marginal_eq]
    exact B0031.margOf_posSemidef _ hσ.1
  have hAX1 : (marginal X σ).trace = 1 := by rw [trace_marginal, hσ.2]
  have hAY1 : (marginal Y σ).trace = 1 := by rw [trace_marginal, hσ.2]
  have hTX := powerSumBound_submatrix (liftInEquivPow X n) (hm X) hAX.isHermitian
    (powerSumBound_of_renyi hAX hAX1 hX)
  have hTY := powerSumBound_submatrix (liftInEquivPow Y n) (hm Y) hAY.isHermitian
    (powerSumBound_of_renyi hAY hAY1 hY)
  have h := hpure hTX hTY
  have hov' : star (tpow (referenceVector (matrixSqrt ρ)) n) ⬝ᵥ
      (σ' *ᵥ tpow (referenceVector (matrixSqrt ρ)) n) =
        ((fidelity (tensorPower ρ n) σ ^ 2 : ℝ) : ℂ) := hov
  rw [hov', Complex.ofReal_re] at h
  have hF0 := fidelity_nonneg (tensorPower ρ n) σ
  have he : Real.exp (-(renyiRate K L J α β DX D * n)) ^ 2 =
      Real.exp (-(2 * renyiRate K L J α β DX D * n)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2 : fidelity (tensorPower ρ n) σ ^ 2 ≤
      Real.exp (-(renyiRate K L J α β DX D * n)) ^ 2 := by
    rw [he]
    exact h
  exact (pow_le_pow_iff_left₀ hF0 (Real.exp_pos _).le two_ne_zero).1 h2

end

end B0110
