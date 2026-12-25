module

public import B0110.ReferenceSystem

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Purification

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem exists_purified_lift {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : ρ.PosSemidef) {n : ℕ}
    {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ} (hσ : σ.PosSemidef) :
    ∃ σ' : Matrix (Fin n → Idx (withReference d)) (Fin n → Idx (withReference d)) ℂ,
      σ'.PosSemidef ∧ σ'.trace = σ.trace ∧
      (∀ S : Finset κ, marginal (liftParties S) σ' =
        (marginal S σ).submatrix (liftInEquivPow S n) (liftInEquivPow S n)) ∧
      star (tensorPow (referenceVector (matrixSqrt ρ)) n) ⬝ᵥ
          (σ' *ᵥ tensorPow (referenceVector (matrixSqrt ρ)) n) =
        ((fidelity (tensorPower ρ n) σ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨B, hB, htr⟩ := exists_purification_fidelity (tensorPower ρ n) hσ
  refine ⟨vecMulVec (referenceVectorPow B) (star (referenceVectorPow B)),
    posSemidef_vecMulVec_self_star _, ?_, fun S => ?_, ?_⟩
  · rw [trace_vecMulVec, dotProduct_comm, dotProduct_referenceVectorPow, trace_mul_comm, hB]
  · rw [marginal_referenceVectorPow, hB]
  · have h : star (referenceVectorPow B) ⬝ᵥ tensorPow (referenceVector (matrixSqrt ρ)) n =
        (fidelity (tensorPower ρ n) σ : ℂ) := by
      rw [tensorPow_referenceVector, dotProduct_referenceVectorPow, ← matrixSqrt_tensorPower hρ,
        htr]
    have h' : star (tensorPow (referenceVector (matrixSqrt ρ)) n) ⬝ᵥ referenceVectorPow B =
        (fidelity (tensorPower ρ n) σ : ℂ) := by
      rw [← star_star (referenceVectorPow B), star_dotProduct_star, h, star_complex_ofReal]
    rw [star_dotProduct_vecMulVec_mulVec, h, h', ← Complex.ofReal_mul, sq]

theorem fidelity_le_of_pure {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : ρ.PosSemidef) {X Y : Finset κ}
    {n : ℕ} {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ} (hσ : σ.PosSemidef)
    (htr : σ.trace.re ≤ 1) {RX RY c : ℝ} (hbX : MarginalBound X σ RX)
    (hbY : MarginalBound Y σ RY)
    (h : ∀ σ' : Matrix (Fin n → Idx (withReference d)) (Fin n → Idx (withReference d)) ℂ,
      σ'.PosSemidef → σ'.trace.re ≤ 1 → MarginalBound (liftParties X) σ' RX →
      MarginalBound (liftParties Y) σ' RY →
      (star (tensorPow (referenceVector (matrixSqrt ρ)) n) ⬝ᵥ
        (σ' *ᵥ tensorPow (referenceVector (matrixSqrt ρ)) n)).re ≤ Real.exp (-(c * n))) :
    fidelity (tensorPower ρ n) σ ≤ Real.exp (-(c * n / 2)) := by
  obtain ⟨σ', hσ', htr', hm, hov⟩ := exists_purified_lift hρ hσ
  have h1 := h σ' hσ' (by rw [htr']; exact htr)
    (marginalBound_of_eq_submatrix _ (hm X) hbX) (marginalBound_of_eq_submatrix _ (hm Y) hbY)
  rw [hov, Complex.ofReal_re] at h1
  have he : Real.exp (-(c * n / 2)) ^ 2 = Real.exp (-(c * n)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2 : fidelity (tensorPower ρ n) σ ^ 2 ≤ Real.exp (-(c * n / 2)) ^ 2 := by
    rw [he]
    exact h1
  calc fidelity (tensorPower ρ n) σ ≤ |fidelity (tensorPower ρ n) σ| := le_abs_self _
    _ = Real.sqrt (fidelity (tensorPower ρ n) σ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (Real.exp (-(c * n / 2)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.exp (-(c * n / 2)) := Real.sqrt_sq (Real.exp_pos _).le

theorem unit_referenceVector {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : IsDensityMatrix ρ) :
    star (referenceVector (matrixSqrt ρ)) ⬝ᵥ referenceVector (matrixSqrt ρ) = 1 := by
  rw [dotProduct_referenceVector, (isHermitian_matrixSqrt ρ).eq, matrixSqrt_mul_self hρ.1, hρ.2]

theorem logRatio_referenceVector {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : ρ.PosSemidef)
    (S : Finset κ) {K : ℝ}
    (hK : ∀ j k, eigenvalues (reducedMatrix S ρ) j ≠ 0 → eigenvalues (reducedMatrix S ρ) k ≠ 0 →
      Real.log (eigenvalues (reducedMatrix S ρ) j) -
        Real.log (eigenvalues (reducedMatrix S ρ) k) ≤ K) :
    ∀ j k, eigval (liftParties S) (referenceVector (matrixSqrt ρ)) j ≠ 0 →
      eigval (liftParties S) (referenceVector (matrixSqrt ρ)) k ≠ 0 →
      Real.log (eigval (liftParties S) (referenceVector (matrixSqrt ρ)) j) -
        Real.log (eigval (liftParties S) (referenceVector (matrixSqrt ρ)) k) ≤ K := by
  intro j k hj hk
  obtain ⟨j', hj'⟩ := exists_eigenvalue_of_eigval S hρ j
  obtain ⟨k', hk'⟩ := exists_eigenvalue_of_eigval S hρ k
  rw [← hj'] at hj
  rw [← hk'] at hk
  rw [← hj', ← hk']
  exact hK j' k' hj hk

theorem logBound_referenceVector {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : ρ.PosSemidef)
    (S : Finset κ) {L : ℝ}
    (hL : ∀ j, eigenvalues (reducedMatrix S ρ) j ≠ 0 →
      -Real.log (eigenvalues (reducedMatrix S ρ) j) ≤ L) :
    ∀ j, eigval (liftParties S) (referenceVector (matrixSqrt ρ)) j ≠ 0 →
      -Real.log (eigval (liftParties S) (referenceVector (matrixSqrt ρ)) j) ≤ L := by
  intro j hj
  obtain ⟨k, hk⟩ := exists_eigenvalue_of_eigval S hρ j
  rw [← hk] at hj ⊢
  exact hL k hj

end Purification

theorem mixed_smoothing_fails : MixedSmoothingFails := by
  intro κ _ _ d ρ X Y K hρ hK hKρ D
  have hρ1 := hρ.1
  have hψ := unit_referenceVector hρ
  have hKψ := logRatio_referenceVector hρ1 X hKρ
  have hDY : Fintype.card (IdxIn (withReference d) (liftParties Y)) = D := card_liftParties Y
  have hDX : Fintype.card (IdxIn (withReference d) (liftParties X)) =
      Fintype.card (IdxIn d X) := card_liftParties X
  refine ⟨fun t₀ Δ hΔ hdrop n σ hσ htr hbX hbY => ?_, fun L hL => ?_⟩
  · refine fidelity_le_of_pure hρ1 hσ htr hbX hbY fun σ' hσ' htr' hbX' hbY' => ?_
    have hdrop' : entropy (liftParties Y)
        (flow (liftParties X) (referenceVector (matrixSqrt ρ)) t₀) ≤
        entropy (liftParties Y) (referenceVector (matrixSqrt ρ)) - Δ := by
      rw [entropy_flow_referenceVector X Y hρ1, entropy_referenceVector Y hρ1]
      exact hdrop
    have hbX'' : MarginalBound (liftParties X) σ'
        (entropy (liftParties X) (referenceVector (matrixSqrt ρ)) -
          gap K t₀ Δ (Fintype.card (IdxIn (withReference d) (liftParties Y)))) := by
      rw [entropy_referenceVector X hρ1, hDY]
      exact hbX'
    have hbY'' : MarginalBound (liftParties Y) σ'
        (entropy (liftParties Y) (referenceVector (matrixSqrt ρ)) -
          gap K t₀ Δ (Fintype.card (IdxIn (withReference d) (liftParties Y)))) := by
      rw [entropy_referenceVector Y hρ1, hDY]
      exact hbY'
    have h := overlap_le_of_entropy_drop (Option κ) (withReference d)
      (referenceVector (matrixSqrt ρ)) (liftParties X) (liftParties Y) K t₀ Δ hψ hK hKψ hΔ
      hdrop' n σ' hσ' htr' hbX'' hbY''
    rw [hDY] at h
    exact h.2.2
  · intro J t₀ Δ
    have hcomm := overlap_le_of_modular_commutator (Option κ) (withReference d)
      (referenceVector (matrixSqrt ρ)) (liftParties X) (liftParties Y) K L hψ hK hKψ
      (logBound_referenceVector hρ1 Y hL)
    simp only [modularCommutator_referenceVector X Y hρ1, hDX, hDY,
      entropy_referenceVector X hρ1, entropy_referenceVector Y hρ1] at hcomm
    refine ⟨hcomm.1, fun hJ n σ hσ htr hbX hbY => ?_⟩
    refine fidelity_le_of_pure hρ1 hσ htr hbX hbY fun σ' hσ' htr' hbX' hbY' => ?_
    exact (hcomm.2 hJ n σ' hσ' htr' hbX' hbY').2.2

end

end B0110
