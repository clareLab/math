module

public import B0110.MixedStates
public import B0110.Compression
public import B0110.Typical

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section TensorPower

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem trace_tensorPower (ρ : Matrix V V ℂ) (n : ℕ) :
    (tensorPower ρ n).trace = ρ.trace ^ n := by
  calc (tensorPower ρ n).trace = ∑ x : Fin n → V, ∏ k, ρ (x k) (x k) := rfl
    _ = ∏ _k : Fin n, ∑ y, ρ y y := (Fintype.prod_sum fun (_ : Fin n) y => ρ y y).symm
    _ = ρ.trace ^ n := Fin.prod_const n _

theorem posSemidef_tensorPower {ρ : Matrix V V ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    (tensorPower ρ n).PosSemidef := by
  have he := isOrthonormalEigenbasis_eigenvectorBasis hρ.isHermitian
  have hP := isOrthonormalEigenbasis_tensorPower he n
  rw [eq_sum_eigen hP]
  exact posSemidef_sum_ofReal_smul _
    (fun J => Finset.prod_nonneg fun k _ => hρ.eigenvalues_nonneg (J k)) _

theorem log_bound_of_logRatio {τ : Matrix V V ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    {K : ℝ} (hK : ∀ j k, eigenvalues τ j ≠ 0 → eigenvalues τ k ≠ 0 →
      Real.log (eigenvalues τ j) - Real.log (eigenvalues τ k) ≤ K) :
    ∀ j, eigenvalues τ j ≠ 0 → -Real.log (eigenvalues τ j) ≤ K + Real.log (Fintype.card V) := by
  intro j hj
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  obtain ⟨k, hk⟩ : ∃ k, 1 / (Fintype.card V : ℝ) ≤ eigenvalues τ k := by
    by_contra h
    simp only [not_exists, not_le] at h
    have h1 : ∑ k, eigenvalues τ k < ∑ _k : V, 1 / (Fintype.card V : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨j, Finset.mem_univ j⟩ fun k _ => h k
    rw [sum_eigenvalues_eq_one hτ.isHermitian hτ1, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one_div_cancel hcard.ne'] at h1
    exact lt_irrefl _ h1
  have hkpos : 0 < eigenvalues τ k := lt_of_lt_of_le (by positivity) hk
  have h1 := hK k j hkpos.ne' hj
  have h2 : Real.log (1 / (Fintype.card V : ℝ)) ≤ Real.log (eigenvalues τ k) :=
    Real.log_le_log (by positivity) hk
  rw [one_div, Real.log_inv] at h2
  linarith

end TensorPower

section Compression

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem posSemidef_reducedMatrix (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosSemidef) : (reducedMatrix S ρ).PosSemidef :=
  B0031.margOf_posSemidef (idxEquiv S) hρ

theorem trace_reducedMatrix (S : Finset κ) (ρ : Matrix (Idx d) (Idx d) ℂ) :
    (reducedMatrix S ρ).trace = ρ.trace :=
  B0031.trace_margOf (idxEquiv S) ρ

theorem exists_typical_compression {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : IsDensityMatrix ρ)
    (S : Finset κ) {LS δ ε : ℝ}
    (hL : ∀ j, eigenvalues (reducedMatrix S ρ) j ≠ 0 →
      -Real.log (eigenvalues (reducedMatrix S ρ) j) ≤ LS)
    (hδ : 0 < δ) (hε : 0 < ε) (n : ℕ)
    (hn : Real.exp (-(n * δ ^ 2 / (2 * (1 + LS) ^ 2))) ≤ ε ^ 2 / 2) :
    ∃ ω : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ,
      IsSubnormalized ω ∧ purifiedDistance (tensorPower ρ n) ω ≤ ε ∧
      purifiedDistance (tensorPower (reducedMatrix S ρ) n) (marginal S ω) ≤ ε ∧
      MinEntropyGE (marginal S ω) (n * (vonNeumannEntropy (reducedMatrix S ρ) - δ)) := by
  have hτ := posSemidef_reducedMatrix S hρ.1
  have hτ1 : (reducedMatrix S ρ).trace = 1 := by rw [trace_reducedMatrix, hρ.2]
  obtain ⟨P, hPh, hPP, hmin, hlow, hup⟩ := typical_projection hτ hτ1 hL hδ n
  have hR := posSemidef_tensorPower hρ.1 n
  have hR1 : (tensorPower ρ n).trace = 1 := by rw [trace_tensorPower, hρ.2, one_pow]
  have hT := posSemidef_tensorPower hτ n
  have hT1 : (tensorPower (reducedMatrix S ρ) n).trace = 1 := by
    rw [trace_tensorPower, hτ1, one_pow]
  have hQh := isHermitian_liftLeft (piProdEquiv (idxEquiv S) n) hPh
  have hQQ := liftLeft_mul_self (piProdEquiv (idxEquiv S) n) hPP
  have hω := posSemidef_compression hR hQh
  have hmarg : marginal S (liftLeft (piProdEquiv (idxEquiv S) n) P * tensorPower ρ n *
      liftLeft (piProdEquiv (idxEquiv S) n) P) =
      P * tensorPower (reducedMatrix S ρ) n * P := by
    rw [marginal_liftLeft, marginal_tensorPower]
  have htrω : (liftLeft (piProdEquiv (idxEquiv S) n) P * tensorPower ρ n *
      liftLeft (piProdEquiv (idxEquiv S) n) P).trace =
      (P * tensorPower (reducedMatrix S ρ) n).trace := by
    rw [← trace_marginal S, hmarg, trace_compression _ hPP]
  have hF : fidelity (tensorPower ρ n) (liftLeft (piProdEquiv (idxEquiv S) n) P *
      tensorPower ρ n * liftLeft (piProdEquiv (idxEquiv S) n) P) =
      (P * tensorPower (reducedMatrix S ρ) n).trace.re := by
    rw [fidelity_compression hR hQh hQQ, ← trace_compression _ hQQ, htrω]
  have hFm : fidelity (tensorPower (reducedMatrix S ρ) n)
      (P * tensorPower (reducedMatrix S ρ) n * P) =
      (P * tensorPower (reducedMatrix S ρ) n).trace.re :=
    fidelity_compression hT hPh hPP
  have hnn : 0 ≤ (P * tensorPower (reducedMatrix S ρ) n).trace.re := by
    rw [← trace_compression _ hPP]
    exact (B0031.trace_real (posSemidef_compression hT hPh)).2
  have hp0 : 0 ≤ 1 - (P * tensorPower (reducedMatrix S ρ) n).trace.re := by linarith
  have hp1 : 1 - (P * tensorPower (reducedMatrix S ρ) n).trace.re ≤ 1 := by linarith
  have hpε : 1 - (P * tensorPower (reducedMatrix S ρ) n).trace.re ≤ ε ^ 2 / 2 := by linarith
  refine ⟨liftLeft (piProdEquiv (idxEquiv S) n) P * tensorPower ρ n *
    liftLeft (piProdEquiv (idxEquiv S) n) P, ⟨hω, ?_⟩, ?_, ?_, ?_⟩
  · rw [htrω]
    exact hup
  · exact purifiedDistance_le_of_fidelity hR1 hω hp0 hp1 hpε hε.le (by rw [hF]; linarith)
  · rw [hmarg]
    exact purifiedDistance_le_of_fidelity hT1 (posSemidef_compression hT hPh) hp0 hp1 hpε hε.le
      (by rw [hFm]; linarith)
  · unfold MinEntropyGE
    rw [hmarg]
    exact hmin

end Compression

theorem one_shot_smoothing_fails :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (ρ : Matrix (Idx d) (Idx d) ℂ)
      (X Y : Finset κ) (K L : ℝ), IsDensityMatrix ρ → 0 < K →
      (∀ j k, eigenvalues (reducedMatrix X ρ) j ≠ 0 → eigenvalues (reducedMatrix X ρ) k ≠ 0 →
        Real.log (eigenvalues (reducedMatrix X ρ) j) -
          Real.log (eigenvalues (reducedMatrix X ρ) k) ≤ K) →
      (∀ j, eigenvalues (reducedMatrix Y ρ) j ≠ 0 →
        -Real.log (eigenvalues (reducedMatrix Y ρ) j) ≤ L) →
      let J := (mixedModularCommutator X Y ρ).re
      let DX := Fintype.card (IdxIn d X)
      let D := Fintype.card (IdxIn d Y)
      let t₀ := t0 K L J DX D
      let Δ := Delta K L J DX D
      let δ := gap K t₀ Δ D
      let c := decayRate K t₀ Δ D
      J ≠ 0 → ∀ (ε g : ℝ) (n : ℕ), 0 < ε → 0 ≤ g → g < 1 →
        Real.exp (-(n * δ ^ 2 / (2 * (1 + (K + Real.log DX)) ^ 2))) ≤ ε ^ 2 / 2 →
        Real.exp (-(n * δ ^ 2 / (2 * (1 + L) ^ 2))) ≤ ε ^ 2 / 2 →
        Real.exp (-(c * n / 2)) < Real.sqrt (1 - g ^ 2) →
        (∀ S ∈ ({X, Y} : Finset (Finset κ)), ∃ ω : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ,
          IsSubnormalized ω ∧ purifiedDistance (tensorPower ρ n) ω ≤ ε ∧
          purifiedDistance (tensorPower (reducedMatrix S ρ) n) (marginal S ω) ≤ ε ∧
          MinEntropyGE (marginal S ω) (n * (vonNeumannEntropy (reducedMatrix S ρ) - δ))) ∧
        ¬ ∃ σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ, IsSubnormalized σ ∧
          purifiedDistance (tensorPower ρ n) σ ≤ g ∧
          MinEntropyGE (marginal X σ) (n * (vonNeumannEntropy (reducedMatrix X ρ) - δ)) ∧
          MinEntropyGE (marginal Y σ) (n * (vonNeumannEntropy (reducedMatrix Y ρ) - δ)) := by
  intro κ _ _ d ρ X Y K L hρ hK hKρ hLρ J DX D t₀ Δ δ c hJ ε g n hε hg0 hg1 hnX hnY hc
  have hρ1 := hρ.1
  have hψ := unit_referenceVector hρ
  have hKψ := logRatio_referenceVector hρ1 X hKρ
  have hLψ := logBound_referenceVector hρ1 Y hLρ
  have hJψ : (modularCommutator (liftParties X) (liftParties Y)
      (referenceVector (matrixSqrt ρ))).re ≠ 0 := by
    rw [modularCommutator_referenceVector X Y hρ1]
    exact hJ
  obtain ⟨ht₀, hΔ, -⟩ :=
    entropy_drop_of_commutator (liftParties X) (liftParties Y) hψ hK hKψ hLψ hJψ
  rw [modularCommutator_referenceVector X Y hρ1, card_liftParties, card_liftParties] at ht₀ hΔ
  have hDpos : 0 < D := by
    have h := card_pos_of_unit (idxEquiv (liftParties Y)) hψ
    rwa [card_liftParties] at h
  have hδ : 0 < δ := half_pos (gamma_pos hK ht₀ hΔ hDpos)
  refine ⟨fun S hS => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hS with hSX | hSY
    · subst hSX
      have hτ := posSemidef_reducedMatrix S hρ1
      have hτ1 : (reducedMatrix S ρ).trace = 1 := by rw [trace_reducedMatrix, hρ.2]
      exact exists_typical_compression hρ S (log_bound_of_logRatio hτ hτ1 hKρ) hδ hε n hnX
    · rw [Finset.mem_singleton] at hSY
      subst hSY
      exact exists_typical_compression hρ S hLρ hδ hε n hnY
  · rintro ⟨σ, ⟨hσ, hσtr⟩, hdist, hX, hY⟩
    obtain ⟨-, hmix2⟩ := mixed_smoothing_fails κ d ρ X Y K hρ hK hKρ
    obtain ⟨-, hmix⟩ := hmix2 L hLρ
    have hup := hmix hJ n σ hσ hσtr (Or.inr hX) (Or.inr hY)
    have hR1 : (tensorPower ρ n).trace = 1 := by rw [trace_tensorPower, hρ.2, one_pow]
    have hlow := fidelity_ge_of_purifiedDistance hR1 hσ hdist
    exact absurd (hlow.trans hup) (not_le.2 hc)

end

end B0110
