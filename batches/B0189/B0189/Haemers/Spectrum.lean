module

public import B0189.Haemers.Additivity
public import B0189.Haemers.Scalars
public import B0189.Matching.ApproximateRank

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

theorem fractionalHaemersBound_edgeless (K : Type) [Field K] (n : ℕ) :
    fractionalHaemersBound K (edgeless n) = n := by
  have he : ∀ t : ℕ, (0 : ℕ) < t →
      ((1 : Matrix (Fin (edgeless n).n × Fin t) (Fin (edgeless n).n × Fin t) K).rank : ℝ) / t =
        n := by
    intro t ht
    rw [Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      mul_div_cancel_right₀ _ (by positivity : (t : ℝ) ≠ 0)]
    rfl
  refine le_antisymm ((fractionalHaemersBound_le one_pos (isFittingMatrix_one _ 1)).trans_eq
    (he 1 one_pos)) (le_csInf (fractionalHaemersValues_nonempty K _) ?_)
  rintro _ ⟨t, ht, M, hM, rfl⟩
  have h : M = 1 := by
    ext ⟨v, i⟩ ⟨w, j⟩
    by_cases hvw : v = w
    · subst w
      rw [hM.1, Matrix.one_apply]
      simp
    · rw [hM.2 v w hvw]
      simp [hvw]
  rw [h, he t ht]

theorem fractionalHaemersBound_mem_spectrum :
    fractionalHaemersBound ℂ ∈ asymptoticSpectrum IdempotentCohomomorphism :=
  ⟨by simpa using fractionalHaemersBound_edgeless ℂ 1,
    fractionalHaemersBound_disjointUnion ℂ, fractionalHaemersBound_strongProduct ℂ,
    fractionalHaemersMonotone⟩

theorem fractionalHaemersBound_mem_quantumSpectrum :
    fractionalHaemersBound ℂ ∈ asymptoticSpectrum QuantumCohomomorphism := by
  obtain ⟨h, ha, hm, hmono⟩ := fractionalHaemersBound_mem_spectrum
  exact ⟨h, ha, hm, fun G H ⟨d, hd, P, hP, _⟩ => hmono G H ⟨d, hd, P, hP⟩⟩

theorem entanglementAssisted_of_quantum {G H : Graph} (h : QuantumCohomomorphism G H) :
    EntanglementAssisted G H := by
  obtain ⟨d, hd, P, hP, hsa⟩ := h
  refine ⟨d, hd, 1, PosDef.one, P, fun v y => ?_, hP.1, hP.2.2⟩
  have he : (P v y)ᴴ * P v y = P v y := by
    rw [show (P v y)ᴴ = P v y from hsa v y, hP.2.1]
    simp
  exact he ▸ posSemidef_conjTranspose_mul_self (P v y)

theorem entanglementAssistedSpectrum_subset_quantumSpectrum :
    asymptoticSpectrum EntanglementAssisted ⊆ asymptoticSpectrum QuantumCohomomorphism :=
  fun _ ⟨h, ha, hm, hmono⟩ =>
    ⟨h, ha, hm, fun G H hGH => hmono G H (entanglementAssisted_of_quantum hGH)⟩

theorem not_quantum_of_lt {G H : Graph} (h : fractionalHaemersBound ℂ H <
    fractionalHaemersBound ℂ G) : ¬ QuantumCohomomorphism G H :=
  fun hGH => h.not_ge (fractionalHaemersBound_mem_quantumSpectrum.2.2.2 G H hGH)

theorem spectrumSeparation_of_lt {G H : Graph} (hGH : EntanglementAssisted G H)
    (h : fractionalHaemersBound ℂ H < fractionalHaemersBound ℂ G) : SpectrumSeparation := by
  have hn : fractionalHaemersBound ℂ ∉ asymptoticSpectrum EntanglementAssisted :=
    fun hmem => h.not_ge (hmem.2.2.2 G H hGH)
  exact ⟨real_fractionalHaemersBound_eq_complex, fractionalHaemersBound_mem_quantumSpectrum, hn,
    entanglementAssistedSpectrum_subset_quantumSpectrum,
    fun hsub => hn (hsub fractionalHaemersBound_mem_quantumSpectrum)⟩

theorem power_le_of_idempotent {G H : Graph} (hH : 0 < fractionalHaemersBound ℂ H)
    {l j : ℕ} (h : IdempotentCohomomorphism (strongPower G l)
      (strongProduct (strongPower H l) (edgeless j))) :
    (fractionalHaemersBound ℂ G / fractionalHaemersBound ℂ H) ^ l ≤ (j : ℝ) := by
  have hf := fractionalHaemersBound_mem_spectrum
  have hle := hf.2.2.2 _ _ h
  rw [hf.2.2.1, spectralPoint_strongPower hf, spectralPoint_strongPower hf,
    fractionalHaemersBound_edgeless, mul_comm] at hle
  rwa [div_pow, div_le_iff₀ (pow_pos hH l)]

end B0189

end
