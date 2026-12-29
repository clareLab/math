module

public import B0189.Haemers.RelativeBounds

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {R : Graph → Graph → Prop} {g : Graph → ℝ}

theorem relativeCapacity_eq_of_bounds (hl : ClassicalCohomomorphism ≤ R)
    (hu : R ≤ IdempotentCohomomorphism) (hg : fractionalHaemersBound ℂ ≤ g)
    (hh : g ≤ haemersBound) (G : Graph) :
    relativeCapacity R g G = relativeCapacity ClassicalCohomomorphism haemersBound G := by
  have hs := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hb := relativeCapacity_nonneg le_rfl (hl.trans hu) (hg.trans hh) G
  apply le_antisymm
  · refine csSup_le (relativeValues_nonempty R g G) ?_
    rintro _ ⟨k, C, hk, hc, rfl⟩
    have hm := relativeCode_of_resolution hk (hu _ _
      (independenceNumber_mem_of_bounds hl hu (strongProduct (strongPower G k) C)))
    have hp := one_pos.trans_le ((one_le_spectralPoint hs hc).trans (hg C))
    have hle := (div_le_iff₀ hp).mpr
      (hm.trans (mul_le_mul_of_nonneg_left (hg C) (pow_nonneg hb k)))
    exact (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast hb hk.ne')
  · refine csSup_le (relativeValues_nonempty ClassicalCohomomorphism haemersBound G) ?_
    rintro _ ⟨k, C, hk, hc, rfl⟩
    have hp := one_pos.trans_le ((one_le_spectralPoint hs hc).trans (hg C))
    have hp' := hp.trans_le (hh C)
    have hm : (independenceNumber ClassicalCohomomorphism
        (strongProduct (strongPower G k) C) : ℝ) ≤
        independenceNumber R (strongProduct (strongPower G k) C) := by
      exact_mod_cast independenceNumber_le_of_bounds hl hu _
    have hle := div_le_div₀ (by positivity) hm hp (hh C)
    exact (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans
      (le_csSup (relativeValues_bddAbove hl hu hg G) ⟨k, C, hk, hc, rfl⟩)

theorem relativeCapacity_eq_classical (G : Graph) (R : Graph → Graph → Prop) (g : Graph → ℝ)
    (hr : R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism)
    (hc : g = fractionalHaemersBound ℂ ∨ g = haemersBound) :
    relativeCapacity R g G =
      relativeCapacity ClassicalCohomomorphism (fractionalHaemersBound ℂ) G := by
  have hl : ClassicalCohomomorphism ≤ R := by
    rcases hr with rfl | rfl
    · exact le_rfl
    · exact classical_le_quantum
  have hu : R ≤ IdempotentCohomomorphism := by
    rcases hr with rfl | rfl
    · exact classical_le_quantum.trans quantum_le_idempotent
    · exact quantum_le_idempotent
  have hf : fractionalHaemersBound ℂ ≤ haemersBound := fractionalHaemersBound_le_haemersBound
  have hg : fractionalHaemersBound ℂ ≤ g ∧ g ≤ haemersBound := by
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, hf⟩
    · exact ⟨hf, le_rfl⟩
  exact (relativeCapacity_eq_of_bounds hl hu hg.1 hg.2 G).trans
    (relativeCapacity_eq_of_bounds le_rfl (hl.trans hu) le_rfl hf G).symm

end B0189

end
