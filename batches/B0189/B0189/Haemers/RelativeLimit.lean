module

public import B0189.Haemers.ConversionRate

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Filter Topology

variable {R : Graph → Graph → Prop} {g : Graph → ℝ}

def auxiliaryValues (R : Graph → Graph → Prop) (g : Graph → ℝ) (G : Graph) : Set ℝ :=
  {x | ∃ H : Graph, 0 < H.n ∧ x = (independenceNumber R (strongProduct G H) : ℝ) / g H}

theorem auxiliaryValues_bound (hl : ClassicalCohomomorphism ≤ R)
    (hu : R ≤ IdempotentCohomomorphism) (hg : fractionalHaemersBound ℂ ≤ g) (G : Graph) :
    conversionRate {0} G ∈ upperBounds (auxiliaryValues R g G) := by
  rintro _ ⟨H, hc, rfl⟩
  have he := code_le_conversionRate (show ({0} : Set ℕ).Nonempty from ⟨0, rfl⟩) hc
    (hu _ _ (independenceNumber_mem_of_bounds hl hu (strongProduct G H)))
  have hb : BddAbove (conversionValues G {0}) := ⟨_, conversionValues_bdd G {0}⟩
  have hp : 0 ≤ conversionRate {0} G := le_csSup hb (Or.inl rfl)
  have hs := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  exact (div_le_iff₀ (one_pos.trans_le ((one_le_spectralPoint hs hc).trans (hg H)))).mpr
    (he.trans (mul_le_mul_of_nonneg_left (hg H) hp))

theorem relativeCapacity_limit (hl : ClassicalCohomomorphism ≤ R)
    (hu : R ≤ IdempotentCohomomorphism) (hg : fractionalHaemersBound ℂ ≤ g)
    (hh : g ≤ haemersBound) (G : Graph) (hG : 0 < G.n) :
    Tendsto (fun k : ℕ => sSup (auxiliaryValues R g (strongPower G k)) ^ (k : ℝ)⁻¹) atTop
      (𝓝 (relativeCapacity R g G)) := by
  rw [relativeCapacity_eq_of_bounds hl hu hg hh]
  refine rate_limit (u := fun D => sSup (auxiliaryValues R g D)) hG ?_ ?_
  · intro D H hc m hm
    have hs := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
    have hp := one_pos.trans_le ((one_le_spectralPoint hs hc).trans (hg H))
    have hle := (classicalCode_le_independenceNumber hm).trans
      (independenceNumber_le_of_bounds hl hu _)
    have hb : BddAbove (auxiliaryValues R g D) := ⟨_, auxiliaryValues_bound hl hu hg D⟩
    refine le_trans ?_ (le_csSup hb ⟨H, hc, rfl⟩)
    exact div_le_div₀ (by positivity) (by exact_mod_cast hle) hp (hh H)
  · intro D
    refine le_trans ?_ (conversionRate_le {0} D)
    exact csSup_le (show (auxiliaryValues R g D).Nonempty from ⟨_, edgeless 1, one_pos, rfl⟩)
      fun _ hx => auxiliaryValues_bound hl hu hg D hx

end B0189

end
