module

public import B0189.Spectrum.Comparison
public import B0189.Spectrum.PowerProduct

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {R : Graph → Graph → Prop} {g : Graph → ℝ} {G : Graph}

theorem classicalSpectrum_of_order (hr : R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism) :
    asymptoticSpectrum R ⊆ asymptoticSpectrum ClassicalCohomomorphism := by
  rcases hr with rfl | rfl
  · exact Set.Subset.rfl
  · exact quantumSpectrum_subset_classicalSpectrum

theorem relativeValues_bdd_of_spectralPoint
    (hr : R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism)
    (hg : g ∈ asymptoticSpectrum R) (G : Graph) : BddAbove (relativeValues R g G) := by
  have hs := classicalSpectrum_of_order hr hg
  refine ⟨g G, ?_⟩
  rintro _ ⟨n, C, hn, hc, rfl⟩
  have h := independenceNumber_le_spectralPoint hg hs (strongProduct (strongPower G n) C)
  rw [hg.2.2.1, spectralPoint_strongPower hg] at h
  have hp := one_pos.trans_le (one_le_spectralPoint hs hc)
  have he := (div_le_iff₀ hp).mpr h
  exact (Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (spectralPoint_nonneg hs G) hn.ne')

theorem shannonCapacity_le_mul_relativeCapacity
    (hr : R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism)
    (hg : g ∈ asymptoticSpectrum R) (G C : Graph) (hc : 0 < C.n) :
    shannonCapacity R (strongProduct G C) ≤ relativeCapacity R g G * g C := by
  have hs := classicalSpectrum_of_order hr hg
  have hp := one_pos.trans_le (one_le_spectralPoint hs hc)
  refine csSup_le (capacityValues_nonempty _ _) ?_
  rintro _ ⟨n, hn, rfl⟩
  have hpow : 0 < (strongPower C n).n := by rw [order_strongPower]; positivity
  have he : ((independenceNumber R (strongProduct (strongPower G n) (strongPower C n)) : ℝ) /
      g (strongPower C n)) ^ (n : ℝ)⁻¹ ≤ relativeCapacity R g G :=
    le_csSup (relativeValues_bdd_of_spectralPoint hr hg G) ⟨n, strongPower C n, hn, hpow, rfl⟩
  rw [spectralPoint_strongPower hg, Real.div_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast hp.le hn.ne', div_le_iff₀ hp] at he
  refine le_trans (Real.rpow_le_rpow (by positivity) ?_ (by positivity : 0 ≤ (n : ℝ)⁻¹)) he
  exact_mod_cast independenceNumber_power_product hr G C n

theorem relativeMinimum_of_capacity
    (hr : R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism)
    (hcap : ∀ D, ∃ ψ ∈ asymptoticSpectrum R, ψ D ≤ shannonCapacity R D)
    (hg : g ∈ asymptoticSpectrum R) (G : Graph) :
    IsLeast (dominatedValues R g G) (relativeCapacity R g G) := by
  have hs := classicalSpectrum_of_order hr
  have hb : 0 ≤ relativeCapacity R g G := by
    obtain ⟨x, hx⟩ := relativeValues_nonempty R g G
    refine le_trans ?_ (le_csSup (relativeValues_bdd_of_spectralPoint hr hg G) hx)
    obtain ⟨n, C, _, _, rfl⟩ := hx
    have := spectralPoint_nonneg (hs hg) C
    positivity
  obtain ⟨c, hc, he⟩ := exists_least_dominatedValue hs hg G
  suffices c ≤ relativeCapacity R g G by rwa [he.antisymm this]
  by_contra! hlt
  have hG : 0 < G.n := by
    have hle := (hc.2 (show g G ∈ dominatedValues R g G from ⟨g, hg, le_rfl, rfl⟩)).trans
      (spectralPoint_le_order (hs hg) G)
    exact_mod_cast hb.trans_lt (hlt.trans_le hle)
  obtain ⟨t, ht, ht'⟩ := exists_between hlt
  obtain ⟨C, hC, hu⟩ := exists_graph_of_lt_minimum hs hg hG hb ht
    (fun ψ hψ hle => ht'.trans_le (hc.2 ⟨ψ, hψ, hle, rfl⟩))
  obtain ⟨ψ, hψ, hle⟩ := hcap (strongProduct G C)
  exact (hu ψ hψ).not_ge (hle.trans (shannonCapacity_le_mul_relativeCapacity hr hg G C hC))

theorem relativeSpectrum_of_capacity
    (hcap : ∀ R, R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism →
      ∀ D, ∃ ψ ∈ asymptoticSpectrum R, ψ D ≤ shannonCapacity R D) :
    RelativeSpectrum ∧ RelativeHaemers :=
  relativeSpectrum_of_minima (fun R hr _ hg => relativeMinimum_of_capacity hr (hcap R hr) hg)

end B0189

end
