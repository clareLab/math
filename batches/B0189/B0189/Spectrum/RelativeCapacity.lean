module

public import B0189.Spectrum.Order
public import B0189.Haemers.Capacity

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

variable {φ g : Graph → ℝ} {R : Graph → Graph → Prop}

theorem independenceNumber_le_spectralPoint (h : φ ∈ asymptoticSpectrum R)
    (hc : φ ∈ asymptoticSpectrum ClassicalCohomomorphism) (G : Graph) :
    (independenceNumber R G : ℝ) ≤ φ G := by
  let S := {n | R (edgeless n) G}
  have hub : ∀ n ∈ S, (n : ℝ) ≤ φ G :=
    fun n hn => (spectralPoint_edgeless hc n).ge.trans (h.2.2.2 _ _ hn)
  rcases S.eq_empty_or_nonempty with he | he
  · change (↑(sSup S) : ℝ) ≤ _
    rw [he, show sSup (∅ : Set ℕ) = 0 by simp, Nat.cast_zero]
    exact spectralPoint_nonneg hc G
  have hb : BddAbove S :=
    ⟨⌈φ G⌉₊, fun n hn => by exact_mod_cast (hub n hn).trans (Nat.le_ceil _)⟩
  exact hub _ (Nat.sSup_mem he hb)

theorem shannonCapacity_le_spectralPoint (h : φ ∈ asymptoticSpectrum R)
    (hc : φ ∈ asymptoticSpectrum ClassicalCohomomorphism) (G : Graph) :
    shannonCapacity R G ≤ φ G := by
  refine csSup_le (capacityValues_nonempty _ _) ?_
  rintro _ ⟨n, hn, rfl⟩
  have hle := independenceNumber_le_spectralPoint h hc (strongPower G n)
  rw [spectralPoint_strongPower h] at hle
  exact (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (spectralPoint_nonneg hc G) hn.ne')

theorem relativeCapacity_le_spectralPoint (h : φ ∈ asymptoticSpectrum R)
    (hc : φ ∈ asymptoticSpectrum ClassicalCohomomorphism) (hg : φ ≤ g) (G : Graph) :
    relativeCapacity R g G ≤ φ G := by
  unfold relativeCapacity
  refine csSup_le ⟨_, 1, edgeless 1, one_pos, one_pos, rfl⟩ ?_
  rintro _ ⟨n, C, hn, hC, rfl⟩
  have hle := independenceNumber_le_spectralPoint h hc (strongProduct (strongPower G n) C)
  rw [h.2.2.1, spectralPoint_strongPower h] at hle
  have hgC : 0 < g C := one_pos.trans_le ((one_le_spectralPoint hc hC).trans (hg C))
  have he := (div_le_iff₀ hgC).2 (hle.trans
    (mul_le_mul_of_nonneg_left (hg C) (pow_nonneg (spectralPoint_nonneg hc G) n)))
  exact (Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (spectralPoint_nonneg hc G) hn.ne')

theorem relativeCapacity_mem_lowerBounds (hR : R = ClassicalCohomomorphism ∨
    R = QuantumCohomomorphism) (g : Graph → ℝ) (G : Graph) :
    relativeCapacity R g G ∈ lowerBounds (dominatedValues R g G) := by
  rintro _ ⟨φ, hφ, hle, rfl⟩
  refine relativeCapacity_le_spectralPoint hφ ?_ hle G
  rcases hR with rfl | rfl
  · exact hφ
  · exact quantumSpectrum_subset_classicalSpectrum hφ

theorem relativeCapacity_le_fractionalHaemersBound
    (hg : g = fractionalHaemersBound ℂ ∨ g = haemersBound) (G : Graph) :
    relativeCapacity IdempotentCohomomorphism g G ≤ fractionalHaemersBound ℂ G := by
  refine relativeCapacity_le_spectralPoint fractionalHaemersBound_mem_spectrum
    (quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum) ?_ G
  rcases hg with rfl | rfl
  · exact le_rfl
  · exact fractionalHaemersBound_le_haemersBound

end B0189

end
