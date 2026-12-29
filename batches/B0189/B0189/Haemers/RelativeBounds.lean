module

public import B0189.Haemers.RelativeCode

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {R : Graph → Graph → Prop} {g : Graph → ℝ} {G : Graph}

theorem classical_le_quantum : ClassicalCohomomorphism ≤ QuantumCohomomorphism :=
  fun _ _ h => quantumCohomomorphism_of_classical h

theorem quantum_le_idempotent : QuantumCohomomorphism ≤ IdempotentCohomomorphism := by
  rintro G H ⟨d, hd, P, hp, _⟩
  exact ⟨d, hd, P, hp⟩

theorem independenceNumber_mem_of_bounds (hl : ClassicalCohomomorphism ≤ R)
    (hu : R ≤ IdempotentCohomomorphism) (G : Graph) :
    R (edgeless (independenceNumber R G)) G := by
  let S := {n | R (edgeless n) G}
  have hs : S.Nonempty :=
    ⟨0, hl _ _ ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  have hb : BddAbove S := by
    refine ⟨⌈fractionalHaemersBound ℂ G⌉₊, fun n hn => ?_⟩
    have h := fractionalHaemersMonotone _ _ (hu _ _ hn)
    rw [fractionalHaemersBound_edgeless] at h
    exact_mod_cast h.trans (Nat.le_ceil _)
  exact Nat.sSup_mem hs hb

theorem independenceNumber_le_of_bounds (hl : ClassicalCohomomorphism ≤ R)
    (hu : R ≤ IdempotentCohomomorphism) (G : Graph) :
    independenceNumber ClassicalCohomomorphism G ≤ independenceNumber R G := by
  let S := {n | R (edgeless n) G}
  have hb : BddAbove S := by
    refine ⟨⌈fractionalHaemersBound ℂ G⌉₊, fun n hn => ?_⟩
    have h := fractionalHaemersMonotone _ _ (hu _ _ hn)
    rw [fractionalHaemersBound_edgeless] at h
    exact_mod_cast h.trans (Nat.le_ceil _)
  exact le_csSup hb (hl _ _ (independenceNumber_mem_of_bounds le_rfl (hl.trans hu) G))

def relativeValues (R : Graph → Graph → Prop) (g : Graph → ℝ) (G : Graph) : Set ℝ :=
  {x | ∃ (n : ℕ) (C : Graph), 0 < n ∧ 0 < C.n ∧
    x = ((independenceNumber R (strongProduct (strongPower G n) C) : ℝ) / g C) ^ (n : ℝ)⁻¹}

theorem relativeValues_nonempty (R : Graph → Graph → Prop) (g : Graph → ℝ) (G : Graph) :
    (relativeValues R g G).Nonempty :=
  ⟨_, 1, edgeless 1, one_pos, one_pos, rfl⟩

theorem relativeValues_bddAbove (hl : ClassicalCohomomorphism ≤ R)
    (hu : R ≤ IdempotentCohomomorphism) (hg : fractionalHaemersBound ℂ ≤ g) (G : Graph) :
    BddAbove (relativeValues R g G) := by
  have hf := fractionalHaemersBound_mem_spectrum
  have hs := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  refine ⟨fractionalHaemersBound ℂ G, ?_⟩
  rintro _ ⟨k, C, hk, hc, rfl⟩
  have hp := one_pos.trans_le ((one_le_spectralPoint hs hc).trans (hg C))
  have hm := fractionalHaemersMonotone _ _ (hu _ _
    (independenceNumber_mem_of_bounds hl hu (strongProduct (strongPower G k) C)))
  rw [fractionalHaemersBound_edgeless, hf.2.2.1, spectralPoint_strongPower hf] at hm
  have hle := (div_le_iff₀ hp).mpr (hm.trans (mul_le_mul_of_nonneg_left (hg C)
    (pow_nonneg (fractionalHaemersBound_nonneg _ _) k)))
  exact (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (fractionalHaemersBound_nonneg ℂ G) hk.ne')

theorem relativeCapacity_nonneg (hl : ClassicalCohomomorphism ≤ R)
    (hu : R ≤ IdempotentCohomomorphism) (hg : fractionalHaemersBound ℂ ≤ g) (G : Graph) :
    0 ≤ relativeCapacity R g G := by
  obtain ⟨x, hx⟩ := relativeValues_nonempty R g G
  refine le_trans ?_ (le_csSup (relativeValues_bddAbove hl hu hg G) hx)
  obtain ⟨n, C, _, _, rfl⟩ := hx
  have : 0 ≤ g C := (fractionalHaemersBound_nonneg _ _).trans (hg C)
  positivity

end B0189

end
