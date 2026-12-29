module

public import B0181.Flock.DualCharacteristicSet
public import B0181.Spectra.BasisRelations
public import B0178.NecessaryConditions

@[expose] public section

open B0178

namespace B0181

variable {α : Type} [Fintype α] [DecidableEq α]

def matroidRelations (M : Matroid α) : Set (BasisRelations α) :=
  basisRelations M '' {ν | IsMatroidValuation M ν}

theorem flockCharacteristicSet_eq_biUnion (M : Matroid α) :
    flockCharacteristicSet M = ⋃ s ∈ matroidRelations M, relationSpectrum s := by
  ext p
  simp only [Set.mem_iUnion, matroidRelations, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hp
    have hprime := hp.1
    have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨L, _, _, _, σ, ν, c, hν, hc, h⟩ := mem_flockCharacteristicSet_iff_finite.mp hp
    rw [satisfiesMatrixCriterion_iff, satisfiesMatrixEquations_iff_exchange] at h
    exact ⟨_, ⟨ν, hν, rfl⟩, hprime, L, inferInstance, inferInstance, inferInstance,
      σ, ν, c, mem_relationModule M ν, hc, h⟩
  · rintro ⟨_, ⟨ν, hν, rfl⟩, hp, L, _, _, _, σ, μ, c, hμ, hc, h⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ρ, hρ, H⟩ := exists_matrixCriterion_of_relations hν hμ h
    exact mem_flockCharacteristicSet_of_finite_matrixCriterion hρ hc H

theorem isExistentialSpectrum_flockCharacteristicSet (M : Matroid α) :
    IsExistentialSpectrum (flockCharacteristicSet M) := by
  rw [flockCharacteristicSet_eq_biUnion]
  exact isExistentialSpectrum_biUnion (Set.toFinite _) fun s _ =>
    isExistentialSpectrum_relationSpectrum s

theorem isExistentialSpectrum_of_flock {s : Set ℕ}
    (h : ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ flockCharacteristicSet M = s) :
    IsExistentialSpectrum s := by
  obtain ⟨n, M, -, rfl⟩ := h
  exact isExistentialSpectrum_flockCharacteristicSet M

theorem constraints_of_positive_characteristics {M : Matroid α} {l s t f : Set ℕ}
    (hE : M.E = Set.univ) (hs : s ⊆ primes) (ht : t ⊆ primes)
    (h : HasCharacteristicSets M l s t f) :
    l.Finite ∧ l ⊆ s ∩ t ∧ s ∪ t ⊆ f ∧ f ⊆ primes ∧ IsExistentialSpectrum f := by
  obtain ⟨hl, ha, hf, hz, -, hfin, -⟩ := hasCharacteristicSets_constraints hE h
  have hn : 0 ∉ s := fun he => Nat.not_prime_zero (hs he)
  refine ⟨hfin (mt hz.mp hn), hl, Set.union_subset ?_ ?_, hf, ?_⟩
  · exact fun p hp => ha ⟨hp, (show p.Prime from hs hp).ne_zero⟩
  · rw [← h.2.2.1, ← h.2.2.2]
    intro p hp
    have hp' : p.Prime := ht (h.2.2.1 ▸ hp)
    exact algebraicCharacteristicSet_dual_diff_zero_subset_flock hE ⟨hp, hp'.ne_zero⟩
  · rw [← h.2.2.2]
    exact isExistentialSpectrum_flockCharacteristicSet _

end B0181
