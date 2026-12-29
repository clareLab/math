module

public import B0178.Flock.CharacteristicSet
public import B0178.Representation.LinearShape

@[expose] public section

noncomputable section

namespace B0178

variable {α : Type} [Fintype α] [DecidableEq α] {M : Matroid α}

theorem linearCharacteristicSet_subset_inter (hE : M.E = Set.univ) :
    linearCharacteristicSet M ⊆ algebraicCharacteristicSet M ∩ algebraicCharacteristicSet M✶ :=
  fun _ hc => ⟨linearCharacteristicSet_subset_algebraicCharacteristicSet M hc,
    linearCharacteristicSet_subset_algebraicCharacteristicSet M✶
      (by rw [linearCharacteristicSet_dual hE]; exact hc)⟩

theorem hasCharacteristicSets_constraints {l s t f : Set ℕ} (hE : M.E = Set.univ)
    (h : HasCharacteristicSets M l s t f) :
    l ⊆ s ∩ t ∧ s \ {0} ⊆ f ∧ f ⊆ primes ∧ (0 ∈ l ↔ 0 ∈ s) ∧ (0 ∈ s ↔ 0 ∈ t) ∧
      (0 ∉ l → l.Finite) ∧ (0 ∈ l → (insert 0 primes \ l).Finite) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨linearCharacteristicSet_subset_inter hE,
    algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet M,
    flockCharacteristicSet_subset M, (zero_mem_algebraicCharacteristicSet_iff M).symm,
    (zero_mem_algebraicCharacteristicSet_dual_iff hE).symm, linearCharacteristicSet_finite hE,
    linearCharacteristicSet_cofinite hE⟩

theorem finite_subset_primes_of_hasCharacteristicSets {c : Set ℕ} (hE : M.E = Set.univ)
    (h : HasCharacteristicSets M c c c c) : c.Finite ∧ c ⊆ primes := by
  obtain ⟨-, -, hf, -, -, hfin, -⟩ := hasCharacteristicSets_constraints hE h
  exact ⟨hfin fun h0 => Nat.not_prime_zero (hf h0), hf⟩

theorem zero_mem_iff_of_algebraicCharacteristicSet_pair {s t : Set ℕ}
    (h : ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ algebraicCharacteristicSet M = s ∧
      algebraicCharacteristicSet M.dual = t) : (0 ∈ s ↔ 0 ∈ t) := by
  obtain ⟨n, M, hE, rfl, rfl⟩ := h
  exact (zero_mem_algebraicCharacteristicSet_dual_iff hE).symm

end B0178
