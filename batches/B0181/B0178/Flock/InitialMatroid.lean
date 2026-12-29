module

public import B0178.Flock.Duality
public import B0178.NecessaryConditions

@[expose] public section

noncomputable section

namespace B0178

variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem ringChar_mem_linearCharacteristicSetOfBases {L : Type} [Field L]
    (W : Submodule L (α → L)) {𝓑 : Set (Finset α)}
    (h : ∀ B : Finset α, Function.Bijective (restrictTo W ↑B) ↔ B ∈ 𝓑) :
    ringChar L ∈ linearCharacteristicSetOfBases 𝓑 := by
  obtain ⟨k, u, rfl⟩ := exists_rowSpace_eq W
  refine ⟨L, inferInstance, k, u, rfl, fun B => ?_⟩
  rw [← h, bijective_restrictTo_rowSpace_iff]

theorem exists_isMatroidValuation_forall_mem_linearCharacteristicSetOfBases {M : Matroid α}
    {p : ℕ} {L : Type} [Field L] [CharP L p] {s : ℕ} {W : (α → ℤ) → Submodule L (α → L)}
    (hW : IsFlock L s W)
    (hM : ∀ B : Set α, M.IsBase B ↔
      ∃ a, Function.Bijective fun w : W a => fun j : B => (w : α → L) j) :
    ∃ ν : Finset α → ℤ, IsMatroidValuation M ν ∧
      ∀ a, p ∈ linearCharacteristicSetOfBases (initialBases M ν a) := by
  obtain ⟨ν, hν, hb⟩ := exists_isMatroidValuation hW hM
  refine ⟨ν, hν, fun a => ?_⟩
  have := ringChar_mem_linearCharacteristicSetOfBases (W a) (hb a)
  rwa [ringChar.eq L p] at this

theorem exists_initialBases_of_mem_flockCharacteristicSet {M : Matroid α} {p : ℕ}
    (h : p ∈ flockCharacteristicSet M) :
    ∃ ν : Finset α → ℤ, IsMatroidValuation M ν ∧
      ∀ a, p ∈ linearCharacteristicSetOfBases (initialBases M ν a) := by
  obtain ⟨-, L, _, _, _, r, V, hV, hM⟩ := h
  exact exists_isMatroidValuation_forall_mem_linearCharacteristicSetOfBases hV.isFlock hM

theorem exists_initialBases_of_mem_algebraicCharacteristicSet_dual {M : Matroid α}
    (hE : M.E = Set.univ) {p : ℕ} (hp : p.Prime) (h : p ∈ algebraicCharacteristicSet M✶) :
    ∃ ν : Finset α → ℤ, IsMatroidValuation M ν ∧
      ∀ a, p ∈ linearCharacteristicSetOfBases (initialBases M ν a) := by
  obtain ⟨L, _, _, _, s, W, hW, -, hM⟩ :=
    exists_flock_of_mem_algebraicCharacteristicSet_dual hE hp h
  exact exists_isMatroidValuation_forall_mem_linearCharacteristicSetOfBases hW hM

theorem hasCharacteristicSets_of_initialBases {M : Matroid α} (hE : M.E = Set.univ)
    {c : Set ℕ} (hc : c ⊆ primes) (hL : linearCharacteristicSet M = c)
    (hν : ∀ ν : Finset α → ℤ, IsMatroidValuation M ν →
      ∃ a, linearCharacteristicSetOfBases (initialBases M ν a) ⊆ c) :
    HasCharacteristicSets M c c c c := by
  have h0 : (0 : ℕ) ∉ c := fun h => Nat.not_prime_zero (hc h)
  have hF : flockCharacteristicSet M ⊆ c := by
    intro p hp
    obtain ⟨ν, hνM, hall⟩ := exists_initialBases_of_mem_flockCharacteristicSet hp
    obtain ⟨a, ha⟩ := hν ν hνM
    exact ha (hall a)
  have hA : algebraicCharacteristicSet M ⊆ c := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact (h0 (hL ▸ zero_mem_linearCharacteristicSet hx)).elim
    · exact hF (algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet M ⟨hx, hx0⟩)
  have hcA : c ⊆ algebraicCharacteristicSet M :=
    hL ▸ linearCharacteristicSet_subset_algebraicCharacteristicSet M
  refine ⟨hL, subset_antisymm hA hcA, subset_antisymm ?_ ?_, subset_antisymm hF ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact (h0 (hA ((zero_mem_algebraicCharacteristicSet_dual_iff hE).1 hx))).elim
    · have hp : x.Prime := by
        rcases algebraicCharacteristicSet_subset M✶ hx with h | h
        · exact (hx0 h).elim
        · exact h
      obtain ⟨ν, hνM, hall⟩ :=
        exists_initialBases_of_mem_algebraicCharacteristicSet_dual hE hp hx
      obtain ⟨a, ha⟩ := hν ν hνM
      exact ha (hall a)
  · rw [← hL, ← linearCharacteristicSet_dual hE]
    exact linearCharacteristicSet_subset_algebraicCharacteristicSet M✶
  · intro p hp
    refine algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet M ⟨hcA hp, ?_⟩
    rintro rfl
    exact h0 hp

end B0178
