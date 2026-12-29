module

public import B0181.CofiniteCharacteristicSets
public import B0181.Flock.Addition
public import B0178.Flock.Duality
public import B0181.Flock.Relabel

@[expose] public section

open B0178

namespace B0181

theorem not_dvd_of_reciprocalMatroid {K : Type} [Field K] {n p r : ℕ} [CharP K p]
    {V : (Fin (116 * n + 47) → ℤ) → Submodule K (Fin (116 * n + 47) → K)}
    (hV : IsFlock K r V)
    (hM : ∀ B : Set (Fin (116 * n + 47)), (reciprocalMatroid n).IsBase B ↔
      ∃ a, Function.Bijective (restrictTo (V a) B)) : ¬ p ∣ n + 1 := by
  classical
  let : Fintype (ReciprocalPoint n) := Fintype.ofFinite _
  exact not_dvd_of_isFlock_reciprocal (IsFlock.relabel (reciprocalEquiv n) hV)
    (isBase_iff_exists_relabel (reciprocalEquiv n) hM)

theorem hasCharacteristicSets_reciprocalMatroid (n : ℕ) :
    HasCharacteristicSets (reciprocalMatroid n) ∅
      {p | p.Prime ∧ ¬ p ∣ n + 1} {p | p.Prime ∧ ¬ p ∣ n + 1} {p | p.Prime ∧ ¬ p ∣ n + 1} := by
  let M := reciprocalMatroid n
  let s := {p : ℕ | p.Prime ∧ ¬ p ∣ n + 1}
  have hF : flockCharacteristicSet M ⊆ s := by
    rintro p ⟨hp, K, _, _, _, r, V, hV, hM⟩
    exact ⟨hp, not_dvd_of_reciprocalMatroid (n := n) hV.isFlock hM⟩
  obtain ⟨h₁, h₂, -⟩ := characteristicSets_reciprocalMatroid_subset n
  have hA : algebraicCharacteristicSet M ⊆ s := fun p hp =>
    hF (mem_flockCharacteristicSet_of_mem_algebraicCharacteristicSet (h₁ hp) hp)
  have hD : algebraicCharacteristicSet M✶ ⊆ s := by
    intro p hp
    have hprime : p.Prime := h₂ hp
    obtain ⟨K, _, _, _, r, W, hW, -, hM⟩ := exists_flock_of_mem_algebraicCharacteristicSet_dual
      (reciprocalMatroid_ground n) hprime hp
    exact ⟨hprime, not_dvd_of_reciprocalMatroid (n := n) hW hM⟩
  have h (p : ℕ) (hp : p ∈ s) := mem_characteristicSets_reciprocalMatroid (n := n) hp.1 hp.2
  exact ⟨linearCharacteristicSet_reciprocalMatroid n, hA.antisymm (fun p hp => (h p hp).1),
    hD.antisymm (fun p hp => (h p hp).2.1), hF.antisymm (fun p hp => (h p hp).2.2)⟩

theorem cofiniteFlockSets :
  ∀ N : ℕ, 0 < N →
    ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M ∅ {p | p.Prime ∧ ¬ p ∣ N} {p | p.Prime ∧ ¬ p ∣ N}
        {p | p.Prime ∧ ¬ p ∣ N} := by
  rintro (_ | n) hn
  · exact (Nat.lt_irrefl _ hn).elim
  · exact ⟨_, reciprocalMatroid n, reciprocalMatroid_ground n,
      isSimpleRankThree_reciprocalMatroid n, hasCharacteristicSets_reciprocalMatroid n⟩

end B0181
