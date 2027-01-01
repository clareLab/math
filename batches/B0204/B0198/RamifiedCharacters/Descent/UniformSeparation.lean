module

public import B0198.RamifiedCharacters.Descent.MixedDifferences
public import B0198.RamifiedCharacters.Descent.SeparatingEvaluations

public section

namespace B0198.RamifiedCharacters

theorem uniform_separation : Statements.UniformSeparation := by
  intro G V _ _ _ _ _ ρ T hf
  obtain ⟨E, hE, hsep⟩ := separating_evaluations (binaryCocycles ρ T) hf
  refine ⟨E, hE, ?_⟩
  intro I _ j s l c hk hcont hc hu
  refine mixed_differences ρ (E : Set G) T j s l c hk hsep hcont hc ?_
  intro g hg t ht
  obtain ⟨a, ha, he⟩ := hu g hg
  by_cases small : t ⊆ a
  · have hsize := (Finset.card_le_card small).trans ha
    by_cases empty : t = ∅
    · subst t
      simpa only [Finset.card_empty, Nat.sub_zero] using
        hk (alternatingSum (fun u => c u g) ∅)
    have hc1 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
    rw [Finset.card_singleton]
    have eq : alternatingSum (fun u => c u g) {i} = c ∅ g - c {i} g := by
      rw [show ({i} : Finset I) = insert i ∅ from rfl, alternating_insert _ (by simp)]
      simp [alternatingSum]
    rw [eq]
    exact (he ∅ (Finset.empty_subset _) _ ht).2
  obtain ⟨i, hi, hia⟩ := Finset.not_subset.mp small
  have eq := alternating_insert (fun u => c u g) (Finset.notMem_erase i t)
  rw [Finset.insert_erase hi] at eq
  have same : alternatingSum (fun u => c u g) (t.erase i) =
      alternatingSum (fun u => c (insert i u) g) (t.erase i) := by
    refine Finset.sum_congr rfl fun u h => ?_
    have sub := ((Finset.mem_powerset.mp h).trans (Finset.erase_subset _ _)).trans ht
    have hp := (he u sub (insert i u) (Finset.insert_subset (ht hi) sub)).1
    dsimp only
    rw [hp (fun k hk => by
      have hki : k ≠ i := fun e => hia (e ▸ hk)
      simp [hki])]
  rw [eq, same, sub_self, smul_zero]

end B0198.RamifiedCharacters
