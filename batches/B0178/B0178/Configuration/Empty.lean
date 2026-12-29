module

public import B0178.Configuration.PrimeDivisors

@[expose] public section

namespace B0178

theorem card_prismPoint_one_two : Fintype.card (PrismPoint 1 2) = 102 := by
  decide +kernel

theorem empty_prime_divisors : {p : ℕ | p.Prime ∧ p ∣ 1} = ∅ := by
  exact Set.eq_empty_of_forall_notMem fun p h => h.1.ne_one (Nat.dvd_one.mp h.2)

theorem emptyInitialCharacteristicSet :
    ∃ M : Matroid (Fin 102), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M ∅ ∅ ∅ ∅ ∧
      ∀ (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
        (ν : Finset (Fin 102) → R), IsMatroidValuation M ν →
          ∃ a : Fin 102 → R, linearCharacteristicSetOfBases (initialBases M ν a) = ∅ := by
  let e := (Fintype.equivFin (PrismPoint 1 2)).trans (finCongr card_prismPoint_one_two)
  let M := (prismMatroid 1 2).mapEquiv e
  have he : M.E = Set.univ := by
    unfold M
    rw [Matroid.mapEquiv_ground_eq, prismMatroid_ground,
      Set.image_univ, e.surjective.range_eq]
  have hL : linearCharacteristicSet M = ∅ := by
    have h := linearCharacteristicSet_prismMatroid_subset (l := 2) one_ne_zero
    rw [empty_prime_divisors] at h
    exact (linearCharacteristicSet_mapEquiv _ e).trans (Set.eq_empty_of_subset_empty h)
  have hν (R : Type) [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
      (ν : Finset (Fin 102) → R) (h : IsMatroidValuation M ν) :
      ∃ a : Fin 102 → R, linearCharacteristicSetOfBases (initialBases M ν a) = ∅ := by
    obtain ⟨a, ha⟩ := exists_initialBases_prismMatroid e one_ne_zero le_rfl ν h
    rw [empty_prime_divisors] at ha
    exact ⟨a, Set.eq_empty_of_subset_empty ha⟩
  refine ⟨M, he, isSimpleRankThree_prismMatroid.mapEquiv e, ?_, hν⟩
  refine hasCharacteristicSets_of_initialBases he (Set.empty_subset _) hL fun ν h => ?_
  obtain ⟨a, ha⟩ := hν ℤ ν h
  exact ⟨a, ha.subset⟩

end B0178
