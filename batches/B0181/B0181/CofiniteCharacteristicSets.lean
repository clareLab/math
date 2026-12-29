module

public import B0181.Configuration.ReciprocalCardinality
public import B0181.Representation.GateProducts
public import B0181.Skew.Reciprocal
public import B0178.Valuation.Relabel

@[expose] public section

noncomputable section

open B0178

namespace B0181

def reciprocalMatroid (n : ℕ) : Matroid (Fin (116 * n + 47)) :=
  ((reciprocalSystem n).matroid (reciprocalSystem_isAdmissible n)).mapEquiv (reciprocalEquiv n)

theorem reciprocalMatroid_ground (n : ℕ) : (reciprocalMatroid n).E = Set.univ := by
  rw [reciprocalMatroid, Matroid.mapEquiv_ground_eq, GateSystem.matroid,
    matroidOfLines_ground, Set.image_univ, Equiv.range_eq_univ]

theorem isSimpleRankThree_reciprocalMatroid (n : ℕ) :
    IsSimpleRankThree (reciprocalMatroid n) :=
  (GateSystem.isSimpleRankThree (reciprocalSystem_isAdmissible n)
    (a := .addition .final 0) (fun h => h)).mapEquiv (reciprocalEquiv n)

theorem linearCharacteristicSet_reciprocalMatroid (n : ℕ) :
    linearCharacteristicSet (reciprocalMatroid n) = ∅ := by
  rw [reciprocalMatroid, linearCharacteristicSet_mapEquiv]
  apply Set.eq_empty_of_forall_notMem
  rintro p ⟨K, _, m, v, -, hv⟩
  obtain ⟨c, hc, -, -, hp⟩ := GateSystem.exists_injective_of_linear (f := v) (K := K)
    (reciprocalSystem_isAdmissible n) hv
  let r : ReciprocalOrdinary n := ⟨.parameter 0, by simp⟩
  have h₀ := hp (r, 0)
  have h₁ := hp (r, 1)
  simp [reciprocalSystem] at h₀ h₁
  have he := hc (h₀.trans ((mul_comm _ _).trans h₁.symm))
  simp at he

theorem characteristicSets_reciprocalMatroid_subset (n : ℕ) :
    algebraicCharacteristicSet (reciprocalMatroid n) ⊆ primes ∧
    algebraicCharacteristicSet (reciprocalMatroid n)✶ ⊆ primes ∧
    flockCharacteristicSet (reciprocalMatroid n) ⊆ primes := by
  have ha : 0 ∉ algebraicCharacteristicSet (reciprocalMatroid n) := by
    rw [zero_mem_algebraicCharacteristicSet_iff, linearCharacteristicSet_reciprocalMatroid]
    simp
  have hb : 0 ∉ algebraicCharacteristicSet (reciprocalMatroid n)✶ :=
    fun h => ha ((zero_mem_algebraicCharacteristicSet_dual_iff (reciprocalMatroid_ground n)).mp h)
  refine ⟨fun p hp => ?_, fun p hp => ?_, flockCharacteristicSet_subset _⟩
  · exact (algebraicCharacteristicSet_subset _ hp).resolve_left (fun h => ha (h ▸ hp))
  · exact (algebraicCharacteristicSet_subset _ hp).resolve_left (fun h => hb (h ▸ hp))

theorem mem_characteristicSets_reciprocalMatroid {p n : ℕ} (h : p.Prime) (hp : ¬ p ∣ n + 1) :
    p ∈ algebraicCharacteristicSet (reciprocalMatroid n) ∧
    p ∈ algebraicCharacteristicSet (reciprocalMatroid n)✶ ∧
    p ∈ flockCharacteristicSet (reciprocalMatroid n) := by
  have : Fact p.Prime := ⟨h⟩
  exact mem_characteristicSets_reciprocal hp (reciprocalEquiv n) rfl

theorem hasCharacteristicSets_reciprocalMatroid_zero :
    HasCharacteristicSets (reciprocalMatroid 0) ∅ primes primes primes := by
  have h (p : ℕ) (hp : p ∈ primes) :=
    mem_characteristicSets_reciprocalMatroid (n := 0) hp
      (fun h => (show p.Prime from hp).ne_one (Nat.dvd_one.mp h))
  obtain ⟨ha, hb, hf⟩ := characteristicSets_reciprocalMatroid_subset 0
  exact ⟨linearCharacteristicSet_reciprocalMatroid 0, ha.antisymm (fun p hp => (h p hp).1),
    hb.antisymm (fun p hp => (h p hp).2.1), hf.antisymm (fun p hp => (h p hp).2.2)⟩

end B0181
