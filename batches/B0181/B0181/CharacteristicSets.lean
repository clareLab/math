module

public import B0181.CharacteristicSetIntersections
public import B0181.CofiniteFlockSets
public import B0181.Primes.CyclicSpectrum
public import B0181.SpectrumRankThree

public section

open B0178

namespace B0181

theorem exists_cofinite_flock : Statements.CofiniteFlockSets := by
  rintro (_ | n) hn
  · exact (Nat.lt_irrefl _ hn).elim
  · refine ⟨reciprocalMatroid n, reciprocalMatroid_ground n,
      isSimpleRankThree_reciprocalMatroid n, hasCharacteristicSets_reciprocalMatroid n, ?_⟩
    intro Q hQ K _ p _ V hstep hM
    have hV : IsFlock K Q.eRank.toNat V := ⟨finrank_of_support hM, hstep⟩
    rcases hQ with rfl | rfl
    · exact not_dvd_of_reciprocalMatroid (n := n) hV hM
    · have hE := reciprocalMatroid_ground n
      have h := dual_isBase_iff_exists_bijective
        (M := (reciprocalMatroid n).dual) (by rwa [Matroid.dual_ground]) hM
      rw [Matroid.dual_dual] at h
      exact not_dvd_of_reciprocalMatroid (n := n) (isFlock_orthogonal hV) h

theorem rankThree_of_spectrum {s l : Set ℕ} (h : IsExistentialSpectrum s)
    (hl : l.Finite) (hs : l ⊆ s) : HasRankThreeRealization l s := by
  obtain ⟨D, rfl⟩ := h
  exact spectrumLinearSubset D l hl hs

theorem IsExistentialSpectrum.inter {s t : Set ℕ} (hs : IsExistentialSpectrum s)
    (ht : IsExistentialSpectrum t) : IsExistentialSpectrum (s ∩ t) := by
  obtain ⟨_, M, _, _, hM⟩ := rankThree_of_spectrum hs Set.finite_empty (Set.empty_subset _)
  obtain ⟨_, N, _, _, hN⟩ := rankThree_of_spectrum ht Set.finite_empty (Set.empty_subset _)
  rw [← hM.2.2.2, ← hN.2.2.2, ← flockCharacteristicSet_sum]
  exact isExistentialSpectrum_flockCharacteristicSet _

theorem commonBaseFields_of_characteristicSets {n : ℕ} {M : Matroid (Fin n)} {l s : Set ℕ}
    (h : HasCharacteristicSets M l s s s) : HasCommonBaseFields M s := by
  intro p hp
  have : Fact p.Prime := ⟨flockCharacteristicSet_subset M (h.2.2.2.symm ▸ hp)⟩
  obtain ⟨F, _, hf, hM⟩ := (show p ∈ algebraicCharacteristicSet M by rwa [h.2.1])
  obtain ⟨H, _, hh, hN⟩ := (show p ∈ algebraicCharacteristicSet M.dual by rwa [h.2.2.1])
  have : CharP F p := hf ▸ ringChar.charP F
  have : CharP H p := hh ▸ ringChar.charP H
  let := ZMod.algebra F p
  let := ZMod.algebra H p
  obtain ⟨Ω, _, _, _, _, _, _, -⟩ := exists_independent_extensions (ZMod p) F H
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  exact ⟨Ω, inferInstance, ringChar.eq Ω p, IsAlgebraicOver.extendScalars hM Ω,
    IsAlgebraicOver.extendScalars hN Ω⟩

theorem flock_spectra_and_linear_sets : Statements.FlockSpectra := by
  refine ⟨?_, frobeniusPowerDescent, isExistentialSpectrum_empty, isExistentialSpectrum_primes,
    ?_, ?_, fun _ _ _ _ h => commonBaseFields_of_characteristicSets h, ?_⟩
  · intro m k e d
    exact ⟨DifferenceSystem.inverseEquations e d, by simp [DifferenceSystem.inverseEquations],
      DifferenceSystem.spectrum_equations e d⟩
  · exact fun _ hs => ⟨fun _ => hs.finite_change, fun _ ht => ⟨hs.union ht, hs.inter ht⟩⟩
  · intro n M hE h0
    refine ⟨linearCharacteristicSet_finite hE h0, fun p hp => ?_⟩
    exact algebraicCharacteristicSet_diff_zero_subset_flockCharacteristicSet M
      ⟨linearCharacteristicSet_subset_algebraicCharacteristicSet M hp,
        fun he => h0 (Set.mem_singleton_iff.mp he ▸ hp)⟩
  refine ⟨fun _ M _ => (isExistentialSpectrum_flockCharacteristicSet M).exists_equations, ?_⟩
  intro s h l
  exact ⟨fun hm => ((exists_equal_positive_characteristics_iff l s).mp hm).2,
    rankThree_of_spectrum h⟩

theorem IsExistentialSpectrum.realizesFiniteChanges {s : Set ℕ} (h : IsExistentialSpectrum s) :
    RealizesFiniteChanges s :=
  fun _ ht h₁ h₂ _ => rankThree_of_spectrum (h.finite_change ht h₁ h₂)

theorem order_characteristic_sets : Statements.OrderCharacteristicSets := by
  constructor
  · intro a
    have he : (coprimeOrderSystem a (-1)).spectrum \ {2} =
        {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ a ∧ Odd (orderOf (a : ZMod p))} := by
      rw [coprimeOrderSpectrum]
      ext p
      by_cases hp : p.Prime
      · have hm : ¬ (p : ℤ) ∣ 1 := by
          simpa only [dvd_neg] using not_dvd_neg_one_of_prime hp
        have : Fact p.Prime := ⟨hp⟩
        by_cases h : p = 2
        · simp [h]
        · simp [hp, hm, h, ringChar.eq (ZMod p) p]
      · simp [hp]
    rw [← he]
    exact IsExistentialSpectrum.realizesFiniteChanges
      (IsExistentialSpectrum.diff_singleton ⟨_, rfl⟩ 2)
  · intro a b
    rw [← coprimeOrderSpectrum a b]
    exact IsExistentialSpectrum.realizesFiniteChanges ⟨_, rfl⟩

theorem cyclic_characteristic_sets : Statements.CyclicCharacteristicSets :=
  ⟨fun _ _ _ _ D => (isExistentialSpectrum_frobeniusCyclicSet D).realizesFiniteChanges,
    fun _ _ _ D => (isExistentialSpectrum_residueSpectrum D).realizesFiniteChanges⟩

end B0181
