module

public import B0181.Configuration.Subexpressions
public import B0181.Spectra.DistinctPowers
public import B0181.FlockSpectrum
public import B0181.Primes.OddOrder

@[expose] public section

open B0178

namespace B0181

open DifferencePolynomial TripleLabel

variable {m k : ℕ}

theorem exists_rankThree_equations (E : List (DifferencePolynomial m k)) :
    let s := (DifferenceSystem.mk m k E []).spectrum
    ∃ (n : ℕ) (N : Matroid (Fin n)), N.E = Set.univ ∧ IsSimpleRankThree N ∧
      HasCharacteristicSets N ∅ s s s := by
  classical
  let U := E.flatMap subexpressions
  let I := insert (const (m := m) (k := k) 0) U.toFinset
  let : Nonempty I := ⟨⟨const 0, Finset.mem_insert_self _ _⟩⟩
  let idx := Function.invFun (Subtype.val : I → DifferencePolynomial m k)
  have he (f : DifferencePolynomial m k) (hf : f ∈ U) : (idx f).val = f := by
    have hi : f ∈ I := Finset.mem_insert_of_mem (List.mem_toFinset.mpr hf)
    exact congrArg Subtype.val (Function.leftInverse_invFun Subtype.val_injective
      (⟨f, hi⟩ : I))
  let C := (Finset.univ : Finset I).toList.map (equality (J := Fin k))
  let D := U.map (equation idx)
  let Z := E.map (fun f => leftTerms (J := Fin k) (idx f))
  let S := system I (Fin k)
  refine DifferenceGateSystem.exists_rankThree_of_linear S (C ++ D ++ Z)
    (admissible _ _) ?_ ?_
  · rintro p ⟨hp, L, _, _, _, σ, v, hv, h⟩
    have hl (i : I) : leftSum v i = rightSum v i := by
      apply (signedSum_equality v i).mp
      apply h
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, by simp, rfl⟩))
    rw [DifferenceSystem.mem_spectrum_mk]
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, σ,
      fun i => leftSum v (idx (var i)), fun f hf => ?_, by simp⟩
    have hh (g : DifferencePolynomial m k) (hg : g ∈ f.subexpressions) :
        signedSum v (equation idx g) = 0 := by
      have hu : g ∈ U := List.mem_flatMap.mpr ⟨f, hf, hg⟩
      exact h _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨g, hu, rfl⟩)))
    rw [← leftSum_eq_eval idx hv hl f hh, ← signedSum_leftTerms]
    exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
  · intro p hp
    have hprime := hp.1
    have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨K, _, _, _, n, τ, x, hn, hn', ht, hx⟩ := exists_algebraicClosure_solution E hp
    let u : I → K := fun i => i.val.eval τ x
    obtain ⟨v, hv, hl, hr⟩ := exists_tripleSolution (p := p) u hn hn'
    have hsol : S.IsSolution τ v := by
      refine ⟨hv.one, hv.sum, hv.product, fun t => ?_⟩
      rw [ht]
      exact hv.apply t
    have heq (i : I) : leftSum v i = rightSum v i := by rw [hl, hr]
    have hu (g : DifferencePolynomial m k) (hg : g ∈ U) : leftSum v (idx g) = g.eval τ x := by
      rw [hl]
      unfold u
      rw [he g hg]
    refine ⟨hprime, K, inferInstance, inferInstance, inferInstance, n, v, hv, ?_⟩
    intro l hl'
    simp only [List.mem_append, C, D, Z, List.mem_map] at hl'
    rcases hl' with ((⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨f, hf, rfl⟩)
    · exact (signedSum_equality v i).mpr (heq i)
    · obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp hg
      exact signedSum_of_eval idx hsol heq x g fun a ha =>
        hu a (List.mem_flatMap.mpr ⟨f, hf, subexpressions_subset hgf a ha⟩)
    · rw [signedSum_leftTerms, hu f (List.mem_flatMap.mpr ⟨f, hf, mem_subexpressions f⟩), hx f hf]

theorem exists_spectrumRankThree {s : Set ℕ} (h : IsExistentialSpectrum s) :
    ∃ (n : ℕ) (N : Matroid (Fin n)), N.E = Set.univ ∧ IsSimpleRankThree N ∧
      HasCharacteristicSets N ∅ s s s := by
  obtain ⟨m, k, E, rfl⟩ := h.exists_equations
  exact exists_rankThree_equations E

theorem spectrumRankThree :
  ∀ D : DifferenceSystem,
    ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M ∅ D.spectrum D.spectrum D.spectrum :=
  fun D => exists_spectrumRankThree ⟨D, rfl⟩

theorem flockSpectra :
  ∀ s : Set ℕ, (∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ flockCharacteristicSet M = s)
    ↔ IsExistentialSpectrum s := by
  refine fun s => ⟨isExistentialSpectrum_of_flock, fun h => ?_⟩
  obtain ⟨n, N, he, -, hc⟩ := exists_spectrumRankThree h
  exact ⟨n, N, he, hc.2.2.2⟩

theorem oddOrderRankThree :
  ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
    HasCharacteristicSets M ∅ oddOrderPrimes oddOrderPrimes oddOrderPrimes :=
  exists_spectrumRankThree isExistentialSpectrum_oddOrderPrimes

end B0181
