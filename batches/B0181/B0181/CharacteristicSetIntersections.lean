module

public import B0181.Flock.DirectSum
public import B0181.SpectrumLinearSubset
public import B0181.FlockSpectrum

@[expose] public section

open B0178

namespace B0181

variable {α β : Type} {M : Matroid α} {N : Matroid β}

theorem sum_ground_univ (hM : M.E = Set.univ) (hN : N.E = Set.univ) :
    (M.sum N).E = Set.univ := by
  ext (a | b) <;> simp [hM, hN]

theorem dual_sum_eq (hM : M.E = Set.univ) (hN : N.E = Set.univ) :
    (M.sum N)✶ = M✶.sum N✶ := by
  apply Matroid.ext_isBase
  · rw [Matroid.dual_ground, sum_ground_univ hM hN]
    exact (sum_ground_univ (by rwa [Matroid.dual_ground]) (by rwa [Matroid.dual_ground])).symm
  intro B _
  rw [Matroid.dual_isBase_iff', Matroid.sum_isBase_iff, Matroid.sum_isBase_iff,
    Matroid.dual_isBase_iff', Matroid.dual_isBase_iff', sum_ground_univ hM hN, hM, hN]
  simp

theorem dual_mapEquiv_eq (hM : M.E = Set.univ) (e : α ≃ β) :
    (M.mapEquiv e)✶ = M✶.mapEquiv e := by
  refine Matroid.ext_isBase (by simp [Matroid.mapEquiv_ground_eq]) (fun B _ => ?_)
  rw [Matroid.dual_isBase_iff', Matroid.mapEquiv_isBase_iff, Matroid.mapEquiv_isBase_iff,
    Matroid.dual_isBase_iff', Matroid.mapEquiv_ground_eq, hM]
  have he : e.symm '' (Set.univ \ B) = Set.univ \ e.symm '' B := by
    ext x
    simp
  simp [he]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {l s t f l' s' t' f' : Set ℕ}

theorem HasCharacteristicSets.sum (hM : M.E = Set.univ) (hN : N.E = Set.univ)
    (h : HasCharacteristicSets M l s t f) (h' : HasCharacteristicSets N l' s' t' f') :
    HasCharacteristicSets (M.sum N) (l ∩ l') (s ∩ s') (t ∩ t') (f ∩ f') := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
  rw [HasCharacteristicSets, linearCharacteristicSet_sum hM hN, dual_sum_eq hM hN,
    algebraicCharacteristicSet_sum, algebraicCharacteristicSet_sum, flockCharacteristicSet_sum]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem HasCharacteristicSets.mapEquiv (hM : M.E = Set.univ) (e : α ≃ β) :
    HasCharacteristicSets (M.mapEquiv e) l s t f ↔ HasCharacteristicSets M l s t f := by
  rw [HasCharacteristicSets, HasCharacteristicSets, dual_mapEquiv_eq hM,
    linearCharacteristicSet_mapEquiv, algebraicCharacteristicSet_mapEquiv,
    algebraicCharacteristicSet_mapEquiv, flockCharacteristicSet_mapEquiv]

theorem HasCharacteristicSets.inter_spectrum (hM : M.E = Set.univ)
    (h : HasCharacteristicSets M l s t f) (hf : IsExistentialSpectrum f')
    (hl : l'.Finite) (hl' : l' ⊆ f') :
    ∃ (n : ℕ) (Q : Matroid (Fin n)), Q.E = Set.univ ∧
      HasCharacteristicSets Q (l ∩ l') (s ∩ f') (t ∩ f') (f ∩ f') := by
  obtain ⟨D, rfl⟩ := hf
  obtain ⟨n, N, he, -, hN⟩ := spectrumLinearSubset D l' hl hl'
  let e := Fintype.equivFin (α ⊕ Fin n)
  have hE := sum_ground_univ hM he
  refine ⟨_, (M.sum N).mapEquiv e, ?_, (HasCharacteristicSets.mapEquiv hE e).mpr
    (HasCharacteristicSets.sum hM he h hN)⟩
  rw [Matroid.mapEquiv_ground_eq, hE, Set.image_univ, Equiv.range_eq_univ]

theorem exists_equal_positive_characteristics_iff (l s : Set ℕ) :
    (∃ (n : ℕ) (Q : Matroid (Fin n)), Q.E = Set.univ ∧ HasCharacteristicSets Q l s s s) ↔
      IsExistentialSpectrum s ∧ l.Finite ∧ l ⊆ s := by
  constructor
  · rintro ⟨n, Q, hQ, h⟩
    have hs : IsExistentialSpectrum s := by
      rw [← h.2.2.2]
      exact isExistentialSpectrum_flockCharacteristicSet Q
    have H := constraints_of_positive_characteristics hQ hs.subset_primes hs.subset_primes h
    exact ⟨hs, H.1, H.2.1.trans Set.inter_subset_left⟩
  · rintro ⟨⟨D, rfl⟩, hl, hls⟩
    obtain ⟨n, Q, hQ, -, h⟩ := spectrumLinearSubset D l hl hls
    exact ⟨n, Q, hQ, h⟩

end B0181
