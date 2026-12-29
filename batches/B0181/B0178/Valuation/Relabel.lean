module

public import B0178.Valuation.Initial
public import B0178.Representation.DirectSum

@[expose] public section

namespace B0178

variable {α β R : Type} [DecidableEq α] [DecidableEq β] [AddCommGroup R] [LinearOrder R]
  {M : Matroid α} (e : α ≃ β) {ν : Finset β → R}

omit [DecidableEq α] [DecidableEq β] in
theorem isBase_mapEquiv_map_iff (B : Finset α) :
    (M.mapEquiv e).IsBase ↑(B.map e.toEmbedding) ↔ M.IsBase ↑B := by
  rw [Matroid.mapEquiv_isBase_iff, Finset.coe_map, Equiv.coe_toEmbedding,
    Equiv.symm_image_image]

omit [DecidableEq α] [DecidableEq β] in
theorem IsSimpleRankThree.mapEquiv (h : IsSimpleRankThree M) :
    IsSimpleRankThree (M.mapEquiv e) := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have he : (M.mapEquiv e).IsBase (e '' B) := by simpa
  refine ⟨?_, fun I hi => Matroid.mapEquiv_indep_iff.mpr (h.2 _ ?_)⟩
  · rw [← he.encard_eq_eRank, e.injective.encard_image,
      hB.encard_eq_eRank, h.1]
  · rwa [e.symm.injective.encard_image]

theorem IsMatroidValuation.of_mapEquiv (h : IsMatroidValuation (M.mapEquiv e) ν) :
    IsMatroidValuation M (fun B => ν (B.map e.toEmbedding)) := by
  intro B C hB hC i hi
  rw [Finset.mem_sdiff] at hi
  obtain ⟨y, hy, h₁, h₂, h₃⟩ := h _ _ ((isBase_mapEquiv_map_iff e B).mpr hB)
    ((isBase_mapEquiv_map_iff e C).mpr hC) (e i) (by simp [hi.1, hi.2])
  rw [Finset.mem_sdiff] at hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy.1
  refine ⟨j, Finset.mem_sdiff.mpr ⟨hj, fun h => hy.2 (Finset.mem_map.mpr ⟨j, h, rfl⟩)⟩,
    (isBase_mapEquiv_map_iff e _).mp ?_, (isBase_mapEquiv_map_iff e _).mp ?_, ?_⟩
  · rwa [Finset.map_insert, Finset.map_erase]
  · rwa [Finset.map_insert, Finset.map_erase]
  · simpa only [Finset.map_insert, Finset.map_erase, Equiv.coe_toEmbedding] using h₃

omit [DecidableEq α] [DecidableEq β] in
theorem mem_initialBases_mapEquiv_iff (a : α → R) (B : Finset α) :
    B.map e.toEmbedding ∈ initialBases (M.mapEquiv e) ν (a ∘ e.symm) ↔
      B ∈ initialBases M (fun C => ν (C.map e.toEmbedding)) a := by
  have he (C : Finset α) :
      ∑ i ∈ C.map e.toEmbedding, (a ∘ e.symm) i = ∑ i ∈ C, a i := by
    simp [Finset.sum_map]
  simp only [initialBases, Set.mem_ofPred_eq, isBase_mapEquiv_map_iff, he]
  refine and_congr_right fun _ => ⟨fun h C hC => ?_, fun h C hC => ?_⟩
  · simpa only [he] using h _ ((isBase_mapEquiv_map_iff e C).mpr hC)
  · have hc : (C.map e.symm.toEmbedding).map e.toEmbedding = C := by
      apply Finset.coe_injective
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Equiv.image_symm_image]
    rw [← hc] at hC ⊢
    rw [he]
    exact h _ ((isBase_mapEquiv_map_iff e _).mp hC)

omit [DecidableEq α] [DecidableEq β] in
theorem linearCharacteristicSetOfBases_mapEquiv_subset (a : α → R) :
    linearCharacteristicSetOfBases (initialBases (M.mapEquiv e) ν (a ∘ e.symm)) ⊆
      linearCharacteristicSetOfBases (initialBases M (fun C => ν (C.map e.toEmbedding)) a) := by
  rintro p ⟨K, _, m, u, rfl, hu⟩
  refine ⟨K, inferInstance, m, u ∘ e, rfl, fun B => ?_⟩
  rw [← mem_initialBases_mapEquiv_iff, hu, Finset.coe_map, Equiv.coe_toEmbedding,
    Set.image_image, e.surjective.range_comp]
  exact and_congr (linearIndepOn_image_iff e.injective u ↑B) Iff.rfl

end B0178
