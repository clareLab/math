module

public import B0140.Family.StarSpan

@[expose] public section

namespace B0140

open B0047

section Embedding

variable {k' k : ℕ} {e : Label k' → Label k}

theorem IsTailEmbedding.tail_iff (he : IsTailEmbedding e) (y : Label k') :
    7 ≤ (e y).val ↔ 7 ≤ y.val := by
  constructor
  · intro h
    by_contra hy
    have := he.2.1 y (by omega)
    omega
  · exact le_embedding_of_le he.1 he.2.1

theorem IsTailEmbedding.mem_familyA_iff (he : IsTailEmbedding e) (y : Label k') :
    e y ∈ familyA k ↔ y ∈ familyA k' := by
  have h := congrArg (y ∈ ·) (preimageSet_familyA he.1 he.2.1 he.2.2)
  simpa [preimageSet] using h

theorem IsTailEmbedding.mem_familyB_iff (he : IsTailEmbedding e) (y : Label k') :
    e y ∈ familyB k ↔ y ∈ familyB k' := by
  have h := congrArg (y ∈ ·) (preimageSet_familyB he.1 he.2.1 he.2.2)
  simpa [preimageSet] using h

theorem map_preimageSet (he : IsTailEmbedding e) (E : Finset (Label k))
    (hcov : ∀ x ∈ E, ∃ y, e y = x) : (preimageSet e E).map ⟨e, he.1.injective⟩ = E := by
  ext x
  simp only [Finset.mem_map, preimageSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    obtain ⟨y, rfl⟩ := hcov x hx
    exact ⟨y, hx, rfl⟩

theorem tailCount_map (he : IsTailEmbedding e) (E : Finset (Label k')) :
    tailCount (E.map ⟨e, he.1.injective⟩) = tailCount E := by
  rw [tailCount, tailCount, Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun y _ => ?_
  exact he.tail_iff y

theorem isBaseSet_map_iff (he : IsTailEmbedding e) (E : Finset (Label k')) :
    IsBaseSet (E.map ⟨e, he.1.injective⟩) ↔ IsBaseSet E := by
  simp only [IsBaseSet, Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun y _ => ?_
  rw [← not_le, ← not_le, he.tail_iff y]

theorem card_inter_familyA_map (he : IsTailEmbedding e) (E : Finset (Label k')) :
    (E.map ⟨e, he.1.injective⟩ ∩ familyA k).card = (E ∩ familyA k').card := by
  rw [← Finset.filter_mem_eq_inter, ← Finset.filter_mem_eq_inter, Finset.filter_map,
    Finset.card_map]
  congr 1
  exact Finset.filter_congr fun y _ => he.mem_familyA_iff y

theorem card_inter_familyB_map (he : IsTailEmbedding e) (E : Finset (Label k')) :
    (E.map ⟨e, he.1.injective⟩ ∩ familyB k).card = (E ∩ familyB k').card := by
  rw [← Finset.filter_mem_eq_inter, ← Finset.filter_mem_eq_inter, Finset.filter_map,
    Finset.card_map]
  congr 1
  exact Finset.filter_congr fun y _ => he.mem_familyB_iff y

theorem labelTwo_mem_map_iff (he : IsTailEmbedding e) (E : Finset (Label k')) :
    (∃ x ∈ E.map ⟨e, he.1.injective⟩, x.val = 2) ↔ ∃ y ∈ E, y.val = 2 := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, h2⟩
    refine ⟨y, hy, ?_⟩
    have h7 : y.val < 7 := by
      by_contra h
      have := (he.tail_iff y).mpr (by omega)
      omega
    rw [he.2.1 y h7] at h2
    exact h2
  · rintro ⟨y, hy, h2⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, by rw [he.2.1 y (by omega)]; exact h2⟩

end Embedding

theorem exists_dense (k : ℕ) (E : Finset (Label k)) :
    ∃ k', ∃ e : Label k' → Label k, ∃ he : IsTailEmbedding e, ∃ E' : Finset (Label k'),
      E = E'.map ⟨e, he.1.injective⟩ ∧ k' ≤ 2 * tailCount E' := by
  obtain ⟨k', hk', e, he, hcov⟩ := exists_tailEmbedding k E
  refine ⟨k', e, he, preimageSet e E, (map_preimageSet he E hcov).symm, ?_⟩
  rw [← tailCount_map he, map_preimageSet he E hcov]
  exact hk'

theorem tailCount_le_card_inter {k : ℕ} (E : Finset (Label k)) :
    tailCount E ≤ (E ∩ familyA k).card + (E ∩ familyB k).card := by
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter] at hx
  simp only [Finset.mem_union, Finset.mem_inter, familyA, familyB, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h
  · exact Or.inr ⟨hx.1, Or.inr ⟨by omega, h⟩⟩
  · exact Or.inl ⟨hx.1, Or.inr ⟨hx.2, h⟩⟩

end B0140
