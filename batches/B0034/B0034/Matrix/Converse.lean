module

public import B0034.Matrix.Main

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements
open scoped symmDiff

variable {K : Type*} [Field K] {n : ℕ}

theorem rank_rows_le_of_subset_union {l : Type*} [Fintype l] (M : Matrix (Fin n) l K)
    {X X₁ X₂ : Finset (Fin n)} (h : X ⊆ X₁ ∪ X₂) :
    (M.submatrix ((↑) : X → Fin n) id).rank ≤
      (M.submatrix ((↑) : X₁ → Fin n) id).rank + (M.submatrix ((↑) : X₂ → Fin n) id).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Submodule.span_le]
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  rcases mem_union.mp (h hx) with h' | h'
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨x, h'⟩, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨x, h'⟩, rfl⟩)

theorem le_rank_add_of_rank_sub_le (A P : Matrix (Fin n) (Fin n) K) (hP : IsMonomial P) {b : ℕ}
    (h : (A - P).rank ≤ b) : n ≤ A.rank + b := by
  have h1 := rank_of_isMonomial hP
  have h2 : A - (A - P) = P := by abel
  have h3 := rank_sub_le A (A - P)
  rw [h2] at h3
  omega

theorem card_symmDiff_map_le (A P : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n))
    (w : Fin n → K) (hPw : ∀ i j, P i j = if j = σ i then w i else 0) {b : ℕ}
    (h : (A - P).rank ≤ b) {I J : Finset (Fin n)} (hIJ : minor A I J ≠ 0) :
    (I ∆ J.map σ.symm.toEmbedding).card ≤ 2 * b := by
  classical
  obtain ⟨hcard, hrank⟩ := (minor_ne_zero_iff A I J).mp hIJ
  set J' := J.map σ.symm.toEmbedding with hJ'
  have hmemJ' : ∀ i, i ∈ J' ↔ σ i ∈ J := fun i => by
    rw [hJ', mem_map_equiv, Equiv.symm_symm]
  have hzero : ∀ i ∈ I \ J', ∀ j ∈ J, P i j = 0 := fun i hi j hj => by
    rw [hPw]
    refine ite_eq_right fun hji => ?_
    have := (mem_sdiff.mp hi).2
    rw [hmemJ', ← hji] at this
    exact this hj
  have hsplit := rank_rows_le_of_subset_union (A.submatrix id ((↑) : J → Fin n))
    (X := I) (X₁ := I \ J') (X₂ := I ∩ J') (by rw [sdiff_union_inter])
  have hA : ((A.submatrix id ((↑) : J → Fin n)).submatrix ((↑) : ↥(I \ J') → Fin n) id) =
      ((A - P).submatrix id ((↑) : J → Fin n)).submatrix ((↑) : ↥(I \ J') → Fin n) id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.sub_apply]
    rw [hzero i i.2 j j.2, sub_zero]
  have hb : ((A.submatrix id ((↑) : J → Fin n)).submatrix ((↑) : ↥(I \ J') → Fin n) id).rank ≤
      b := by
    rw [hA]
    exact ((Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_submatrix_le _ _ _)).trans h
  have hc : ((A.submatrix id ((↑) : J → Fin n)).submatrix ((↑) : ↥(I ∩ J') → Fin n) id).rank ≤
      (I ∩ J').card :=
    (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe _)
  have hIJrank : ((A.submatrix id ((↑) : J → Fin n)).submatrix ((↑) : I → Fin n) id).rank =
      I.card := hrank
  have hJ'card : J'.card = I.card := by rw [hJ', card_map, hcard]
  have h1 := card_sdiff_add_card_inter I J'
  have h2 := card_sdiff_add_card_inter J' I
  rw [inter_comm] at h2
  have h3 : (I ∆ J').card ≤ (I \ J').card + (J' \ I).card := by
    rw [Finset.symmDiff_def]
    exact card_union_le _ _
  omega

theorem minorCount_le_of_rank_sub_le (A P : Matrix (Fin n) (Fin n) K) (hP : IsMonomial P)
    {b : ℕ} (h : (A - P).rank ≤ b) :
    minorCount A ≤ 2 ^ n * ∑ j ∈ range (min (2 * b) n + 1), n.choose j := by
  classical
  obtain ⟨σ, w, -, hPw⟩ := exists_perm_of_isMonomial hP
  rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #{p : Finset (Fin n) × Finset (Fin n) | minor A p.1 p.2 ≠ 0}
      ≤ (univ ×ˢ ((range (min (2 * b) n + 1)).biUnion fun j =>
          powersetCard j (univ : Finset (Fin n)))).card := by
        refine card_le_card_of_injOn (fun p => (p.1, p.1 ∆ p.2.map σ.symm.toEmbedding))
          (fun p hp => ?_) (fun p hp q hq hpq => ?_)
        · rw [mem_coe, mem_filter] at hp
          have hle := card_symmDiff_map_le A P σ w hPw h hp.2
          have hn := card_finset_fin_le (p.1 ∆ p.2.map σ.symm.toEmbedding)
          rw [mem_coe, mem_product, mem_biUnion]
          refine ⟨mem_univ _, (p.1 ∆ p.2.map σ.symm.toEmbedding).card, ?_, ?_⟩
          · rw [mem_range]
            omega
          · rw [mem_powersetCard]
            exact ⟨subset_univ _, rfl⟩
        · simp only [Prod.mk.injEq] at hpq
          obtain ⟨h1, h2⟩ := hpq
          rw [h1] at h2
          have h3 := symmDiff_right_injective _ h2
          exact Prod.ext h1 (map_injective _ h3)
    _ = 2 ^ n * ((range (min (2 * b) n + 1)).biUnion fun j =>
          powersetCard j (univ : Finset (Fin n))).card := by
        rw [card_product, card_univ, Fintype.card_finset, Fintype.card_fin]
    _ ≤ 2 ^ n * ∑ j ∈ range (min (2 * b) n + 1), n.choose j := by
        refine Nat.mul_le_mul_left _ (card_biUnion_le.trans (le_of_eq (sum_congr rfl ?_)))
        intro j _
        rw [card_powersetCard, card_univ, Fintype.card_fin]

end B0034
