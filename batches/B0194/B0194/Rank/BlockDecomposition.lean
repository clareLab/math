module

public import B0194.Rank.BlockRankBound

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix
open scoped Classical

universe u

variable {R : Type*} [Ring R] {I O : Type u} [Fintype I] [Fintype O]
  {J K E : I → Type u} {V W F : O → Type u}
  [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] [∀ i, Fintype (E i)]
  [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]

theorem sum_inclusion_projection (R : Type*) [Ring R] (J : I → Type u) [∀ i, Fintype (J i)] :
    ∑ i, inclusion R J i * projection R J i = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · have he (k : J a) : (Sigma.mk a x : Σ i, J i) = ⟨a, k⟩ ↔ x = k :=
      ⟨fun h => sigma_mk_injective h, congrArg _⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · have h1 : inclusion R J a ⟨a, x⟩ x = 1 := Matrix.one_apply_eq _
      rw [h1, one_mul]
      rfl
    · intro k _ h
      rw [inclusion, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
        ite_eq_right (mt (he k).mp h.symm), zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro j _ hj
    have he (k : J j) : (Sigma.mk a x : Σ i, J i) ≠ ⟨j, k⟩ :=
      fun h => hj (congrArg Sigma.fst h.symm)
    simp [Matrix.mul_apply, inclusion, he]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem block_decomposition (M : Matrix (Σ i, V i) (Σ i, J i) R) :
    M = ∑ t : I × O, inclusion R V t.2 *
      M.submatrix (Sigma.mk t.2) (Sigma.mk t.1) * projection R J t.1 := by
  have he (a : I) (b : O) : M.submatrix (Sigma.mk b) (Sigma.mk a) =
      projection R V b * M * inclusion R J a := by
    rw [projection_mul, mul_inclusion, Matrix.submatrix_submatrix]
    rfl
  rw [Fintype.sum_prod_type]
  calc
    M = (∑ b, inclusion R V b * projection R V b) * M *
        (∑ a, inclusion R J a * projection R J a) := by
          rw [sum_inclusion_projection, sum_inclusion_projection, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      simp only [he, Matrix.sum_mul, Matrix.mul_assoc]

theorem rankOf_le_of_relativeRank_zero
    (p : SylvesterRank R) (A : ∀ i, Matrix (E i) (J i) R) (B : ∀ i, Matrix (E i) (K i) R)
    (C : ∀ i, Matrix (F i) (V i) R) (D : ∀ i, Matrix (F i) (W i) R)
    (M : Matrix (Σ i, V i) (Σ i, J i) R)
    (h : ∀ a b, p.relativeRank (fromCols (A a) (B a)) (D b)
      (fromCols (C b * M.submatrix (Sigma.mk b) (Sigma.mk a)) 0) = 0) :
    p.rankOf M ≤ Fintype.card (Σ i, J i) - (∑ i, p.ppLength (A i) (B i)) +
      ∑ i, p.ppLength (C i) (D i) := by
  have he := p.rankOf_le_of_blocks A B C D Finset.univ Prod.fst Prod.snd
    (fun t : I × O => M.submatrix (Sigma.mk t.2) (Sigma.mk t.1)) M (block_decomposition M)
  simpa only [h, Finset.sum_const_zero, add_zero] using he

end B0194.SylvesterRank
