module

public import B0194.Rank.Reindex

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {R ι κ ν : Type*} [Ring R] [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (ρ : SylvesterRank R)

theorem rankOf_mul_cancel (L L' : Matrix ι ι R) (M : Matrix ι κ R) (U U' : Matrix κ κ R)
    (hl : L' * L = 1) (hu : U * U' = 1) : ρ.rankOf (L * M * U) = ρ.rankOf M := by
  refine le_antisymm ((ρ.rankOf_mul_le_left _ _).trans (ρ.rankOf_mul_le_right _ _)) ?_
  have h := (ρ.rankOf_mul_le_left (L' * (L * M * U)) U').trans
    (ρ.rankOf_mul_le_right _ _)
  rwa [← Matrix.mul_assoc L', ← Matrix.mul_assoc L', hl, Matrix.one_mul,
    Matrix.mul_assoc, hu, Matrix.mul_one] at h

theorem rankOf_schur (A : Matrix ι κ R) (B : Matrix ι ν R) (C : Matrix ν κ R)
    (U V : Matrix ν ν R) (hu : U * V = 1) (hv : V * U = 1) :
    ρ.rankOf (fromBlocks A B C U) = ρ.rankOf (A - B * V * C) + Fintype.card ν := by
  have hb : B * (V * U) = B := by rw [hv, Matrix.mul_one]
  have hc : U * (V * C) = C := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hl : fromBlocks (1 : Matrix ι ι R) (B * V) 0 (1 : Matrix ν ν R) *
      fromBlocks 1 (-(B * V)) 0 1 = 1 := by
    simp [fromBlocks_multiply]
  have hr : fromBlocks (1 : Matrix κ κ R) 0 (-(V * C)) (1 : Matrix ν ν R) *
      fromBlocks 1 0 (V * C) 1 = 1 := by
    simp [fromBlocks_multiply]
  have he : fromBlocks (1 : Matrix ι ι R) (-(B * V)) 0 (1 : Matrix ν ν R) *
      fromBlocks A B C U * fromBlocks (1 : Matrix κ κ R) 0 (-(V * C)) 1 =
        fromBlocks (A - B * V * C) 0 0 U := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      hb, hc, add_neg_cancel, sub_eq_add_neg, neg_zero]
  have h := ρ.rankOf_mul_cancel _ _ (fromBlocks A B C U) _ _ hl hr
  have ht := ρ.rankOf_mul_cancel U V (1 : Matrix ν ν R) 1 1 hv (Matrix.one_mul 1)
  rw [Matrix.mul_one, Matrix.mul_one, rankOf_one] at ht
  rw [he, rankOf_fromBlocks_diagonal, ht] at h
  exact h.symm

def LeOn (σ : SylvesterRank R) (T : Set R) : Prop :=
  ∀ m n (A : Mat R m n), (∀ i j, A i j ∈ T) → ρ.rank A ≤ σ.rank A

def HasLinearization (S T : Set R) : Prop :=
  ∀ m n (A : Mat R m n), (∀ i j, A i j ∈ T) →
    ∃ a b k : ℕ, ∃ B : Mat R a b, (∀ i j, B i j ∈ S) ∧
      ∀ r : SylvesterRank R, r.rank B = r.rank A + k

variable {S T : Set R}

omit [DecidableEq ι] [DecidableEq κ] in
theorem HasLinearization.rankOf (h : HasLinearization S T) (A : Matrix ι κ R)
    (ha : ∀ i j, A i j ∈ T) :
    ∃ a b k : ℕ, ∃ B : Mat R a b, (∀ i j, B i j ∈ S) ∧
      ∀ r : SylvesterRank R, r.rank B = r.rankOf A + k :=
  h _ _ _ fun _ _ => ha _ _

theorem HasLinearization.insert_schur (h : HasLinearization S T) (hz : 0 ∈ T)
    {a b c d v : R}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (hu : d * v = 1) (hv : v * d = 1) :
    HasLinearization S (insert (a - b * v * c) T) := by
  classical
  intro m n M hm
  let A : Mat R m n := fun i j => if M i j ∈ T then M i j else a
  let B : Mat R m n := fun i j => if M i j ∈ T then 0 else b
  let D := fun x : R => diagonal fun _ : Fin n => x
  have hd' (x : R) (hx : x ∈ T) (i j) : D x i j ∈ T := by
    by_cases hij : i = j <;> simp [D, hij, hx, hz]
  have h1 : D d * D v = 1 := by simp [D, diagonal_mul_diagonal, hu]
  have h2 : D v * D d = 1 := by simp [D, diagonal_mul_diagonal, hv]
  have he : A - B * D v * D c = M := by
    ext i j
    simp only [Matrix.sub_apply, D, Matrix.mul_diagonal]
    by_cases hij : M i j ∈ T
    · simp [A, B, hij]
    · have h' := (Set.mem_insert_iff.mp (hm i j)).resolve_right hij
      simp only [A, B, ite_eq_right hij]
      exact h'.symm
  obtain ⟨i, j, k, X, hx, hr⟩ := h.rankOf (fromBlocks A B (D c) (D d)) (by
    rintro (i | i) (j | j)
    · change A i j ∈ T
      unfold A
      split <;> assumption
    · change B i j ∈ T
      unfold B
      split <;> assumption
    · exact hd' c hc i j
    · exact hd' d hd i j)
  refine ⟨i, j, n + k, X, hx, fun r => ?_⟩
  rw [hr, rankOf_schur r _ _ _ _ _ h1 h2, he, rankOf_fin, Fintype.card_fin,
    Nat.cast_add, add_assoc]

end B0194.SylvesterRank
