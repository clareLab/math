module

public import B0194.Rank.SchurComplement

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {R : Type*} [Ring R] (ρ : SylvesterRank R) (L : AddSubgroup ℝ)

theorem rankOf_generalized_schur {m n : ℕ} (A B : Mat R m n) (C U V : Mat R n n)
    (hb : B * (V * U) = B) (hc : U * (V * C) = C) :
    ρ.rankOf (fromBlocks A B C U) = ρ.rank (A - B * V * C) + ρ.rank U := by
  have hl : fromBlocks (1 : Mat R m m) (B * V) 0 (1 : Mat R n n) *
      fromBlocks 1 (-(B * V)) 0 1 = 1 := by
    simp [fromBlocks_multiply]
  have hr : fromBlocks (1 : Mat R n n) 0 (-(V * C)) (1 : Mat R n n) *
      fromBlocks 1 0 (V * C) 1 = 1 := by
    simp [fromBlocks_multiply]
  have he : fromBlocks (1 : Mat R m m) (-(B * V)) 0 (1 : Mat R n n) *
      fromBlocks A B C U * fromBlocks (1 : Mat R n n) 0 (-(V * C)) 1 =
        fromBlocks (A - B * V * C) 0 0 U := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      hb, hc, add_neg_cancel, sub_eq_add_neg, neg_zero]
  have h := ρ.rankOf_mul_cancel _ _ (fromBlocks A B C U) _ _ hl hr
  rw [he, rankOf_fromBlocks_diagonal, rankOf_fin, rankOf_fin] at h
  exact h.symm

def RanksIn (T : Set R) : Prop :=
  ∀ m n (A : Mat R m n), (∀ i j, A i j ∈ T) → ρ.rank A ∈ L

variable {ρ L} {T : Set R}

theorem RanksIn.insert_schur (h : ρ.RanksIn L T) (hz : 0 ∈ T) {a b c d v : R}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hu : b * v * d = b) (hv : d * v * c = c) :
    ρ.RanksIn L (insert (a - b * v * c) T) := by
  classical
  intro m n M hm
  let A : Mat R m n := fun i j => if M i j ∈ T then M i j else a
  let B : Mat R m n := fun i j => if M i j ∈ T then 0 else b
  let D := fun x : R => diagonal fun _ : Fin n => x
  have hd' (x : R) (hx : x ∈ T) (i j) : D x i j ∈ T := by
    by_cases hij : i = j <;> simp [D, hij, hx, hz]
  have h1 : B * (D v * D d) = B := by
    rw [← Matrix.mul_assoc]
    ext i j
    simp only [D, Matrix.mul_diagonal]
    by_cases hij : M i j ∈ T <;> simp [B, hij, hu]
  have h2 : D d * (D v * D c) = D c := by
    rw [← Matrix.mul_assoc]
    simp [D, diagonal_mul_diagonal, hv]
  have he : A - B * D v * D c = M := by
    ext i j
    simp only [Matrix.sub_apply, D, Matrix.mul_diagonal]
    by_cases hij : M i j ∈ T
    · simp [A, B, hij]
    · have h' := (Set.mem_insert_iff.mp (hm i j)).resolve_right hij
      simp only [A, B, ite_eq_right hij]
      exact h'.symm
  have hm' : ∀ i j, fromBlocks A B (D c) (D d) i j ∈ T := by
    rintro (i | i) (j | j)
    · change A i j ∈ T
      unfold A
      split <;> assumption
    · change B i j ∈ T
      unfold B
      split <;> assumption
    · exact hd' c hc i j
    · exact hd' d hd i j
  have hh : ρ.rankOf (fromBlocks A B (D c) (D d)) ∈ L := h _ _ _ fun _ _ => hm' _ _
  rw [ρ.rankOf_generalized_schur A B _ _ _ h1 h2, he] at hh
  exact (L.add_mem_cancel_right (h n n _ (hd' d hd))).mp hh

end B0194.SylvesterRank
