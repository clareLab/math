module

public import B0192.Sylvester.Universal

@[expose] public section

namespace B0192

open Matrix

variable {D : Type*} [DivisionRing D] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem columnRank_eq_innerRank (A : Matrix ι κ D) : columnRank A = innerRank A := by
  obtain ⟨B, X, _, _, h, -⟩ := exists_factorization A
  refine le_antisymm ?_ ?_
  · simpa using columnRank_map_le_innerRank (RingHom.id D) A
  · simpa using innerRank_le_of_eq_mul B X h

theorem isSylvesterDomain_divisionRing (D : Type*) [DivisionRing D] : IsSylvesterDomain D := by
  refine ⟨inferInstance, fun m n p A B h => ?_⟩
  rw [← columnRank_eq_innerRank, ← columnRank_eq_innerRank]
  simpa using columnRank_add_le_of_mul_eq_zero h

omit [Fintype μ] in
theorem exists_mul_of_left_annihilator (A : Matrix ι κ D) (B : Matrix ι μ D)
    (h : ∀ Y : Matrix ι ι D, Y * A = 0 → Y * B = 0) : ∃ Z, B = A * Z := by
  classical
  obtain ⟨P, X, C, Y, hp, hy, hc⟩ := exists_factorization A
  have he : (1 - P * C) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hc, Matrix.mul_one, sub_self]
  have hb := h (1 - P * C) (by
    conv_lhs => rhs; rw [hp]
    rw [← Matrix.mul_assoc, he, Matrix.zero_mul])
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, hy, Matrix.mul_assoc, Matrix.mul_assoc] at hb
  exact ⟨_, hb⟩

theorem columnRank_fromRows_of_annihilator (P : Matrix ι κ D) (Q : Matrix μ κ D)
    (h : ∀ Y : Matrix (ι ⊕ μ) (ι ⊕ μ) D, Y * fromRows P Q = 0 →
      Y * fromRows (0 : Matrix ι κ D) Q = 0) :
    columnRank (fromRows P Q) = columnRank P + columnRank Q := by
  rw [columnRank_eq_innerRank, columnRank_eq_innerRank, columnRank_eq_innerRank]
  refine le_antisymm (innerRank_fromRows_le P Q) ?_
  classical
  obtain ⟨Z, hz⟩ := exists_mul_of_left_annihilator _ _ h
  have he : fromBlocks P 0 Q Q = fromRows P Q * fromCols 1 Z := by
    rw [mul_fromCols, Matrix.mul_one, ← hz]
    ext (a | b) (c | d) <;> rfl
  have hl := (isSylvesterDomain_divisionRing D).add_le_innerRank_fromBlocks' P Q Q
  rw [he] at hl
  exact hl.trans (innerRank_mul_le_left _ _)

end B0192
