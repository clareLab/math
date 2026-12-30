module

public import B0192.Sylvester.Pivot

@[expose] public section

namespace B0192

open Matrix

variable {E A B R : Type*} [DivisionRing E] [DivisionRing A] [DivisionRing B] [Ring R]
  {m n p : ℕ}

theorem SatisfiesNullity.swap {P : Matrix (Fin m) (Fin n) R} {Q : Matrix (Fin p) (Fin n) R}
    (h : SatisfiesNullity (fromRows P Q)) : SatisfiesNullity (fromRows Q P) := by
  refine h.of_equivalent (fromBlocks 0 1 1 0) 1 (fromBlocks 0 1 1 0) 1 ?_
    (Matrix.one_mul _) ?_ (by simp [add_comm]) rfl
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_mul_fromRows]

theorem satisfiesNullity_of_right_column
    (r : B →+* R) (P : Matrix (Fin m) (Fin n) R) (Q : Matrix (Fin p) (Fin n) B)
    (b : Matrix (Fin p) Unit B)
    (h : ∀ (k : ℕ) (Q' : Matrix (Fin k) (Fin n) B), SatisfiesNullity (fromRows P (Q'.map r))) :
    SatisfiesNullity (fromCols (fromRows P (Q.map r))
      (fromRows (0 : Matrix (Fin m) Unit R) (b.map r))) := by
  by_cases hb : b = 0
  · have he : fromRows (0 : Matrix (Fin m) Unit R) (b.map r) = 0 := by
      ext (a | a) j <;> simp [hb]
    rw [he]
    exact (h p Q).fromCols_zero
  obtain ⟨k, W, T, c, hk, hw, ht, ht0, hc⟩ := exists_column_complement b hb
  let Y : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin p) R := fromBlocks 1 0 0 (T.map r)
  let Z : Matrix (Fin m ⊕ Fin p) (Fin m ⊕ Fin k) R := fromBlocks 1 0 0 (W.map r)
  let d := fromCols (0 : Matrix Unit (Fin m) R) (c.map r)
  have he : W.map r * T.map r + b.map r * c.map r = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    ext a j
    have hh := congrArg (fun M => r (M a j)) hw
    simpa [Matrix.one_apply, apply_ite, Matrix.mul_apply] using hh
  have he₁ : T.map r * W.map r = 1 := by
    rw [← Matrix.map_mul, ht, Matrix.map_one _ (map_zero _) (map_one _)]
  have he₂ : T.map r * b.map r = 0 := by
    rw [← Matrix.map_mul, ht0, Matrix.map_zero _ (map_zero _)]
  have he₃ : c.map r * b.map r = 1 := by
    rw [← Matrix.map_mul, hc, Matrix.map_one _ (map_zero _) (map_one _)]
  refine satisfiesNullity_of_pivot _ _ Y Z d ?_ ?_ ?_ ?_ ?_ ?_
  · have hh : fromRows (0 : Matrix (Fin m) Unit R) (b.map r) * d =
        fromBlocks 0 0 0 (b.map r * c.map r) := by
      unfold d
      rw [mul_fromCols, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
      simp
    rw [hh]
    have ha : Z * Y = fromBlocks 1 0 0 (W.map r * T.map r) := by
      simp [Z, Y, fromBlocks_multiply]
    rw [ha]
    ext (a | a) (j | j) <;> simp [Matrix.one_apply]
    simpa [Matrix.one_apply] using congrArg (fun M => M a j) he
  · simp [Y, Z, fromBlocks_multiply, he₁, fromBlocks_one]
  · unfold Y
    rw [fromBlocks_mul_fromRows]
    simp [he₂]
  · simp [d, fromCols_mul_fromRows, he₃]
  · simp only [Fintype.card_sum, Fintype.card_fin] at *
    omega
  · unfold Y
    rw [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.zero_mul,
      zero_add, ← Matrix.map_mul]
    exact h _ _

end B0192
