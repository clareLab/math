module

public import B0192.Coproduct.HNNIncidence
public import B0192.Sylvester.Pivot

@[expose] public section

namespace B0192

universe u

open Matrix

variable {E D R : Type u} [DivisionRing E] [DivisionRing D] [Ring R]
  {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem satisfiesNullity_of_scalar_column [DecidableEq ι] (f : D →+* R)
    (M : Matrix ι κ R) (b : Matrix ι Unit D)
    (U V : Matrix Unit Unit R) (hu : U * V = 1) (hv : V * U = 1)
    (hm : SatisfiesNullity M)
    (h : ∀ (k : ℕ) (T : Matrix (Fin k) ι D), SatisfiesNullity (T.map f * M)) :
    SatisfiesNullity (fromCols M (b.map f * U)) := by
  by_cases hb : b = 0
  · rw [hb, Matrix.map_zero _ (map_zero f), Matrix.zero_mul]
    exact hm.fromCols_zero
  obtain ⟨k, W, T, c, hk, hw, ht, ht0, hc⟩ := exists_column_complement b hb
  refine satisfiesNullity_of_pivot M _ (T.map f) (W.map f) (V * c.map f) ?_ ?_ ?_ ?_
    (by simpa using hk) (h k T)
  · rw [← Matrix.mul_assoc _ V, Matrix.mul_assoc _ U, hu, Matrix.mul_one,
      ← Matrix.map_mul, ← Matrix.map_mul]
    ext i j
    have hh := congrArg (fun M => f (M i j)) hw
    simpa [Matrix.one_apply, Matrix.mul_apply, apply_ite] using hh
  · rw [← Matrix.map_mul, ht, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.mul_assoc, ← Matrix.map_mul, ht0, Matrix.map_zero _ (map_zero _),
      Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc V, ← Matrix.map_mul, hc,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, hv]

namespace RingHNNExtension

variable (f g : E →+* D)

omit [Fintype ι] [Fintype μ] in
theorem incidenceMatrix_mul (P Q : Matrix ι κ D) (W : Matrix κ μ E) :
    incidenceMatrix f g P Q * W.map ((of f g).comp f) =
      incidenceMatrix f g (P * W.map f) (Q * W.map g) := by
  ext i j
  simp only [Matrix.mul_apply, incidenceMatrix, Matrix.of_apply, Matrix.map_apply,
    RingHom.comp_apply, map_sum, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    mul_assoc, t_mul_of]

omit [Fintype κ] [Fintype μ] in
theorem mul_incidenceMatrix (P Q : Matrix ι κ D) (T : Matrix μ ι D) :
    T.map (of f g) * incidenceMatrix f g P Q = incidenceMatrix f g (T * P) (T * Q) := by
  ext i j
  simp only [Matrix.mul_apply, incidenceMatrix, Matrix.of_apply, Matrix.map_apply,
    map_sum, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

theorem satisfiesNullity_of_column [DecidableEq ι] (P Q : Matrix ι κ D)
    (b c : Matrix ι Unit D) (hb : b = 0 ∨ c = 0)
    (hm : SatisfiesNullity (incidenceMatrix f g P Q))
    (h : ∀ (k : ℕ) (T : Matrix (Fin k) ι D),
      SatisfiesNullity (incidenceMatrix f g (T * P) (T * Q))) :
    SatisfiesNullity (fromCols (incidenceMatrix f g P Q) (incidenceMatrix f g b c)) := by
  have ht (k : ℕ) (T : Matrix (Fin k) ι D) :
      SatisfiesNullity (T.map (of f g) * incidenceMatrix f g P Q) := by
    rw [mul_incidenceMatrix]
    exact h k T
  rcases hb with rfl | rfl
  · let U := Matrix.of fun _ _ : Unit => t f g
    let V := Matrix.of fun _ _ : Unit => tInv f g
    have he : incidenceMatrix f g (0 : Matrix ι Unit D) c = c.map (of f g) * U := by
      ext i j
      simp [incidenceMatrix, U, Matrix.mul_apply]
    rw [he]
    exact satisfiesNullity_of_scalar_column (of f g) _ c U V
      (by ext i j; simp [U, V, Matrix.mul_apply, t_mul_tInv])
      (by ext i j; simp [U, V, Matrix.mul_apply, tInv_mul_t]) hm ht
  · have he : incidenceMatrix f g b 0 =
        b.map (of f g) * (1 : Matrix Unit Unit (RingHNNExtension f g)) := by
      ext i j
      simp [incidenceMatrix]
    rw [he]
    exact satisfiesNullity_of_scalar_column (of f g) _ b 1 1 (mul_one _) (mul_one _) hm ht

end RingHNNExtension

end B0192
