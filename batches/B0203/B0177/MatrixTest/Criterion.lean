module

public import B0177.MatrixTest.Diagonal

@[expose] public section

namespace B0177

open Matrix

universe u

theorem SylvesterRank.IsRegular.satisfiesMatrixTest {R : Type u} [Ring R]
    {r : SylvesterRank R} (h : r.IsRegular) (n : ℕ) : r.SatisfiesMatrixTest n := by
  obtain ⟨U, _, s, f, hU, hf⟩ := h
  intro X J K
  rw [← hf, ← hf X, ← hf (X ^ 2), ← hf ((X + 1) * J - J * X), ← hf ((X + 1) * K - K * X)]
  simp only [concatCols, ← Matrix.submatrix_map, Matrix.fromCols_map, pow_two,
    Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_add _ (map_add f),
    Matrix.map_one _ (map_zero f) (map_one f)]
  simpa only [concatCols, pow_two] using
    MatrixTest.inequality hU s (X.map f) (J.map f) (K.map f)

theorem regularRankMatrixTest : Criteria.RegularRankMatrixTest.{u} := by
  intro R _ r
  constructor
  · rintro ⟨U, _, s, f, hU, _, hf⟩
    exact SylvesterRank.IsRegular.satisfiesMatrixTest (r := r) ⟨U, inferInstance, s, f, hU, hf⟩
  · intro h
    exact (isRegular_of_rankOf_sq_eq R r fun p _ =>
      MatrixTest.rankOf_sq_of_test r (h (MatrixTest.size p))).faithful

end B0177
