module

public import B0191.Hyperlinear.HighSpectrum

@[expose] public section

namespace B0191

noncomputable section

open Matrix Spectral

variable {d : ℕ}

theorem threshold_comparison {W : ComplexMatrix d} (hw : W ∈ unitaryGroup (Fin d) ℂ)
    (a b : Fin d → ℝ) {s : ℝ} (hs : s ≤ 31 / 32) :
    (∑ i, ((Set.Ici (63 / 64 : ℝ)).indicator (1 : ℝ → ℝ) (a i)) ^ 2) ≤
      (∑ j, ((Set.Ici s).indicator (1 : ℝ → ℝ) (b j)) ^ 2) +
      4096 * ∑ i, ∑ j, (a i - b j) ^ 2 * Complex.normSq (W i j) := by
  let f (i) := ((Set.Ici (63 / 64 : ℝ)).indicator (1 : ℝ → ℝ) (a i)) ^ 2
  let g (j) := ((Set.Ici s).indicator (1 : ℝ → ℝ) (b j)) ^ 2
  have he (i j : Fin d) : f i - g j ≤ 4096 * (a i - b j) ^ 2 := by
    unfold f g
    rw [indicator_Ici_apply, indicator_Ici_apply]
    split_ifs <;> nlinarith [sq_nonneg (a i - b j)]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_right (he i j) (Complex.normSq_nonneg (W i j))
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc] at ht
  rw [Finset.sum_comm (f := fun i j => g j * Complex.normSq (W i j))] at ht
  simp only [← Finset.mul_sum, sum_normSq_row hw, sum_normSq_column hw, mul_one] at ht
  exact sub_le_iff_le_add'.mp ht

theorem spectral_comparison {X Y : ComplexMatrix d} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    {s : ℝ} (hs : s ≤ 31 / 32) :
    ‖matrixVector (cfc ((Set.Ici (63 / 64 : ℝ)).indicator 1) X)‖ ^ 2 ≤
      ‖matrixVector (cfc ((Set.Ici s).indicator 1) Y)‖ ^ 2 +
      4096 * ‖matrixVector (X - Y)‖ ^ 2 := by
  let U := hx.eigenvectorUnitary
  let V := hy.eigenvectorUnitary
  have hw : star U.val * V.val ∈ unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ (Unitary.star_mem U.property) V.property
  have he (z : ComplexMatrix d) (hz : z.IsHermitian) :
      z = (hz.eigenvectorUnitary : ComplexMatrix d) *
        diagonal (fun i => ((hz.eigenvalues i : ℝ) : ℂ)) *
        star (hz.eigenvectorUnitary : ComplexMatrix d) := by
    conv_lhs => rw [hz.spectral_theorem]
    rfl
  rw [matrixVector_cfc_sq hx, matrixVector_cfc_sq hy, matrixVector_sq_eq,
    ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hh : hilbertSchmidtSq (X - Y) =
      ∑ i, ∑ j, (hx.eigenvalues i - hy.eigenvalues j) ^ 2 *
        Complex.normSq ((star U.val * V.val) i j) := by
    conv_lhs => rw [he X hx, he Y hy, hilbertSchmidtSq_conj_sub_conj
      hx.eigenvectorUnitary.2 hy.eigenvectorUnitary.2,
      hilbertSchmidtSq_diagonal_mul_sub_mul_diagonal]
    simp only [normSq_ofReal_sub_ofReal]
    rfl
  rw [hh]
  exact threshold_comparison hw _ _ hs

end

end B0191
