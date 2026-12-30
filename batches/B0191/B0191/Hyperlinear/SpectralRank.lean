module

public import B0191.Hyperlinear.SpectralOrder

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {d : ℕ} {X : ComplexMatrix d}

theorem rank_eq_card_eigenvalues (hx : X.IsHermitian) :
    X.rank = Fintype.card {i // (hx.eigenvalues i : ℂ) ≠ 0} := by
  let U := hx.eigenvectorUnitary.val
  let D := diagonal fun i => (hx.eigenvalues i : ℂ)
  have he : Uᴴ * X * U = D := Spectral.eigenvectorUnitary_conj_eq_diagonal hx
  have hh : X = U * D * star U := by
    conv_lhs => rw [hx.spectral_theorem]
    rfl
  rw [← rank_diagonal]
  change X.rank = D.rank
  apply le_antisymm
  · rw [hh]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · rw [← he]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_eq_sum_eigenvalues_support (hx : X.IsHermitian) :
    (X.rank : ℝ) = ∑ i, if hx.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
  rw [rank_eq_card_eigenvalues hx, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp

theorem trace_projection_eq_rank (hx : star X = X) (hx' : X * X = X) :
    X.trace.re = X.rank := by
  have hh : X.IsHermitian := hx
  rw [rank_eq_sum_eigenvalues_support hh, hh.trace_eq_sum_eigenvalues, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Spectral.eigenvalues_eq_zero_or_one hh hx' i with h | h <;> simp [h]

theorem matrixVector_projection_sq_rank (hx : star X = X) (hx' : X * X = X) :
    ‖matrixVector X‖ ^ 2 = (X.rank : ℝ) / d := by
  rw [matrixVector_projection_sq hx hx', trace_projection_eq_rank hx hx']

theorem matrixVector_projection_mono {Y : ComplexMatrix d}
    (hx : star X = X) (hx' : X * X = X) (hy : star Y = Y) (hy' : Y * Y = Y)
    (h : X.rank ≤ Y.rank) : ‖matrixVector X‖ ^ 2 ≤ ‖matrixVector Y‖ ^ 2 := by
  rw [matrixVector_projection_sq_rank hx hx', matrixVector_projection_sq_rank hy hy']
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem normalizedTrace_cfc (hx : X.IsHermitian) (g : ℝ → ℝ) :
    normalizedTrace (cfc g X) = (∑ i, g (hx.eigenvalues i)) / d := by
  rw [normalizedTrace, Spectral.cfc_eq_conj hx, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff'.mp hx.eigenvectorUnitary.2, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  rfl

theorem normalizedTrace_cfc_loss (hx : X.PosSemidef) {g : ℝ → ℝ} {a : ℝ}
    (hg : g 0 = 0) (h : ∀ t, 0 < t → t - g t ≤ a) :
    normalizedTrace X - normalizedTrace (cfc g X) ≤ a * ((X.rank : ℝ) / d) := by
  have ht : normalizedTrace X = (∑ i, hx.1.eigenvalues i) / d := by
    rw [normalizedTrace, hx.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  rw [ht, normalizedTrace_cfc hx.1, rank_eq_sum_eigenvalues_support hx.1, ← mul_div_assoc,
    ← sub_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  rcases (hx.eigenvalues_nonneg i).eq_or_lt with he | he
  · simp [← he, hg]
  · simpa [he.ne'] using h _ he

end

end B0191
