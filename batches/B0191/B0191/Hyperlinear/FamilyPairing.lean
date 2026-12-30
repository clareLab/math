module

public import B0191.Hyperlinear.MaximizingFamily

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {ι : Type} [Fintype ι] {d : ℕ} {X Y : ι → ComplexMatrix d}

def familyPairing (Y X : ι → ComplexMatrix d) := ∑ i, Y i * star (X i)

theorem familyPairing_star (X Y : ι → ComplexMatrix d) :
    star (familyPairing Y X) = familyPairing X Y := by
  simp only [familyPairing, star_sum, star_mul, star_star]

theorem familyPairing_traceForm (A : ComplexMatrix d) (X Y : ι → ComplexMatrix d) :
    traceForm A (familyPairing Y X) = ∑ i, traceForm (A * X i) (Y i) := by
  rw [traceForm, familyPairing, Finset.mul_sum, normalizedTrace_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [traceForm, star_mul, ← mul_assoc, normalizedTrace_mul_comm _ (star (X i)), ← mul_assoc]

theorem IsContractiveFamily.pairing_le (h : IsContractiveFamily X)
    (Y : ι → ComplexMatrix d) :
    ‖matrixVector (familyPairing Y X)‖ ≤ ‖familyVector Y‖ := by
  let A := familyPairing Y X
  have hh (i : ι) : 2 * traceForm (A * X i) (Y i) ≤
      ‖matrixVector (A * X i)‖ ^ 2 + ‖matrixVector (Y i)‖ ^ 2 := by
    linarith only [matrixVector_sub_sq (A * X i) (Y i),
      sq_nonneg ‖matrixVector (A * X i - Y i)‖]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum, ← familyPairing_traceForm, Finset.sum_add_distrib] at ht
  have hu := pow_le_pow_left₀ (norm_nonneg _) (h.1 A) 2
  rw [familyVector_sq] at hu
  change 2 * traceForm A A ≤ _ at ht
  rw [traceForm_self] at ht
  change ‖matrixVector A‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq]
  linarith only [ht, hu]

theorem IsContractiveFamily.pairing_right_le (h : IsContractiveFamily X)
    (Y : ι → ComplexMatrix d) :
    ‖matrixVector (familyPairing X Y)‖ ≤ ‖familyVector Y‖ := by
  rw [← matrixVector_star_norm, familyPairing_star]
  exact h.pairing_le _

theorem familyPairing_sub (X Y Z : ι → ComplexMatrix d) :
    familyPairing X Z - familyPairing Y Z = familyPairing (X - Y) Z := by
  simp only [familyPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem familyPairing_sub_right (X Y Z : ι → ComplexMatrix d) :
    familyPairing X Y - familyPairing X Z = familyPairing X (Y - Z) := by
  simp only [familyPairing, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib]

theorem familyPairing_distance (hx : IsContractiveFamily X) (hy : IsContractiveFamily Y) :
    ‖matrixVector (familyPairing X X - familyPairing Y Y)‖ ≤
      2 * ‖familyVector X - familyVector Y‖ := by
  rw [← sub_add_sub_cancel _ (familyPairing Y X), familyPairing_sub, familyPairing_sub_right,
    matrixVector_add, ← map_sub, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx.pairing_le _) (hy.pairing_right_le _))

theorem IsContractiveFamily.complement_bound (hx : IsContractiveFamily X)
    (A : ComplexMatrix d) :
    ‖matrixVector (A * (1 - familyPairing X X))‖ ^ 2 +
      ‖familyVector (fun i => A * X i)‖ ^ 2 ≤ ‖matrixVector A‖ ^ 2 := by
  let Y (i) := A * X i
  have he : A * familyPairing X X = familyPairing Y X := by
    simp only [familyPairing, Y, Finset.mul_sum, mul_assoc]
  have ht : traceForm A (familyPairing Y X) = ‖familyVector Y‖ ^ 2 := by
    rw [familyPairing_traceForm, familyVector_sq]
    exact Finset.sum_congr rfl fun _ _ => traceForm_self _
  rw [mul_sub, mul_one, he, matrixVector_sub_sq, ht]
  change _ + ‖familyVector Y‖ ^ 2 ≤ _
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (hx.pairing_le Y) 2]

end

end B0191
