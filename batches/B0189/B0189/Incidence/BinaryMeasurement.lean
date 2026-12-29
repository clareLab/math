module

public import B0189.Incidence.DualBasis

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix
open scoped ComplexOrder

def binary (P : Effect) (hp : P.PosSemidef) (hi : P * P = P) (a b c d : Vector)
    (h : a ⬝ᵥ b ≠ 0) (k : c ⬝ᵥ d ≠ 0) : MeasurementRow where
  n := 2
  effect := ![P, 1 - P]
  positive := by
    intro i
    fin_cases i
    · exact hp
    · have he : IsSelfAdjoint P := hp.isHermitian
      change (1 - P).PosSemidef
      exact posSemidef_of_isSelfAdjoint_of_idempotent
        ((IsSelfAdjoint.one _).sub he)
        (by rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero])
  total := by simp [Fin.sum_univ_succ]
  X := ![a, c]
  Y := ![b, d]
  diagonal := by
    intro i
    fin_cases i
    · exact h
    · exact k

theorem binary_projective (P : Effect) (hp : P.PosSemidef) (hi : P * P = P)
    (a b c d : Vector) (h : a ⬝ᵥ b ≠ 0) (k : c ⬝ᵥ d ≠ 0) :
    (binary P hp hi a b c d h k).Projective := by
  intro i
  change Fin 2 at i
  fin_cases i
  · exact hi
  · change (1 - P) * (1 - P) = 1 - P
    rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]

def rayProjection (i : Fin 4) : Effect := (4 / 3 : ℂ) • amplification (tetrahedronEffect i)

theorem rayProjection_positive (i : Fin 4) : (rayProjection i).PosSemidef := by
  have he : (amplification (tetrahedronEffect i)).PosSemidef := exceptional.positive i
  have h : (0 : ℂ) ≤ 4 / 3 := by
    have h' := Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 4 / 3)
    push_cast at h'
    exact h'
  exact he.smul h

theorem rayProjection_square (i : Fin 4) : rayProjection i * rayProjection i = rayProjection i := by
  rw [rayProjection, Matrix.smul_mul, Matrix.mul_smul, amplification_mul,
    tetrahedronEffect_square, amplification_smul, smul_smul, smul_smul]
  norm_num

theorem rayProjection_complement (i : Fin 4) :
    amplification (tetrahedronEffect i) * (1 - rayProjection i) = 0 := by
  rw [mul_sub, Matrix.mul_one, rayProjection, Matrix.mul_smul, amplification_mul,
    tetrahedronEffect_square, amplification_smul, smul_smul]
  norm_num

theorem column_nonzero (i : Fin 4) : fromRow rows i ⬝ᵥ fromColumn columns i ≠ 0 := by
  rw [pairing, rows_columns]
  norm_num [constantOffDiagonal]

def neighbour (i : Fin 4) : MeasurementRow :=
  binary (rayProjection i) (rayProjection_positive i) (rayProjection_square i)
    (basis 4) (basis 4) (fromRow rows i) (fromColumn columns i)
    (by rw [basis_left]; simp [basis]) (column_nonzero i)

theorem neighbour_projective (i : Fin 4) : (neighbour i).Projective :=
  binary_projective _ _ _ _ _ _ _ _ _

theorem exceptional_neighbour (j : Fin 4) : exceptional.Disjoint (neighbour j) := by
  intro i k
  change Fin 4 at i
  change Fin 2 at k
  fin_cases k
  · intro _
    change fromRow dualRows i ⬝ᵥ basis 4 = 0 ∧ basis 4 ⬝ᵥ fromColumn dualColumns i = 0
    rw [basis_right, basis_left]
    change fromRow dualRows i (Fin.last 4) = 0 ∧ fromColumn dualColumns i (Fin.last 4) = 0
    simp only [fromRow, fromColumn, extendZero, Fin.snoc_last, and_self]
  · intro h
    have hij : i ≠ j := by
      rintro rfl
      exact h (rayProjection_complement i)
    change fromRow dualRows i ⬝ᵥ fromColumn columns j = 0 ∧
      fromRow rows j ⬝ᵥ fromColumn dualColumns i = 0
    rw [pairing, pairing, dualRows_columns, rows_dualColumns, Matrix.one_apply_ne hij,
      Matrix.one_apply_ne hij.symm]
    exact ⟨rfl, rfl⟩

end B0189.Incidence.MeasurementRow

end
