module

public import B0044.CyclicShifts
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0044

variable {F : Type*} [Field F]

theorem delta_le_of_stable (ε δ : ℝ) (hε : 0 < ε)
    (H : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), ((A * B - B * A).rank : ℝ) < δ * n →
      ∃ A' B' : Matrix (Fin n) (Fin n) F, A' * B' = B' * A' ∧
        ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n) :
    (ε ≤ 1 / 4 → δ ≤ 1 / (⌊1 / (4 * ε)⌋₊ : ℝ) ^ 2) ∧ (ε ≤ 1 / 64 → δ < 19 * ε ^ 2) := by
  have h1 : ∀ m : ℕ, 1 ≤ m → 4 * ε * m ≤ 1 → δ * (m : ℝ) ^ 2 ≤ 1 := by
    intro m hm hεm
    by_contra h
    rw [not_le] at h
    let e : Fin (2 * m) × Fin m ≃ Fin (2 * m * m) := finProdFinEquiv
    have key : ∀ (M : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F)
        (X : Matrix (Fin (2 * m * m)) (Fin (2 * m * m)) F),
        (M.submatrix e.symm e.symm - X).rank = (M - X.submatrix e e).rank := fun M X => by
      rw [← Matrix.rank_submatrix (_ - X) e e]
      congr 1
      ext i j
      simp
    obtain ⟨A', B', hc, hA, hB⟩ := H (2 * m * m) ((shiftMatrix m F).submatrix e.symm e.symm)
      ((perturbedShiftMatrix m F).submatrix e.symm e.symm) (by
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
        have h2 : ((shiftMatrix m F * perturbedShiftMatrix m F).submatrix e.symm e.symm -
            (perturbedShiftMatrix m F * shiftMatrix m F).submatrix e.symm e.symm).rank = 2 :=
          (Matrix.rank_submatrix (shiftMatrix m F * perturbedShiftMatrix m F -
            perturbedShiftMatrix m F * shiftMatrix m F) e.symm e.symm).trans
            (shift_commutator_rank m F hm)
        rw [h2]
        push_cast
        nlinarith)
    have hd := shift_rank_sum m F hm (A'.submatrix e e) (B'.submatrix e e)
      (by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hc])
    rw [← key, ← key] at hd
    have hd' := (Nat.cast_le (α := ℝ)).mpr hd
    push_cast at hA hB hd'
    nlinarith [mul_le_mul_of_nonneg_left hεm (Nat.cast_nonneg (α := ℝ) m)]
  have h2 : ε ≤ 1 / 4 → δ ≤ 1 / (⌊1 / (4 * ε)⌋₊ : ℝ) ^ 2 := by
    intro hε4
    have hs : (1 : ℝ) ≤ 1 / (4 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hq1 : 1 ≤ ⌊1 / (4 * ε)⌋₊ := Nat.le_floor (by exact_mod_cast hs)
    have hq_le : (⌊1 / (4 * ε)⌋₊ : ℝ) ≤ 1 / (4 * ε) := Nat.floor_le (by positivity)
    generalize ⌊1 / (4 * ε)⌋₊ = q at hq1 hq_le ⊢
    have a1 : (q : ℝ) * (4 * ε) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hq_le
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have := h1 q hq1 (by linarith)
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨h2, fun hε64 => ?_⟩
  have hδ := h2 (by linarith)
  have hq_lt : 1 / (4 * ε) < ⌊1 / (4 * ε)⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊1 / (4 * ε)⌋₊ = q at hδ hq_lt
  have a2 : 1 < ((q : ℝ) + 1) * (4 * ε) := by rwa [div_lt_iff₀ (by positivity)] at hq_lt
  have hq : 15 < 64 * ε * q := by nlinarith
  have hqpos : (0 : ℝ) < q := by nlinarith
  calc δ ≤ 1 / (q : ℝ) ^ 2 := hδ
    _ < 19 * ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 15) hq]

end B0044
