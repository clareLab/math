module

public import B0099.PartialShift.Distance
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0099

open B0044 (partialMapMatrix)

variable {F : Type*} [Field F]

theorem delta_le_of_stable (ε δ : ℝ) (hε : 0 < ε)
    (H : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), ((A * B - B * A).rank : ℝ) < δ * n →
      ∃ A' B' : Matrix (Fin n) (Fin n) F, A' * B' = B' * A' ∧
        ((A - A').rank : ℝ) < ε * n ∧ ((B - B').rank : ℝ) < ε * n) :
    (∀ K L : ℕ, 1 ≤ K → 1 ≤ L → (K + L : ℝ) ≤ 1 / (2 * ε) → δ ≤ 1 / (2 * K * L)) ∧
      (ε ≤ 1 / 4 → δ ≤ 1 / (2 * (⌊1 / (4 * ε)⌋₊ : ℝ) ^ 2)) ∧
      (ε < 1 / 4 → δ < 8 * ε ^ 2 / (1 - 4 * ε)) ∧ (ε ≤ 1 / 64 → δ < 9 * ε ^ 2) := by
  have h1 : ∀ K L : ℕ, 1 ≤ K → 1 ≤ L → (K + L : ℝ) ≤ 1 / (2 * ε) → δ ≤ 1 / (2 * K * L) := by
    intro K L hK hL hKL
    by_contra h
    rw [not_le] at h
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hpos : (0 : ℝ) < 2 * K * L := by positivity
    rw [div_lt_iff₀ hpos] at h
    let e : Fin (2 * K) × Fin L ≃ Fin (2 * K * L) := finProdFinEquiv
    have key : ∀ (M : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F)
        (X : Matrix (Fin (2 * K * L)) (Fin (2 * K * L)) F),
        (M.submatrix e.symm e.symm - X).rank = (M - X.submatrix e e).rank := fun M X => by
      rw [← Matrix.rank_submatrix (_ - X) e e]
      congr 1
      ext i j
      simp
    obtain ⟨A', B', hc, hA, hB⟩ := H (2 * K * L)
      ((partialMapMatrix F (secondShift K L)).submatrix e.symm e.symm)
      ((partialMapMatrix F (firstShift K L)).submatrix e.symm e.symm) (by
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
        have h2 : ((partialMapMatrix F (secondShift K L) *
            partialMapMatrix F (firstShift K L)).submatrix e.symm e.symm -
            (partialMapMatrix F (firstShift K L) *
              partialMapMatrix F (secondShift K L)).submatrix e.symm e.symm).rank = 1 :=
          (Matrix.rank_submatrix (partialMapMatrix F (secondShift K L) *
            partialMapMatrix F (firstShift K L) - partialMapMatrix F (firstShift K L) *
              partialMapMatrix F (secondShift K L)) e.symm e.symm).trans
            (commutator_rank K L F hK hL)
        rw [h2]
        push_cast
        linarith)
    have hd := weighted_rank_distance K L F (A'.submatrix e e) (B'.submatrix e e)
      (by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hc])
    rw [← key, ← key] at hd
    have hd' := (Nat.cast_le (α := ℝ)).mpr hd
    push_cast at hA hB hd'
    have hKL' : ((K : ℝ) + L) * (2 * ε) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hKL
    have h3 := mul_lt_mul_of_pos_left hA (show (0 : ℝ) < L by positivity)
    have h4 := mul_lt_mul_of_pos_left hB (show (0 : ℝ) < K by positivity)
    have h5 := mul_le_mul_of_nonneg_left hKL' (show (0 : ℝ) ≤ K * L by positivity)
    nlinarith
  have h2 : ε ≤ 1 / 4 → δ ≤ 1 / (2 * (⌊1 / (4 * ε)⌋₊ : ℝ) ^ 2) := by
    intro hε4
    have hs : (1 : ℝ) ≤ 1 / (4 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hN1 : 1 ≤ ⌊1 / (4 * ε)⌋₊ := Nat.le_floor (by exact_mod_cast hs)
    have hN : (⌊1 / (4 * ε)⌋₊ : ℝ) ≤ 1 / (4 * ε) := Nat.floor_le (by positivity)
    generalize ⌊1 / (4 * ε)⌋₊ = N at hN1 hN ⊢
    have a1 : (N : ℝ) * (4 * ε) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hN
    have := h1 N N hN1 hN1 (by
      rw [le_div_iff₀ (by positivity)]
      linarith)
    rwa [show (2 : ℝ) * N * N = 2 * (N : ℝ) ^ 2 by ring] at this
  have h3 : ε < 1 / 4 → δ < 8 * ε ^ 2 / (1 - 4 * ε) := by
    intro hε4
    have hs : (2 : ℝ) ≤ 1 / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hM2 : 2 ≤ ⌊1 / (2 * ε)⌋₊ := Nat.le_floor (by exact_mod_cast hs)
    have hMle : (⌊1 / (2 * ε)⌋₊ : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
    have hMlt : 1 / (2 * ε) < ⌊1 / (2 * ε)⌋₊ + 1 := Nat.lt_floor_add_one _
    generalize ⌊1 / (2 * ε)⌋₊ = M at hM2 hMle hMlt
    obtain ⟨k, l, hk, hl, hkl, h4⟩ : ∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ k + l = M ∧
        M * M ≤ 4 * (k * l) + 1 := by
      rcases Nat.even_or_odd' M with ⟨h, rfl | rfl⟩
      · exact ⟨h, h, by omega, by omega, by omega, by nlinarith⟩
      · exact ⟨h, h + 1, by omega, by omega, by omega, by nlinarith⟩
    have hδ := h1 k l hk hl (by
      have : ((k : ℝ) + l) = M := by exact_mod_cast hkl
      rw [this]
      exact hMle)
    have h4' : ((M : ℝ) * M) ≤ 4 * ((k : ℝ) * l) + 1 := by exact_mod_cast h4
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hX : 1 < (M + 1) * (2 * ε) := by rwa [div_lt_iff₀ (by positivity)] at hMlt
    have hY : 1 - 4 * ε < 2 * ε * (M - 1) := by nlinarith
    have hYpos : 0 < 2 * ε * (M - 1) := by linarith
    have hprod : 2 * ε * (M - 1) < (2 * ε * (M + 1)) * (2 * ε * (M - 1)) := by nlinarith
    have hsq : 4 * ε ^ 2 * ((M : ℝ) * M - 1) ≤ 4 * ε ^ 2 * (4 * ((k : ℝ) * l)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hkl0 : (0 : ℝ) < 2 * k * l := by positivity
    calc δ ≤ 1 / (2 * k * l) := hδ
      _ < 8 * ε ^ 2 / (1 - 4 * ε) := by
        rw [div_lt_div_iff₀ hkl0 (by linarith)]
        nlinarith
  refine ⟨h1, h2, h3, fun hε64 => ?_⟩
  have hδ := h3 (by linarith)
  calc δ < 8 * ε ^ 2 / (1 - 4 * ε) := hδ
    _ ≤ 9 * ε ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg ε) (show (0 : ℝ) ≤ 1 - 36 * ε by linarith)]

end B0099
