module

public import SelbergOrthogonality.Interpolation.ManyErrorMain

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

def PieceOK (X H : ℝ) : Prop :=
  1 < X ∧ 0 < H ∧ H ≤ X ∧ X ^ (3 / 10 : ℝ) / 2 ≤ H ∧ X ^ (1 / 4 : ℝ) ≤ H ∧
    ∀ r r', |(gram 2 X H)⁻¹ r r'| ≤ gramK

theorem pieceOK_eventually : ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ D : Data, L₀ ≤ D.L →
    (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
    ∀ I : Idx, D.Retained I → PieceOK (D.X I) (D.H I) := by
  obtain ⟨P₀, -, hgram⟩ := piece_gram
  refine ⟨max ⌈P₀⌉₊ 32, by omega, fun D hL hadm I hI => ?_⟩
  have hL32 : (32 : ℝ) ≤ D.L := by exact_mod_cast (le_max_right _ _).trans hL
  have hLP : P₀ ≤ D.L := (Nat.le_ceil P₀).trans (by exact_mod_cast (le_max_left _ _).trans hL)
  have hL1 : 1 ≤ D.L := by
    have : (1 : ℝ) ≤ D.L := by linarith
    exact_mod_cast this
  set P := D.bigP I.1 with hPd
  have hPL : (D.L : ℝ) ≤ P := D.bigP_ge hL1 I.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hi : I.2.1 ≤ 7 := hI.1
  have hj : I.2.2 < mainLevels.count P I.2.1 := reached_lt hI.2.1
  have hadmI := mainLevels.admissible_of_reached hP1 (hadm I.1) I.2.1 I.2.2 hI.2.1
  obtain ⟨-, hinv, -⟩ := hgram P (hLP.trans hPL) I.2.1 I.2.2 hi hj hadmI
  have hXP : P ≤ D.X I := mainLevels.left_ge hP0 I.2.1 I.2.2
  have hH0 : 0 < D.H I := mainLevels.len_pos hP0 I.2.1
  have hXH2 : D.X I + D.H I ≤ 2 * P := mainLevels.right_le hP0 hj
  have hX0 : 0 < D.X I := by linarith
  have hlen : P ^ (3 / 10 : ℝ) ≤ D.H I := by
    refine le_trans ?_ (len_ge_rpow hP1 I.2.1)
    exact rpow_le_rpow_of_exponent_le hP1 (by linarith [u_le I.2.1 hi])
  refine ⟨by linarith, hH0, by linarith, ?_, ?_, hinv⟩
  · have h1 : D.X I ^ (3 / 10 : ℝ) ≤ (2 * P) ^ (3 / 10 : ℝ) :=
      rpow_le_rpow hX0.le (by linarith) (by norm_num)
    rw [mul_rpow (by norm_num) hP0.le] at h1
    have h2 : (2 : ℝ) ^ (3 / 10 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 10 : ℝ) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have h3 : 0 ≤ P ^ (3 / 10 : ℝ) := rpow_nonneg hP0.le _
    nlinarith
  · exact (quarter_le (by linarith) (by linarith) hX0.le).trans hlen

end Selberg.Interpolation
